//! Z8FLUID-1212: paired timing harness for the Rust-side hot kernels.
//!
//! Arms (one JSON line per arm on stdout, caller runs fresh processes):
//!   core_step  — production f64 path (rustfft) N=32/64
//!   e8_step    — E8 unified spectral kernel via the admitted bridge N=32/64
//!   fmm_tree   — laplace_fmm quadtree (P2M/M2L/L2P) 2048 sources -> 4096 targets
//!   fmm_direct — direct_laplace pair-sum oracle 512x512 (residual source)
//!   mesh_forcing — mesh_forcing_spectral N=32 via FMM and via direct
//!
//! This is a bench, not a test: it prints numbers and the route each
//! outcome came from (e8_step names the bridge backend per call). Nothing
//! is switched on by it; the solver default path is unchanged.

use navier_web::e8_kernel::bridge::{load_bridge, Backend};
use navier_web::{fmm, SpectralSolver};
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn uniform(&mut self) -> f64 {
        let v = (self.next_u64() >> 11) as f64 / (1u64 << 53) as f64;
        2.0 * v - 1.0
    }
}

fn json_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

fn row(arm: &str, work: &str, min_ms: f64, median_ms: f64, extra: &str) {
    println!(
        "{{\"arm\":\"{arm}\",\"work\":\"{work}\",\"min_ms\":{:.3},\"median_ms\":{:.3},{extra}}}",
        min_ms,
        median_ms
    );
}

fn bench_steps(n: usize, steps: usize) {
    let mut solver = SpectralSolver::new(n, 0.05).expect("solver");
    solver.reset_taylor_green();
    let state = solver.state_hat().to_vec();
    // warmup
    let mut warm = SpectralSolver::new(n, 0.05).expect("solver");
    warm.reset_taylor_green();
    warm.step(0.005).expect("warm");

    let mut times = Vec::with_capacity(steps);
    for _ in 0..steps {
        let t = Instant::now();
        solver.step(0.005).expect("step");
        times.push(t.elapsed().as_secs_f64() * 1e3);
    }
    times.sort_by(|a, b| a.total_cmp(b));
    row(
        "core_step",
        &format!("N={n}"),
        times[0],
        times[times.len() / 2],
        "\"route\":\"rust_f64_rustfft\"",
    );

    let outcome = load_bridge();
    let mut bridge = match outcome.bridge {
        Some(b) => b,
        None => {
            let st = json_escape(&outcome.state);
            println!("{{\"arm\":\"e8_step\",\"work\":\"N={n}\",\"state\":\"{st}\"}}");
            return;
        }
    };
    let mut cur = state.clone();
    let mut times = Vec::with_capacity(steps);
    let mut backend = "reference";
    for _ in 0..steps {
        let t = Instant::now();
        let out = bridge.try_step(&cur, n, 0.05, 0.005);
        times.push(t.elapsed().as_secs_f64() * 1e3);
        cur = out.state;
        backend = match out.backend {
            Backend::E8 => "e8",
            Backend::Reference => "reference",
        };
    }
    times.sort_by(|a, b| a.total_cmp(b));
    row(
        "e8_step",
        &format!("N={n}"),
        times[0],
        times[times.len() / 2],
        &format!("\"route\":\"e8_ds_kernel\",\"backend\":\"{backend}\""),
    );
}

fn bench_fmm() {
    let ns = 2048usize;
    let nt = 4096usize;
    let mut rng = Rng(0x5EEDF00D);
    let sources: Vec<[f64; 2]> = (0..ns).map(|_| [rng.uniform(), rng.uniform()]).collect();
    let charges: Vec<f64> = (0..ns).map(|_| rng.uniform()).collect();
    let targets: Vec<[f64; 2]> = (0..nt).map(|_| [rng.uniform(), rng.uniform()]).collect();

    // warm
    let _ = fmm::laplace_fmm(&sources[..256], &charges[..256], &targets[..256], 8, 4, None)
        .expect("warm fmm");

    let mut times = Vec::with_capacity(5);
    let mut last_pairs = (0usize, 0usize);
    for _ in 0..5 {
        let t = Instant::now();
        let r = fmm::laplace_fmm(&sources, &charges, &targets, 8, 6, None).expect("fmm");
        times.push(t.elapsed().as_secs_f64() * 1e3);
        last_pairs = (r.nearfield_pairs, r.farfield_pairs);
    }
    times.sort_by(|a, b| a.total_cmp(b));
    row(
        "fmm_tree",
        &format!("{ns}src->{nt}tgt order=8 depth=6"),
        times[0],
        times[2],
        &format!("\"near\":{},\"far\":{}", last_pairs.0, last_pairs.1),
    );

    let t = Instant::now();
    let _ = fmm::direct_laplace(&sources[..512], &charges[..512], &targets[..512], None)
        .expect("direct");
    let d = t.elapsed().as_secs_f64() * 1e3;
    row(
        "fmm_direct",
        "512x512 pair-sum",
        d,
        d,
        "\"route\":\"rust_oracle\"",
    );
}

fn bench_mesh_forcing() {
    let n = 32usize;
    let ns = 1024usize;
    let mut rng = Rng(0xC0FFEE1212);
    let sources: Vec<[f64; 2]> = (0..ns).map(|_| [rng.uniform(), rng.uniform()]).collect();
    let charges: Vec<f64> = (0..ns).map(|_| rng.uniform()).collect();

    let mut times = Vec::with_capacity(3);
    for _ in 0..3 {
        let t = Instant::now();
        let _ = fmm::mesh_forcing_spectral(n, &sources, &charges, 8, 5, true).expect("fmm forcing");
        times.push(t.elapsed().as_secs_f64() * 1e3);
    }
    times.sort_by(|a, b| a.total_cmp(b));
    row(
        "mesh_forcing",
        &format!("N={n} via_fmm=true"),
        times[0],
        times[1],
        "\"route\":\"rust_fmm\"",
    );

    let mut times = Vec::with_capacity(3);
    for _ in 0..3 {
        let t = Instant::now();
        let _ = fmm::mesh_forcing_spectral(n, &sources, &charges, 8, 5, false)
            .expect("direct forcing");
        times.push(t.elapsed().as_secs_f64() * 1e3);
    }
    times.sort_by(|a, b| a.total_cmp(b));
    row(
        "mesh_forcing",
        &format!("N={n} via_fmm=false"),
        times[0],
        times[1],
        "\"route\":\"rust_direct\"",
    );
}

fn main() {
    let arg = std::env::args().nth(1).unwrap_or_default();
    match arg.as_str() {
        "steps" => {
            bench_steps(32, 8);
        }
        "steps64" => {
            bench_steps(64, 3);
        }
        "fmm" => {
            bench_fmm();
        }
        "forcing" => {
            bench_mesh_forcing();
        }
        _ => {
            bench_steps(32, 8);
            bench_steps(64, 3);
            bench_fmm();
            bench_mesh_forcing();
        }
    }
}
