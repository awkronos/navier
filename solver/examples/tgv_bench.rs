use navier_web::SpectralSolver;
use std::time::Instant;

fn bench_grid(n: usize, dt: f64, viscosity: f64, warmup: usize, steps: usize) {
    let mut solver = SpectralSolver::new(n, viscosity).expect("valid solver");
    for _ in 0..warmup {
        solver.step(dt).expect("warmup step");
    }
    let mut step_ms = Vec::with_capacity(steps);
    let t_total = Instant::now();
    for _ in 0..steps {
        let t0 = Instant::now();
        solver.step(dt).expect("timed step");
        step_ms.push(t0.elapsed().as_secs_f64() * 1e3);
    }
    let total_ms = t_total.elapsed().as_secs_f64() * 1e3;
    step_ms.sort_by(|a, b| a.total_cmp(b));
    let median_ms = step_ms[steps / 2];

    let td0 = Instant::now();
    let diag = solver.diagnostics();
    let diag_ms = td0.elapsed().as_secs_f64() * 1e3;

    let tdb0 = Instant::now();
    let db = solver.dewitt_betchov_diagnostics();
    let db_ms = tdb0.elapsed().as_secs_f64() * 1e3;

    println!(
        "N={n:2} steps={steps:2} total_ms={total_ms:9.3} median_step_ms={median_ms:8.3} diag_ms={diag_ms:8.3} db_ms={db_ms:8.3} energy={:.12e} enstrophy={:.12e} max_vort={:.12e} div_rms={:.3e} eff={:.6} betchov={:.6} b_res={:.3e}",
        diag.energy,
        diag.enstrophy,
        diag.max_vorticity,
        diag.divergence_rms,
        db.max_stretching_efficiency,
        db.max_betchov_ratio,
        db.betchov_integral_residual
    );
}

fn main() {
    bench_grid(32, 0.01, 0.05, 1, 10);
    bench_grid(64, 0.005, 0.05, 1, 3);
}
