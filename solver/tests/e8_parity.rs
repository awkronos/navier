//! E8 unified-kernel parity: compiled twin vs f64 reference vs production.
//!
//! NEDO-NAVIER-E8 named consumer suite (with `fourier_convention.rs`).
//! If the host has no e8c the bridge reports typed `absent:...` and the E8
//! cases print it and pass (CI-safe); `E8_REQUIRE=1` turns absence into a
//! failure for graders. This host has `~/zke8/.lake/build/bin/e8c`, so the
//! admitted path runs.

use navier_web::SpectralSolver;
use navier_web::e8_kernel::bridge::{
    Backend, load_bridge, reference_project, reference_step,
};
use num_complex::Complex64;

/// Serializes bridge loads: the cache build and the corrupt-library
/// test's env override must not race other tests in this binary.
static BRIDGE_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn require_e8() -> bool {
    std::env::var("E8_REQUIRE").as_deref() == Ok("1")
}

fn max_abs_diff(a: &[Complex64], b: &[Complex64]) -> f64 {
    a.iter()
        .zip(b.iter())
        .map(|(x, y)| (x - y).norm())
        .fold(0.0f64, f64::max)
}

/// xorshift64* PRNG, seeded deterministically.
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
        // [-1, 1)
        let v = (self.next_u64() >> 11) as f64 / (1u64 << 53) as f64;
        2.0 * v - 1.0
    }
}

fn idx(n: usize, i: usize, j: usize, k: usize) -> usize {
    (i * n + j) * n + k
}

/// Random Hermitian spectral field (real physical field), amplitude ~0.05.
fn random_hermitian_field(n: usize, seed: u64) -> Vec<Complex64> {
    let len = n.pow(3);
    let mut rng = Rng(seed);
    let mut s = vec![Complex64::default(); 3 * len];
    for q in 0..len {
        let re = 0.05 * rng.uniform();
        let im = 0.05 * rng.uniform();
        s[q] = Complex64::new(re, im);
        s[len + q] = Complex64::new(0.05 * rng.uniform(), 0.05 * rng.uniform());
        s[2 * len + q] = Complex64::new(0.05 * rng.uniform(), 0.05 * rng.uniform());
    }
    // Hermitianize: U(-k) = conj(U(k)). Reflection r(i) = (n - i) % n.
    let refl = |i: usize| (n - i) % n;
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                let q = idx(n, i, j, k);
                let qn = idx(n, refl(i), refl(j), refl(k));
                for c in 0..3 {
                    s[c * len + qn] = s[c * len + q].conj();
                }
            }
        }
    }
    // Self-mirror modes (each coord in {0, n/2}) must be real.
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                let q = idx(n, i, j, k);
                let qn = idx(n, refl(i), refl(j), refl(k));
                if q == qn {
                    for c in 0..3 {
                        s[c * len + q].im = 0.0;
                    }
                }
            }
        }
    }
    s
}

fn mode_index(n: usize, wave: [isize; 3]) -> usize {
    let slot = |v: isize| v.rem_euclid(n as isize) as usize;
    (slot(wave[0]) * n + slot(wave[1])) * n + slot(wave[2])
}

fn set_real_cosine_pair(
    state: &mut [Complex64],
    n: usize,
    wave: [isize; 3],
    coefficient: f64,
    polarization: [f64; 3],
) {
    let len = n.pow(3);
    let positive = mode_index(n, wave);
    let negative = mode_index(n, wave.map(|v| -v));
    for component in 0..3 {
        let value = Complex64::new(len as f64 * coefficient * polarization[component], 0.0);
        state[component * len + positive] = value;
        state[component * len + negative] = value;
    }
}

/// Serialization lock that recovers from poisoning: a test failure must
/// not cascade into every later test in this binary.
fn bridge_guard() -> std::sync::MutexGuard<'static, ()> {
    BRIDGE_LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

#[test]
fn e8_vs_rust_reference_random_n16() {
    let _guard = bridge_guard();
    let n = 16usize;
    let (viscosity, dt) = (0.1f64, 0.001f64);
    let field = random_hermitian_field(n, 0x9E3779B97F4A7C15);
    let reference = reference_step(&field, n, viscosity, dt);
    let mut load = load_bridge();
    match load.bridge.take() {
        None => {
            eprintln!("E8 bridge not admitted: state={}", load.state);
            assert!(!require_e8(), "E8_REQUIRE=1 but bridge state={}", load.state);
        }
        Some(mut bridge) => {
            eprintln!(
                "E8 admitted: gate_diff={:e} cases={}",
                bridge.gate.max_abs_diff, bridge.gate.canary_cases
            );
            let out = bridge.try_step(&field, n, viscosity, dt);
            assert_eq!(out.backend, Backend::E8, "bridge fell back: {}", bridge.state_str());
            let diff = max_abs_diff(&out.state, &reference);
            eprintln!("E8 vs reference N=16 max abs diff = {diff:.3e}");
            assert!(diff < 1e-12, "parity gate failed: max abs diff {diff:e} >= 1e-12");
        }
    }
}

#[test]
fn viscous_decay_rate_exact() {
    let _guard = bridge_guard();
    // Single transverse shear mode (0,2,0) polarized along x, as in
    // fourier_convention.rs: exact viscous decay exp(-nu |k|^2 dt).
    let n = 8usize;
    let (viscosity, dt) = (0.2f64, 0.125f64);
    let len = n.pow(3);
    let mut field = vec![Complex64::default(); 3 * len];
    set_real_cosine_pair(&mut field, n, [0, 2, 0], 0.3, [1.0, 0.0, 0.0]);
    let decay = (-viscosity * 4.0 * dt).exp();
    let reference = reference_step(&field, n, viscosity, dt);
    let q = mode_index(n, [0, 2, 0]);
    let rel = (reference[q] / field[q] - decay).norm();
    eprintln!("reference decay rel error = {rel:.3e} (decay={decay})");
    assert!(rel < 2e-12, "reference decay rel error {rel:e}");
    let mut load = load_bridge();
    match load.bridge.take() {
        None => {
            eprintln!("E8 bridge not admitted: state={}", load.state);
            assert!(!require_e8(), "E8_REQUIRE=1 but bridge state={}", load.state);
        }
        Some(mut bridge) => {
            let out = bridge.try_step(&field, n, viscosity, dt);
            assert_eq!(out.backend, Backend::E8);
            let rel_e8 = (out.state[q] / field[q] - decay).norm();
            eprintln!("E8 decay rel error = {rel_e8:.3e}");
            assert!(rel_e8 < 1e-10, "E8 decay rel error {rel_e8:e}");
        }
    }
}

#[test]
fn projected_triad_identity() {
    // Triad from fourier_convention.rs: k=(1,0,0) a=(0,1,1),
    // l=(0,1,0) b=(1,0,1) -> q=(1,1,0) raw derivative (0,0,-0.10).
    // Here we assert: (a) step output is divergence-free to 1e-12,
    // (b) the Leray projection is idempotent on the step output.
    let n = 8usize;
    let (viscosity, dt) = (0.1f64, 0.001f64);
    let len = n.pow(3);
    let mut field = vec![Complex64::default(); 3 * len];
    // Raw amplitudes A(k) = -i U(k)/N^3 : build U from the raw triad.
    let raw = |a: [f64; 3], wave: [isize; 3], state: &mut Vec<Complex64>| {
        let q = mode_index(n, wave);
        let qn = mode_index(n, wave.map(|v| -v));
        for c in 0..3 {
            // A = -i U / N^3  =>  U = i N^3 A ; store real field pair:
            // keep the Hermitian real-cosine representation used by the
            // consumer: U entries are N^3 * (amplitude) real at +-modes.
            let v = Complex64::new(len as f64 * a[c], 0.0);
            state[c * len + q] = v;
            state[c * len + qn] = v;
        }
    };
    raw([0.0, 1.0, 1.0], [1, 0, 0], &mut field);
    raw([1.0, 0.0, 1.0], [0, 1, 0], &mut field);
    let out = reference_step(&field, n, viscosity, dt);
    // divergence residual: max_q |k . U(q)| / max|U|
    let half = n / 2;
    let freq: Vec<f64> = (0..n)
        .map(|i| if i < half { i as f64 } else { i as f64 - n as f64 })
        .collect();
    let mut max_dot = 0.0f64;
    let mut max_u = 0.0f64;
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                let q = idx(n, i, j, k);
                let dot = freq[i] * out[q] + freq[j] * out[len + q] + freq[k] * out[2 * len + q];
                max_dot = max_dot.max(dot.norm());
                max_u = max_u.max(out[q].norm());
            }
        }
    }
    eprintln!("triad: max|k.U|={max_dot:.3e} max|U|={max_u:.3e}");
    assert!(max_dot < 1e-12 * (1.0 + max_u), "projection residual {max_dot:e}");
    // idempotency
    let reprojected = reference_project(&out, n);
    let d = max_abs_diff(&reprojected, &out);
    eprintln!("triad idempotence diff = {d:.3e}");
    assert!(d < 1e-13, "projection not idempotent: {d:e}");
}

#[test]
fn step_e8_matches_step() {
    // Convergence consumer (Z8FLUID-1212): the solver's own opt-in E8
    // route must agree with the production rustfft step on the same
    // field, and must refuse typed (never silently fall back) when the
    // bridge is not admitted.
    let _guard = bridge_guard();
    let n = 8usize;
    let (viscosity, dt) = (0.1f64, 0.002f64);
    let field = random_hermitian_field(n, 0xA11CE8D1B54A32);
    let projected = reference_project(&field, n);
    let mut via_step = SpectralSolver::new(n, viscosity).expect("solver");
    via_step.set_state_hat(projected.clone()).expect("set_state_hat");
    via_step.step(dt).expect("step");
    let mut via_e8 = SpectralSolver::new(n, viscosity).expect("solver");
    via_e8.set_state_hat(projected).expect("set_state_hat");
    match via_e8.step_e8(dt) {
        Ok(()) => {
            let diff = max_abs_diff(&via_step.state_hat(), via_e8.state_hat());
            eprintln!("step vs step_e8 max abs diff = {diff:.3e}");
            assert!(diff < 1e-9, "step_e8 diverged from step: {diff:e}");
            assert_eq!(via_e8.steps(), 1);
        }
        Err(e) => {
            eprintln!("step_e8 refused (typed): {e}");
            assert!(!require_e8(), "E8_REQUIRE=1 but step_e8 refused: {e}");
        }
    }
}

#[test]
fn reference_matches_spectral_solver() {
    let n = 8usize;
    let (viscosity, dt) = (0.1f64, 0.002f64);
    let field = random_hermitian_field(n, 0xD1B54A32D192ED03);
    let projected = reference_project(&field, n);
    let reference = reference_step(&projected, n, viscosity, dt);
    let mut solver = SpectralSolver::new(n, viscosity).expect("solver");
    solver.set_state_hat(projected).expect("set_state_hat");
    solver.step(dt).expect("step");
    let diff = max_abs_diff(&reference, solver.state_hat());
    eprintln!("reference vs SpectralSolver max abs diff = {diff:.3e}");
    // rustfft vs naive DFT rounding on the same algorithm: expect << 1e-10.
    assert!(diff < 1e-10, "reference/solver divergence {diff:e}");
}

#[test]
fn corrupt_library_refusal_is_typed() {
    let _guard = bridge_guard();
    // Pre-seed a cache entry whose manifest claims the ABI but whose
    // library is not a loadable image: admission must refuse typed
    // (compile_failed:dlopen...), never crash or silently admit.
    let root = std::env::temp_dir().join(format!(
        "e8-navier-corrupt-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).expect("cache root");
    // Discover the key by computing it the same way the bridge does.
    let e8c = std::path::PathBuf::from(std::env::var("HOME").unwrap_or_default())
        .join("zke8/.lake/build/bin/e8c");
    if !e8c.is_file() {
        eprintln!("skip: no e8c");
        return;
    }
    // Recompute the cache key via the bridge's public helper path: easiest
    // stable route is to ask the bridge to build once into a clean root,
    // then corrupt its library and reload.
    unsafe { std::env::set_var("E8_NAVIER_JIT_CACHE", &root) };
    let first = load_bridge();
    if first.bridge.is_none() {
        eprintln!("skip: initial load state={}", first.state);
        unsafe { std::env::remove_var("E8_NAVIER_JIT_CACHE") };
        return;
    }
    drop(first);
    // Find the built entry and garbage its library with SAME-SIZE bytes:
    // the size check alone must not be what saves us — the sha256 gate
    // (verified before dlopen) is what refuses it, deterministically,
    // even though dyld still has the original image mapped under this
    // path and would happily hand it back.
    let mut corrupted = false;
    for e in std::fs::read_dir(root.join("navier-e8")).expect("entry dir") {
        let e = e.expect("entry");
        let lib = e.path().join(if cfg!(target_os = "macos") {
            "libspectral_step.dylib"
        } else {
            "libspectral_step.so"
        });
        if lib.is_file() {
            let len = std::fs::metadata(&lib).expect("lib stat").len() as usize;
            std::fs::write(&lib, &vec![0xA5u8; len]).expect("corrupt lib");
            corrupted = true;
        }
    }
    assert!(corrupted, "no library found to corrupt");
    let second = load_bridge();
    match second.bridge {
        None => {
            eprintln!("corrupt refusal state={}", second.state);
            assert!(
                second.state.starts_with("abi_mismatch:library_sha256")
                    || second.state.starts_with("abi_mismatch:library_bytes"),
                "untyped refusal: {}",
                second.state
            );
        }
        Some(_) => {
            panic!("garbage library admitted");
        }
    }
    unsafe { std::env::remove_var("E8_NAVIER_JIT_CACHE") };
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn e8_vs_rust_reference_random_n32_and_workspace_reuse() {
    // Exercises the power-of-2 radix-2 Cooley-Tukey FFT path at N=32 and
    // verifies cached E8Workspace reuse across consecutive steps is bit-identical.
    let _guard = bridge_guard();
    let n = 32usize;
    let (viscosity, dt) = (0.1f64, 0.001f64);
    let field = random_hermitian_field(n, 0x7137449123EF65CD);
    let projected = reference_project(&field, n);
    let mut solver = SpectralSolver::new(n, viscosity).expect("solver");
    solver.set_state_hat(projected.clone()).expect("set_state_hat");
    solver.step(dt).expect("step");
    let reference = solver.state_hat().to_vec();

    let mut load = load_bridge();
    match load.bridge.take() {
        None => {
            eprintln!("E8 bridge not admitted: state={}", load.state);
            assert!(!require_e8(), "E8_REQUIRE=1 but bridge state={}", load.state);
        }
        Some(mut bridge) => {
            let out1 = bridge.try_step(&projected, n, viscosity, dt);
            assert_eq!(out1.backend, Backend::E8, "bridge fell back: {}", bridge.state_str());
            let out2 = bridge.try_step(&projected, n, viscosity, dt);
            assert_eq!(out2.backend, Backend::E8);
            // Workspace reuse must produce bit-identical state on identical inputs.
            assert_eq!(out1.state, out2.state, "cached workspace changed repeated step output");
            let diff = max_abs_diff(&out1.state, &reference);
            eprintln!("E8 vs SpectralSolver N=32 max abs diff = {diff:.3e}");
            assert!(diff < 1e-10, "N=32 radix-2 E8 parity failed: {diff:e}");
        }
    }
}

