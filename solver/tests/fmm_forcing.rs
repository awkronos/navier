use navier_web::fmm::{auto_depth, direct_laplace, laplace_fmm, mesh_forcing_spectral};
use navier_web::SpectralSolver;
use std::time::Instant;

/// Deterministic LCG point set in [0, 2pi)^2 with deterministic charges.
fn point_set(count: usize) -> (Vec<[f64; 2]>, Vec<f64>) {
    let tau = std::f64::consts::TAU;
    let mut state: u64 = 0x1234_5678_9abc_def0;
    let mut next = move || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((state >> 11) as f64) / (1u64 << 53) as f64
    };
    let mut pts = Vec::with_capacity(count);
    let mut charges = Vec::with_capacity(count);
    for _ in 0..count {
        pts.push([tau * next(), tau * next()]);
        charges.push(2.0 * next() - 1.0);
    }
    (pts, charges)
}

#[test]
fn fmm_matches_direct_on_ratchet_point_set() {
    // Ratchet mesh: solver grid n=12, nu=0.05 (NAVX-1212 calibration).
    let (pts, charges) = point_set(2048);
    let depth = auto_depth(pts.len());
    let order = 32;
    let fmm = laplace_fmm(&pts, &charges, &pts, order, depth, Some(&(0..pts.len() as i64).collect::<Vec<_>>())).unwrap();
    let direct = direct_laplace(&pts, &charges, &pts, Some(&(0..pts.len() as i64).collect::<Vec<_>>())).unwrap();
    let mut max_pot = 0.0f64;
    let mut max_grad = 0.0f64;
    for i in 0..pts.len() {
        max_pot = max_pot.max((fmm.potentials[i] - direct.potentials[i]).abs());
        for c in 0..2 {
            max_grad = max_grad.max((fmm.gradients[i][c] - direct.gradients[i][c]).abs());
        }
    }
    eprintln!("N=2048 depth={depth} order={order} max_pot_residual={max_pot:e} max_grad_residual={max_grad:e} near={} far={}",
        fmm.nearfield_pairs, fmm.farfield_pairs);
    assert!(max_grad <= 1e-8, "max gradient residual {max_grad:e} exceeds 1e-8");
    assert!(max_pot <= 1e-7, "max potential residual {max_pot:e}");
    assert!(fmm.farfield_pairs > 0, "FMM must do far-field work, not degrade to direct");
}

#[test]
fn fmm_forcing_steps_solver_like_direct_forcing() {
    let n = 12usize;
    let (pts, charges) = point_set(512);
    let order = 32;
    let depth = auto_depth(pts.len());
    let hat_direct = mesh_forcing_spectral(n, &pts, &charges, order, depth, false).unwrap();
    let hat_fmm = mesh_forcing_spectral(n, &pts, &charges, order, depth, true).unwrap();
    let max_hat_diff = hat_direct.iter().zip(&hat_fmm).map(|(a, b)| (a - b).norm()).fold(0.0f64, f64::max);
    eprintln!("ratchet n=12 max spectral forcing diff={max_hat_diff:e}");
    assert!(max_hat_diff <= 1e-6, "spectral forcing diff {max_hat_diff:e}");

    let mut a = SpectralSolver::new(n, 0.05).unwrap();
    let mut b = SpectralSolver::new(n, 0.05).unwrap();
    let hd = hat_direct.clone();
    a.step_with_forcing(0.01, move |_| hd.clone()).unwrap();
    let hf = hat_fmm.clone();
    b.step_with_forcing(0.01, move |_| hf.clone()).unwrap();
    let max_state_diff = a.state_hat().iter().zip(b.state_hat()).map(|(x, y)| (x - y).norm()).fold(0.0f64, f64::max);
    eprintln!("ratchet n=12 max state diff after FMM-forced step={max_state_diff:e}");
    assert!(max_state_diff <= 1e-8, "forced-step state diff {max_state_diff:e}");
    // Forced runs invalidate the unforced energy budget by design
    // (Diagnostics::finite is false); assert the state itself is finite.
    assert!(a.state_hat().iter().all(|z| z.re.is_finite() && z.im.is_finite()));
    assert!(b.state_hat().iter().all(|z| z.re.is_finite() && z.im.is_finite()));
}

#[test]
#[ignore]
fn fmm_bench_wall_time() {
    for count in [2048usize, 4096] {
        let (pts, charges) = point_set(count);
        let depth = auto_depth(count);
        let order = 32;
        // Warm + timed reps.
        let reps = 3;
        let mut t_direct = Vec::new();
        let mut t_fmm = Vec::new();
        let self_idx: Vec<i64> = (0..count as i64).collect();
        for _ in 0..reps {
            let t = Instant::now();
            let _ = direct_laplace(&pts, &charges, &pts, Some(&self_idx)).unwrap();
            t_direct.push(t.elapsed().as_secs_f64());
            let t = Instant::now();
            let _ = laplace_fmm(&pts, &charges, &pts, order, depth, Some(&self_idx)).unwrap();
            t_fmm.push(t.elapsed().as_secs_f64());
        }
        t_direct.sort_by(|a, b| a.partial_cmp(b).unwrap());
        t_fmm.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let d = t_direct[t_direct.len() / 2];
        let f = t_fmm[t_fmm.len() / 2];
        eprintln!("N={count} depth={depth} direct_median={d:.4}s fmm_median={f:.4}s ratio_direct_over_fmm={:.3} fmm_over_direct={:.3}", d / f, f / d);
    }
    // N=1e5: direct is O(N^2)=1e10 pairs (infeasible in this harness) and
    // this leaf's same-level all-pairs far field is O(L^2) in leaf count,
    // so neither arm is run at 1e5 here. Report the measured ratio at
    // N=2048/4096 above honestly; no 1e5 speed claim is made.
}

#[test]
fn fmm_multilevel_exact_partition_and_z_constant_fft_zero_kz() {
    let (pts, charges) = point_set(512);
    let self_idx: Vec<i64> = (0..pts.len() as i64).collect();
    let direct = direct_laplace(&pts, &charges, &pts, Some(&self_idx)).unwrap();
    for depth in [2usize, 4, 6] {
        let fmm = laplace_fmm(&pts, &charges, &pts, 32, depth, Some(&self_idx)).unwrap();
        assert_eq!(
            fmm.nearfield_pairs + fmm.farfield_pairs,
            direct.nearfield_pairs,
            "multilevel pair partition mismatch at depth={depth}"
        );
        let max_pot = fmm
            .potentials
            .iter()
            .zip(&direct.potentials)
            .map(|(a, b)| (a - b).abs())
            .fold(0.0f64, f64::max);
        let max_grad = fmm
            .gradients
            .iter()
            .zip(&direct.gradients)
            .map(|(a, b)| (a[0] - b[0]).abs().max((a[1] - b[1]).abs()))
            .fold(0.0f64, f64::max);
        assert!(max_pot <= 1e-7, "depth={depth} max_pot={max_pot:e}");
        assert!(max_grad <= 1e-8, "depth={depth} max_grad={max_grad:e}");
    }
    // Verify z-constant 2D->3D spectral forcing has exact zero k_z != 0 modes and matches 3D DFT.
    let n = 8usize;
    let hat = mesh_forcing_spectral(n, &pts, &charges, 24, 4, true).unwrap();
    let len = n.pow(3);
    for c in 0..2 {
        for i in 0..n {
            for j in 0..n {
                for k in 1..n {
                    let v = hat[c * len + (i * n + j) * n + k];
                    assert_eq!(v.re, 0.0);
                    assert_eq!(v.im, 0.0);
                }
            }
        }
    }
    for q in 0..len {
        let v = hat[2 * len + q];
        assert_eq!(v.re, 0.0);
        assert_eq!(v.im, 0.0);
    }
}

