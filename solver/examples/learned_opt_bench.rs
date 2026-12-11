use navier_web::{LearnedScaleController, SpectralSolver};
use std::time::Instant;

fn run(n: usize, dt: f64, viscosity: f64, steps: usize) {
    let mut baseline = SpectralSolver::new(n, viscosity).expect("valid solver");
    let t0 = Instant::now();
    baseline.step_many(dt, steps).expect("baseline steps");
    let base_ms = t0.elapsed().as_secs_f64() * 1e3;
    let base = baseline.diagnostics();

    let mut learned = SpectralSolver::new(n, viscosity).expect("valid solver");
    let mut controller = LearnedScaleController::new_zero();
    let t1 = Instant::now();
    for _ in 0..steps {
        learned
            .step_with_learned_scale(&mut controller, dt, 0.4)
            .expect("learned step");
    }
    let learned_ms = t1.elapsed().as_secs_f64() * 1e3;
    let diag = learned.diagnostics();

    println!(
        "N={n} steps={steps} dt={dt} base_ms={base_ms:.3} learned_ms={learned_ms:.3} \
         energy_base={:.15e} energy_learned={:.15e} diff={:.3e} \
         enstrophy={:.12e} div_rms={:.3e} finite={} controller_steps={}",
        base.energy,
        diag.energy,
        (diag.energy - base.energy).abs(),
        diag.enstrophy,
        diag.divergence_rms,
        diag.finite,
        controller.steps()
    );
}

fn main() {
    run(32, 0.005, 0.05, 200);
    run(64, 0.005, 0.05, 20);
}
