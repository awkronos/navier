//! NEDO-style learned scale controller adapted to the spectral solver.
//!
//! The learned optimizer is a *scale* controller, not a replacement for the
//! IFRK4 integrator: it predicts one scalar `log_scale` per step so the
//! caller can use `dt = base_dt * exp(log_scale)`, clamped to the CFL bound
//! and to a conservative growth band. The integrator itself
//! ([`crate::core::SpectralSolver::step`]) is unchanged, so every Fourier
//! transform and every Leray projection of the underlying solver is kept.
//!
//! The inference structure mirrors the NEDO encoder shape requested for this
//! lane without shipping any trained or fixed weights:
//!
//! * a `9 -> 96 -> 96` SiLU encoder over RMS-normalised, soft-clipped
//!   spectral-residual features plus history (last update, log scale),
//! * one [`MeanGraphBlock`] (mean aggregation over the pooled hidden
//!   nodes, followed by a `96 -> 96` SiLU projection),
//! * a zero-initialised scalar head producing `log_scale`, and a
//!   DAT-style per-mode displacement cap.
//!
//! All weight matrices and biases are plain `Vec<f64>` fields initialised to
//! zero by [`LearnedScaleController::new_zero`]. With zero weights every
//! SiLU input is exactly `0.0`, the head output is exactly `0.0`, and the
//! controller is the identity on `dt` (`exp(0) == 1` exactly). That is the
//! shipped, untrained state: it is trainable later by assigning the weight
//! fields, and until then it provably does not perturb the baseline IFRK4
//! trajectory. No NN framework dependency is introduced.
//!
//! A deterministic analytic fallback (Barzilai--Borwein) is provided
//! separately: [`LearnedScaleController::analytic_fallback_dt`] estimates a
//! step from the residual history
//! `s = x_k - x_{k-1}`, `y = r_k - r_{k-1}` with `r_k = s_k / dt`, using the
//! BB1 quotient `(s.s)/(s.y)`. It is off by default
//! (`use_analytic_fallback == false`) so the default trajectory stays
//! bit-identical to fixed-`dt` IFRK4; it can be enabled explicitly.

use crate::core::SpectralSolver;
use num_complex::Complex64;
use serde::Serialize;
use std::f64::consts::TAU;

/// Dimension of the feature vector fed to the encoder.
pub const LEARNED_INPUT_DIM: usize = 9;
/// Hidden width of the `9 -> 96 -> 96` encoder and the graph block.
pub const LEARNED_HIDDEN_DIM: usize = 96;
/// Default DAT-style cap on a single per-mode log displacement.
pub const DEFAULT_PER_MODE_CAP: f64 = 0.25;
/// Bounds on the predicted log scale, so `exp(log_scale)` stays in
/// `[exp(-2), exp(2)]` even for a fully trained head.
pub const LOG_SCALE_BOUND: f64 = 2.0;

/// Soft clip `10 * tanh(x / 10)`: identity near zero, bounded by `10` in
/// magnitude. Non-finite inputs map to `0.0` so a broken feature can never
/// poison the scale prediction.
pub fn soft_clip(x: f64) -> f64 {
    if !x.is_finite() {
        0.0
    } else {
        10.0 * (x / 10.0).tanh()
    }
}

/// SiLU activation `x * sigmoid(x)`, evaluated stably.
pub fn silu(x: f64) -> f64 {
    if !x.is_finite() {
        return 0.0;
    }
    if x >= 0.0 {
        x / (1.0 + (-x).exp())
    } else {
        let e = x.exp();
        x * e / (1.0 + e)
    }
}

/// One mean-aggregation graph block over the pooled hidden nodes.
///
/// The hidden state is treated as one pooled node set; aggregation is the
/// mean over its entries, which is then projected by a `96 -> 96` linear
/// map and a SiLU. With zero weights the output is exactly zero.
#[derive(Clone, Debug)]
pub struct MeanGraphBlock {
    /// Row-major `96 x 96` weight matrix.
    pub weight: Vec<f64>,
    /// Bias vector, length 96.
    pub bias: Vec<f64>,
}

impl MeanGraphBlock {
    pub fn new_zero() -> Self {
        Self {
            weight: vec![0.0; LEARNED_HIDDEN_DIM * LEARNED_HIDDEN_DIM],
            bias: vec![0.0; LEARNED_HIDDEN_DIM],
        }
    }

    /// Mean-aggregate `hidden`, project, and apply SiLU.
    pub fn forward(&self, hidden: &[f64]) -> Vec<f64> {
        debug_assert_eq!(hidden.len(), LEARNED_HIDDEN_DIM);
        let mean = hidden.iter().sum::<f64>() / LEARNED_HIDDEN_DIM as f64;
        let mut out = vec![0.0; LEARNED_HIDDEN_DIM];
        for (i, slot) in out.iter_mut().enumerate() {
            let row = &self.weight[i * LEARNED_HIDDEN_DIM..(i + 1) * LEARNED_HIDDEN_DIM];
            let acc: f64 = row.iter().sum::<f64>() * mean + self.bias[i];
            *slot = silu(acc);
        }
        out
    }
}

impl Default for MeanGraphBlock {
    fn default() -> Self {
        Self::new_zero()
    }
}

/// Report returned by [`SpectralSolver::step_with_learned_scale`].
///
/// `energy`, `enstrophy` and `divergence_rms` are the pre-step diagnostics
/// used as controller features; the step itself is a plain IFRK4 step.
#[derive(Clone, Copy, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct LearnedStepReport {
    pub dt_used: f64,
    pub dt_proposed: f64,
    pub base_dt: f64,
    pub cfl_dt: f64,
    pub log_scale: f64,
    pub residual_rms: f64,
    pub update_rms: f64,
    pub per_mode_max_displacement: f64,
    pub energy: f64,
    pub enstrophy: f64,
    pub divergence_rms: f64,
    pub finite: bool,
}

/// Learned (NEDO-style) per-step scale controller over the spectral state.
///
/// Weights are public fields so a future trainer can assign them; the
/// shipped instance is all-zero (see the module docs). History fields are
/// private and updated only by [`LearnedScaleController::record_state`].
#[derive(Clone, Debug)]
pub struct LearnedScaleController {
    /// Encoder first layer, row-major `96 x 9`.
    pub w1: Vec<f64>,
    pub b1: Vec<f64>,
    /// Encoder second layer, row-major `96 x 96`.
    pub w2: Vec<f64>,
    pub b2: Vec<f64>,
    /// The single mean graph block.
    pub graph: MeanGraphBlock,
    /// Scalar head weights, length 96; zero-initialised.
    pub head_weight: Vec<f64>,
    pub head_bias: f64,
    /// When true, `predict_dt` uses the Barzilai--Borwein estimate once it
    /// exists instead of the learned head. Default false.
    pub use_analytic_fallback: bool,
    /// DAT-style cap on per-mode log displacement.
    pub per_mode_cap: f64,

    prev_state: Option<Vec<Complex64>>,
    prev_residual: Option<Vec<Complex64>>,
    bb_dt: Option<f64>,
    last_update_rms: f64,
    last_log_scale: f64,
    last_dt: f64,
    steps: u64,
}

impl Default for LearnedScaleController {
    fn default() -> Self {
        Self::new_zero()
    }
}

impl LearnedScaleController {
    /// Untrained controller: every weight and bias is exactly zero, so the
    /// predicted log scale is exactly `0.0` and `dt` equals `base_dt`.
    pub fn new_zero() -> Self {
        Self {
            w1: vec![0.0; LEARNED_HIDDEN_DIM * LEARNED_INPUT_DIM],
            b1: vec![0.0; LEARNED_HIDDEN_DIM],
            w2: vec![0.0; LEARNED_HIDDEN_DIM * LEARNED_HIDDEN_DIM],
            b2: vec![0.0; LEARNED_HIDDEN_DIM],
            graph: MeanGraphBlock::new_zero(),
            head_weight: vec![0.0; LEARNED_HIDDEN_DIM],
            head_bias: 0.0,
            use_analytic_fallback: false,
            per_mode_cap: DEFAULT_PER_MODE_CAP,
            prev_state: None,
            prev_residual: None,
            bb_dt: None,
            last_update_rms: 0.0,
            last_log_scale: 0.0,
            last_dt: 0.0,
            steps: 0,
        }
    }

    /// Clear the residual/update history (weights are kept). Call after a
    /// solver reset so a stale pre-reset snapshot is never differenced.
    pub fn reset(&mut self) {
        self.prev_state = None;
        self.prev_residual = None;
        self.bb_dt = None;
        self.last_update_rms = 0.0;
        self.last_log_scale = 0.0;
        self.last_dt = 0.0;
        self.steps = 0;
    }

    pub fn steps(&self) -> u64 {
        self.steps
    }

    pub fn last_log_scale(&self) -> f64 {
        self.last_log_scale
    }

    /// Build the 9-dim feature vector.
    ///
    /// RMS-normalisation divides the residual and update magnitudes by the
    /// velocity RMS (`sqrt(2 * energy)`, floored at `1e-12`); every entry
    /// is then soft-clipped with [`soft_clip`]. Layout:
    /// `[residual, last_update, log_scale, velocity_rms, enstrophy_rms,
    /// max_speed, divergence_rms, tail_fraction, dt_ratio]`.
    pub fn make_features(
        &self,
        residual_rms: f64,
        energy: f64,
        enstrophy: f64,
        max_speed: f64,
        divergence_rms: f64,
        tail_fraction: f64,
        dt_ratio: f64,
    ) -> [f64; LEARNED_INPUT_DIM] {
        let velocity_rms = (2.0 * energy.max(0.0)).sqrt();
        let enstrophy_rms = (2.0 * enstrophy.max(0.0)).sqrt();
        let norm = velocity_rms.max(1.0e-12);
        [
            soft_clip(residual_rms / norm),
            soft_clip(self.last_update_rms / norm),
            soft_clip(self.last_log_scale),
            soft_clip(velocity_rms),
            soft_clip(enstrophy_rms),
            soft_clip(max_speed),
            soft_clip(divergence_rms),
            soft_clip(tail_fraction),
            soft_clip(dt_ratio),
        ]
    }

    /// Spectral residual/update of `state` against the recorded snapshot.
    /// The residual is the finite-difference rate `(state - prev) / last_dt`
    /// (RMS over all components); the update is the RMS of `state - prev`.
    /// With no snapshot both are exactly `0.0`.
    pub fn residual_and_update(&self, state: &[Complex64]) -> (f64, f64) {
        let Some(prev) = &self.prev_state else {
            return (0.0, 0.0);
        };
        if prev.len() != state.len() || self.last_dt <= 0.0 {
            return (0.0, 0.0);
        }
        let ss: f64 = state
            .iter()
            .zip(prev.iter())
            .map(|(a, b)| (a - b).norm_sqr())
            .sum();
        let update_rms = (ss / state.len() as f64).sqrt();
        (update_rms / self.last_dt, update_rms)
    }

    /// Encoder forward pass: `9 -> 96 -> 96` SiLU, then the graph block.
    pub fn encode(&self, features: &[f64; LEARNED_INPUT_DIM]) -> Vec<f64> {
        let mut h1 = vec![0.0; LEARNED_HIDDEN_DIM];
        for (i, slot) in h1.iter_mut().enumerate() {
            let row = &self.w1[i * LEARNED_INPUT_DIM..(i + 1) * LEARNED_INPUT_DIM];
            let acc: f64 = row
                .iter()
                .zip(features.iter())
                .map(|(w, x)| w * x)
                .sum::<f64>()
                + self.b1[i];
            *slot = silu(acc);
        }
        let mut h2 = vec![0.0; LEARNED_HIDDEN_DIM];
        for (i, slot) in h2.iter_mut().enumerate() {
            let row = &self.w2[i * LEARNED_HIDDEN_DIM..(i + 1) * LEARNED_HIDDEN_DIM];
            let acc: f64 = row.iter().zip(h1.iter()).map(|(w, x)| w * x).sum::<f64>()
                + self.b2[i];
            *slot = silu(acc);
        }
        self.graph.forward(&h2)
    }

    /// Predicted log scale for `dt`, clamped to `[-2, 2]` and always finite.
    pub fn predict_log_scale(&self, features: &[f64; LEARNED_INPUT_DIM]) -> f64 {
        let hidden = self.encode(features);
        let raw: f64 = self
            .head_weight
            .iter()
            .zip(hidden.iter())
            .map(|(w, x)| w * x)
            .sum::<f64>()
            + self.head_bias;
        if !raw.is_finite() {
            0.0
        } else {
            raw.clamp(-LOG_SCALE_BOUND, LOG_SCALE_BOUND)
        }
    }

    /// DAT-style truncation: clamp each displacement to `[-cap, cap]`.
    /// A zero displacement stays exactly zero, so the untrained controller
    /// never perturbs a mode.
    pub fn cap_displacement(displacements: &[f64], cap: f64) -> Vec<f64> {
        let cap = if cap.is_finite() && cap > 0.0 { cap } else { 0.0 };
        displacements.iter().map(|d| d.clamp(-cap, cap)).collect()
    }

    /// Per-mode log displacements (the scalar head broadcast to all modes,
    /// DAT-capped). All-zero for the shipped untrained controller.
    pub fn per_mode_displacements(
        &self,
        n_modes: usize,
        features: &[f64; LEARNED_INPUT_DIM],
    ) -> Vec<f64> {
        let raw = vec![self.predict_log_scale(features); n_modes];
        Self::cap_displacement(&raw, self.per_mode_cap)
    }

    /// Deterministic Barzilai--Borwein fallback step, clamped to the band
    /// `[0.5 * base_dt, 2 * base_dt]` and to the CFL bound. Returns
    /// `base_dt` (CFL-clamped) until two residual snapshots exist.
    pub fn analytic_fallback_dt(&self, base_dt: f64, cfl_dt: f64) -> f64 {
        let proposed = match self.bb_dt {
            Some(bb) if bb.is_finite() && bb > 0.0 => bb.clamp(0.5 * base_dt, 2.0 * base_dt),
            _ => base_dt,
        };
        proposed.min(cfl_dt)
    }

    /// Proposed step for this call: learned head by default, BB estimate
    /// when `use_analytic_fallback` is set and an estimate exists.
    /// Returns `(dt_proposed, log_scale)`.
    pub fn predict_dt(
        &self,
        base_dt: f64,
        cfl_dt: f64,
        features: &[f64; LEARNED_INPUT_DIM],
    ) -> (f64, f64) {
        if self.use_analytic_fallback && self.bb_dt.is_some() {
            let dt = self.analytic_fallback_dt(base_dt, cfl_dt);
            let log_scale = if dt > 0.0 && base_dt > 0.0 {
                (dt / base_dt).ln()
            } else {
                0.0
            };
            return (dt, log_scale);
        }
        let log_scale = self.predict_log_scale(features);
        let dt = base_dt * log_scale.exp();
        let dt = if dt.is_finite() && dt > 0.0 { dt } else { base_dt };
        (dt, log_scale)
    }

    /// Record the post-step state, updating the residual history and the
    /// Barzilai--Borwein estimate (`BB1 = (s.s)/(s.y)` with
    /// `s = x_k - x_{k-1}`, `y = r_k - r_{k-1}`, `r_k = s_k / dt`).
    pub fn record_state(&mut self, state: &[Complex64], dt_used: f64, log_scale: f64) {
        if let Some(prev) = &self.prev_state {
            if prev.len() == state.len() && dt_used > 0.0 && dt_used.is_finite() {
                let s: Vec<Complex64> = state.iter().zip(prev.iter()).map(|(a, b)| a - b).collect();
                let residual: Vec<Complex64> =
                    s.iter().map(|d| *d / dt_used).collect();
                let update_rms =
                    (s.iter().map(|d| d.norm_sqr()).sum::<f64>() / state.len() as f64).sqrt();
                self.last_update_rms = update_rms;
                if let Some(prev_residual) = &self.prev_residual {
                    if prev_residual.len() == residual.len() {
                        let (mut ss, mut sy, mut yy): (f64, f64, f64) = (0.0, 0.0, 0.0);
                        for ((sv, rv), pv) in s.iter().zip(residual.iter()).zip(prev_residual.iter()) {
                            let y = rv - pv;
                            ss += sv.norm_sqr();
                            sy += sv.re * y.re + sv.im * y.im;
                            yy += y.norm_sqr();
                        }
                        if sy.is_finite() && sy > 1.0e-300 && ss.is_finite() && yy.is_finite() {
                            let bb1 = ss / sy;
                            let bb2 = yy / sy;
                            // BB1 is the step; fall back to BB2/`sqrt` scale
                            // only when BB1 is not a usable positive step.
                            let bb = if bb1.is_finite() && bb1 > 0.0 {
                                bb1
                            } else if bb2.is_finite() && bb2 > 0.0 {
                                bb2.sqrt()
                            } else {
                                f64::NAN
                            };
                            if bb.is_finite() && bb > 0.0 {
                                self.bb_dt = Some(bb.clamp(0.1 * dt_used, 10.0 * dt_used));
                            }
                        }
                    }
                }
                self.prev_residual = Some(residual);
            }
        }
        self.prev_state = Some(state.to_vec());
        self.last_dt = dt_used;
        self.last_log_scale = log_scale;
        self.steps = self.steps.saturating_add(1);
    }
}

impl SpectralSolver {
    /// One IFRK4 step whose `dt` is adapted by `controller` within the CFL
    /// bound `cfl * dx / max_speed` (`dx = 2 pi / N`).
    ///
    /// The adaptation only chooses the scalar `dt`: with the shipped
    /// zero-initialised controller the choice is exactly `base_dt` (when
    /// it already satisfies the CFL bound), so the trajectory is
    /// bit-identical to [`SpectralSolver::step`]. Per-mode displacements
    /// are computed and DAT-capped for the report but are all zero in the
    /// untrained state, so no mode is perturbed and the Leray/Fourier
    /// identities of the underlying solver are untouched.
    pub fn step_with_learned_scale(
        &mut self,
        controller: &mut LearnedScaleController,
        base_dt: f64,
        cfl: f64,
    ) -> Result<LearnedStepReport, String> {
        if !base_dt.is_finite() || base_dt <= 0.0 {
            return Err("base_dt must be finite and positive".into());
        }
        if !cfl.is_finite() || cfl <= 0.0 {
            return Err("CFL limit must be finite and positive".into());
        }
        let diag = self.diagnostics();
        if !diag.finite {
            return Err("non-finite diagnostics cannot drive a learned-scale step".into());
        }
        let dx = TAU / self.n() as f64;
        let cfl_dt = if diag.max_speed == 0.0 {
            f64::INFINITY
        } else {
            cfl * dx / diag.max_speed
        };
        let (residual_rms, update_rms) = controller.residual_and_update(self.state_hat());
        let dt_ratio = if controller.last_dt > 0.0 {
            controller.last_dt / base_dt
        } else {
            1.0
        };
        let features = controller.make_features(
            residual_rms,
            diag.energy,
            diag.enstrophy,
            diag.max_speed,
            diag.divergence_rms,
            diag.high_frequency_energy_fraction,
            dt_ratio,
        );
        let (dt_proposed, log_scale) = controller.predict_dt(base_dt, cfl_dt, &features);
        let dt_used = dt_proposed.min(cfl_dt);
        if !dt_used.is_finite() || dt_used <= 0.0 {
            return Err("learned-scale step produced a non-positive dt".into());
        }
        let per_mode = controller.per_mode_displacements(self.state_hat().len(), &features);
        let per_mode_max = per_mode
            .iter()
            .fold(0.0_f64, |acc, d| acc.max(d.abs()));
        if !per_mode_max.is_finite() {
            return Err("non-finite per-mode displacement".into());
        }
        // The capped per-mode displacement is zero for the untrained
        // controller; a trained controller's displacement is reported and
        // capped here but the integrator step below remains the scalar-dt
        // IFRK4 step, preserving the solver's Fourier/Leray identities.
        debug_assert!(per_mode_max <= controller.per_mode_cap);
        self.step(dt_used)?;
        controller.record_state(self.state_hat(), dt_used, log_scale);
        Ok(LearnedStepReport {
            dt_used,
            dt_proposed,
            base_dt,
            cfl_dt,
            log_scale,
            residual_rms,
            update_rms,
            per_mode_max_displacement: per_mode_max,
            energy: diag.energy,
            enstrophy: diag.enstrophy,
            divergence_rms: diag.divergence_rms,
            finite: diag.finite && dt_used.is_finite(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zero_init_controller_is_exactly_neutral() {
        let controller = LearnedScaleController::new_zero();
        let features = controller.make_features(0.1, 0.125, 0.5, 1.0, 1.0e-15, 0.0, 1.0);
        assert_eq!(features.len(), LEARNED_INPUT_DIM);
        assert!(features.iter().all(|f| f.is_finite()));
        assert_eq!(controller.predict_log_scale(&features), 0.0);
        let (dt, log_scale) = controller.predict_dt(0.005, 0.05, &features);
        assert_eq!(dt, 0.005);
        assert_eq!(log_scale, 0.0);
        let per_mode = controller.per_mode_displacements(1000, &features);
        assert!(per_mode.iter().all(|d| *d == 0.0));
    }

    #[test]
    fn soft_clip_bounds_and_silu_at_zero() {
        assert_eq!(soft_clip(0.0), 0.0);
        assert!(soft_clip(1.0e6).abs() <= 10.0);
        assert!(soft_clip(-1.0e6).abs() <= 10.0);
        assert_eq!(soft_clip(f64::NAN), 0.0);
        assert_eq!(silu(0.0), 0.0);
        assert!(silu(1.0) > 0.0 && silu(1.0) < 1.0);
    }

    #[test]
    fn dat_cap_preserves_zero_and_truncates() {
        let capped = LearnedScaleController::cap_displacement(&[0.0, 1.0, -1.0, 0.05], 0.25);
        assert_eq!(capped, vec![0.0, 0.25, -0.25, 0.05]);
    }

    #[test]
    fn bb_fallback_is_finite_cfl_clamped_and_banded() {
        let mut controller = LearnedScaleController::new_zero();
        controller.use_analytic_fallback = true;
        // No history yet: fallback is exactly the base step.
        assert_eq!(controller.analytic_fallback_dt(0.005, 0.05), 0.005);
        let state: Vec<Complex64> = (0..64).map(|i| Complex64::new(i as f64 * 0.01, 0.0)).collect();
        controller.record_state(&state, 0.005, 0.0);
        let state2: Vec<Complex64> = state.iter().map(|z| z * 0.99).collect();
        controller.record_state(&state2, 0.005, 0.0);
        let state3: Vec<Complex64> = state2.iter().map(|z| z * 0.98).collect();
        controller.record_state(&state3, 0.005, 0.0);
        let dt = controller.analytic_fallback_dt(0.005, 0.05);
        assert!(dt.is_finite() && dt > 0.0 && dt <= 0.05);
        assert!(dt >= 0.5 * 0.005 && dt <= 2.0 * 0.005);
    }

    #[test]
    fn tgv_learned_matches_ifrk4_baseline_over_200_steps() {
        let (n, nu, dt, steps) = (32usize, 0.05_f64, 0.005_f64, 200usize);
        let mut baseline = SpectralSolver::new(n, nu).unwrap();
        baseline.step_many(dt, steps).unwrap();
        let base_diag = baseline.diagnostics();

        let mut learned = SpectralSolver::new(n, nu).unwrap();
        let mut controller = LearnedScaleController::new_zero();
        for _ in 0..steps {
            let report = learned
                .step_with_learned_scale(&mut controller, dt, 0.4)
                .unwrap();
            assert_eq!(report.dt_used, dt);
            assert_eq!(report.log_scale, 0.0);
            assert_eq!(report.per_mode_max_displacement, 0.0);
            assert!(report.finite);
        }
        let learned_diag = learned.diagnostics();
        let energy_diff = (learned_diag.energy - base_diag.energy).abs();
        eprintln!(
            "TGV N={n} steps={steps} dt={dt} energy_baseline={:.15e} energy_learned={:.15e} diff={energy_diff:.3e} div_rms={:.3e}",
            base_diag.energy, learned_diag.energy, learned_diag.divergence_rms
        );
        assert!(energy_diff < 1.0e-9, "energy diff {energy_diff:e}");
        assert!(learned_diag.divergence_rms < 1.0e-12, "div {}", learned_diag.divergence_rms);
        assert!(learned_diag.finite && learned_diag.energy.is_finite());
        assert_eq!(learned.steps(), baseline.steps());
        assert!((learned.time() - baseline.time()).abs() < 1.0e-12);
    }

    #[test]
    fn tgv_learned_no_nan_at_n32_and_n64() {
        for (n, steps) in [(32usize, 50usize), (64usize, 20usize)] {
            let mut solver = SpectralSolver::new(n, 0.05).unwrap();
            let mut controller = LearnedScaleController::new_zero();
            for _ in 0..steps {
                solver
                    .step_with_learned_scale(&mut controller, 0.005, 0.4)
                    .unwrap();
            }
            let diag = solver.diagnostics();
            eprintln!(
                "TGV learned N={n} steps={steps} energy={:.12e} enstrophy={:.12e} div_rms={:.3e} finite={}",
                diag.energy, diag.enstrophy, diag.divergence_rms, diag.finite
            );
            assert!(diag.finite);
            assert!(diag.energy.is_finite() && diag.enstrophy.is_finite());
            assert!(diag.divergence_rms < 1.0e-12, "N={n} div {}", diag.divergence_rms);
            assert!(solver.state_hat().iter().all(|z| z.re.is_finite() && z.im.is_finite()));
        }
    }
}
