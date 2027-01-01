//! Dealiased Fourier pseudo-spectral Navier--Stokes solver.
//!
//! This is a direct Rust implementation of `navier_spectral_core.py`: the
//! periodic box is `[0, 2π)^3`, the nonlinear term is the rotational form
//! `P_L[(curl u) × u]`, componentwise Orszag 2/3 dealiasing is applied before
//! and after the physical-space product, and viscosity is integrated by the
//! same integrating-factor RK4 formula.

use crate::convention::SpectralConventionMetadata;
use num_complex::Complex64;
use rustfft::{Fft, FftPlanner};
use serde::Serialize;
use std::{
    cell::{Cell, RefCell},
    f64::consts::TAU,
    sync::Arc,
};

const COMPONENTS: usize = 3;

/// DeWitt traceless-strain vortex-stretching ceiling `sqrt(2/3)`.
pub const DEWITT_CEILING: f64 = 0.816_496_580_927_726;
/// Betchov traceless symmetric cubic invariant ceiling `1 / sqrt(6)`.
pub const BETCHOV_CEILING: f64 = 0.408_248_290_463_863_1;
const DEFAULT_EPS_STRAIN: f64 = 1.0e-12;
const DEFAULT_EPS_OMEGA2: f64 = 1.0e-24;
const FFT_TILE: usize = 8;

/// Uncapped mathematical + physical-address-space grid validator.
/// Only rejects mathematically invalid grids (`n < 4` or odd) or integer/allocation
/// overflow on `3 * n^3 * sizeof(Complex64)` — no arbitrary resolution ceiling.
fn validate_grid(n: usize) -> Result<usize, String> {
    if n < 4 || !n.is_multiple_of(2) {
        return Err("grid must be an even integer >= 4".into());
    }
    let len = n.checked_pow(3).ok_or("grid allocation overflow")?;
    let _bytes = len
        .checked_mul(COMPONENTS)
        .and_then(|v| v.checked_mul(std::mem::size_of::<Complex64>()))
        .ok_or("grid allocation overflow")?;
    Ok(len)
}

pub(crate) const ENERGY_BUDGET_QUADRATURE: &str = "trapezoidal-diagnostics-observations";

#[derive(Clone, Copy, Debug)]
pub(crate) struct EnergyBudgetSnapshot {
    pub initial_energy: f64,
    pub cumulative_energy_dissipation: f64,
    pub energy_balance_defect: f64,
    pub energy_balance_relative_error: f64,
    pub mean_energy_dissipation_rate: f64,
    pub minimum_sampled_energy_dissipation_rate: f64,
    pub minimum_sampled_dissipation_time: f64,
    pub start_time: f64,
    pub end_time: f64,
    pub max_interval: f64,
    pub samples: u32,
    pub applicable: bool,
}

impl EnergyBudgetSnapshot {
    pub(crate) fn finite(self) -> bool {
        !self.applicable
            || [
                self.initial_energy,
                self.cumulative_energy_dissipation,
                self.energy_balance_defect,
                self.energy_balance_relative_error,
                self.mean_energy_dissipation_rate,
                self.minimum_sampled_energy_dissipation_rate,
                self.minimum_sampled_dissipation_time,
                self.start_time,
                self.end_time,
                self.max_interval,
            ]
            .into_iter()
            .all(f64::is_finite)
    }
}

#[derive(Clone, Debug)]
pub(crate) struct EnergyBudgetTracker {
    initial_energy: Cell<f64>,
    cumulative_energy_dissipation: Cell<f64>,
    last_time: Cell<f64>,
    last_rate: Cell<f64>,
    minimum_rate: Cell<f64>,
    minimum_rate_time: Cell<f64>,
    start_time: Cell<f64>,
    max_interval: Cell<f64>,
    samples: Cell<u32>,
    applicable: Cell<bool>,
}

impl EnergyBudgetTracker {
    pub(crate) fn new(initial_energy: f64, initial_rate: f64) -> Self {
        Self {
            initial_energy: Cell::new(initial_energy),
            cumulative_energy_dissipation: Cell::new(0.0),
            last_time: Cell::new(0.0),
            last_rate: Cell::new(initial_rate),
            minimum_rate: Cell::new(initial_rate),
            minimum_rate_time: Cell::new(0.0),
            start_time: Cell::new(0.0),
            max_interval: Cell::new(0.0),
            samples: Cell::new(1),
            applicable: Cell::new(true),
        }
    }

    pub(crate) fn reset(&self, time: f64, initial_energy: f64, initial_rate: f64) {
        self.initial_energy.set(initial_energy);
        self.cumulative_energy_dissipation.set(0.0);
        self.last_time.set(time);
        self.last_rate.set(initial_rate);
        self.minimum_rate.set(initial_rate);
        self.minimum_rate_time.set(time);
        self.start_time.set(time);
        self.max_interval.set(0.0);
        self.samples.set(1);
        self.applicable.set(true);
    }

    pub(crate) fn invalidate(&self) {
        self.applicable.set(false);
    }

    pub(crate) fn observe(
        &self,
        time: f64,
        energy: f64,
        energy_dissipation_rate: f64,
    ) -> EnergyBudgetSnapshot {
        let last_time = self.last_time.get();
        if self.applicable.get()
            && self.samples.get() == 1
            && time == self.start_time.get()
            && last_time == time
        {
            self.initial_energy.set(energy);
            self.last_rate.set(energy_dissipation_rate);
            self.minimum_rate.set(energy_dissipation_rate);
            self.minimum_rate_time.set(time);
        }
        if self.applicable.get() && time > last_time {
            let width = time - last_time;
            let increment = 0.5 * width * (self.last_rate.get() + energy_dissipation_rate);
            self.max_interval.set(self.max_interval.get().max(width));
            self.cumulative_energy_dissipation
                .set(self.cumulative_energy_dissipation.get() + increment);
            self.last_time.set(time);
            self.last_rate.set(energy_dissipation_rate);
            self.samples.set(self.samples.get().saturating_add(1));
        }
        if self.applicable.get() && energy_dissipation_rate < self.minimum_rate.get() {
            self.minimum_rate.set(energy_dissipation_rate);
            self.minimum_rate_time.set(time);
        }

        let applicable = self.applicable.get();
        let initial_energy = self.initial_energy.get();
        let cumulative = self.cumulative_energy_dissipation.get();
        let end_time = self.last_time.get();
        let width = end_time - self.start_time.get();
        let defect = if applicable {
            energy + cumulative - initial_energy
        } else {
            f64::NAN
        };
        let relative_error = if !applicable {
            f64::NAN
        } else if initial_energy != 0.0 {
            defect / initial_energy
        } else if defect == 0.0 {
            0.0
        } else {
            f64::NAN
        };
        let mean_rate = if !applicable {
            f64::NAN
        } else if width > 0.0 {
            cumulative / width
        } else {
            energy_dissipation_rate
        };
        EnergyBudgetSnapshot {
            initial_energy,
            cumulative_energy_dissipation: if applicable { cumulative } else { f64::NAN },
            energy_balance_defect: defect,
            energy_balance_relative_error: relative_error,
            mean_energy_dissipation_rate: mean_rate,
            minimum_sampled_energy_dissipation_rate: if applicable {
                self.minimum_rate.get()
            } else {
                f64::NAN
            },
            minimum_sampled_dissipation_time: if applicable {
                self.minimum_rate_time.get()
            } else {
                f64::NAN
            },
            start_time: self.start_time.get(),
            end_time,
            max_interval: self.max_interval.get(),
            samples: self.samples.get(),
            applicable,
        }
    }
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Diagnostics {
    pub time: f64,
    pub energy: f64,
    pub enstrophy: f64,
    pub velocity_rms: f64,
    pub vorticity_rms: f64,
    pub divergence_rms: f64,
    pub max_speed: f64,
    pub max_vorticity: f64,
    pub energy_dissipation_rate: f64,
    #[serde(rename = "initialEnergy")]
    pub initial_energy: f64,
    #[serde(rename = "cumulativeEnergyDissipation")]
    pub cumulative_energy_dissipation: f64,
    #[serde(rename = "energyBalanceDefect")]
    pub energy_balance_defect: f64,
    #[serde(rename = "energyBalanceRelativeError")]
    pub energy_balance_relative_error: f64,
    #[serde(rename = "meanEnergyDissipationRate")]
    pub mean_energy_dissipation_rate: f64,
    #[serde(rename = "minimumSampledEnergyDissipationRate")]
    pub minimum_sampled_energy_dissipation_rate: f64,
    #[serde(rename = "minimumSampledDissipationTime")]
    pub minimum_sampled_dissipation_time: f64,
    #[serde(rename = "energyBudgetStartTime")]
    pub energy_budget_start_time: f64,
    #[serde(rename = "energyBudgetEndTime")]
    pub energy_budget_end_time: f64,
    #[serde(rename = "energyBudgetMaxInterval")]
    pub energy_budget_max_interval: f64,
    #[serde(rename = "energyBudgetSamples")]
    pub energy_budget_samples: u32,
    #[serde(rename = "energyBudgetQuadrature")]
    pub energy_budget_quadrature: &'static str,
    #[serde(rename = "energyBalanceApplicable")]
    pub energy_balance_applicable: bool,
    pub high_frequency_energy_fraction: f64,
    pub tail_start_fraction_of_dealias_cutoff: f64,
    pub tail_tolerance: f64,
    pub underresolved: bool,
    pub finite: bool,
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct AdvanceReport {
    pub elapsed: f64,
    pub substeps: usize,
    pub rejected_steps: usize,
    pub min_dt: f64,
    pub max_dt: f64,
    pub max_cfl: f64,
    pub max_tail_energy_fraction: f64,
    pub underresolved: bool,
}

/// DeWitt traceless-strain and Betchov cubic diagnostics at the current time.
#[derive(Clone, Copy, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DeWittBetchovDiagnostics {
    pub time: f64,
    pub max_stretching_efficiency: f64,
    pub max_betchov_ratio: f64,
    pub max_strain_frob: f64,
    pub max_vorticity: f64,
    pub mean_stretch: f64,
    pub mean_tr_s3: f64,
    pub betchov_integral_residual: f64,
    pub enstrophy: f64,
    pub mean_strain_sq: f64,
    pub dewitt_ceiling: f64,
    pub betchov_ceiling: f64,
    pub dewitt_bound_satisfied: bool,
    pub betchov_bound_satisfied: bool,
    pub finite: bool,
}

/// Single observation recorded by [`OsgoodBlowupMonitor`].
#[derive(Clone, Copy, Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct OsgoodObservation {
    pub time: f64,
    pub max_vorticity: f64,
    pub max_strain_frob: f64,
    pub max_stretching_efficiency: f64,
    pub max_betchov_ratio: f64,
    pub bkm_integral: f64,
    pub vorticity_growth_rate: f64,
    pub bkm_t_star_estimate: Option<f64>,
    pub critical_mild_t_star_estimate: Option<f64>,
    pub dt_osgood: f64,
}

/// Adaptive blow-up monitor tracking `||omega(t)||_inf` against BKM
/// `1 / (T* - t)` and CriticalMild `(T* - t)^(-1/4)` scaling alongside a
/// DeWitt-sharpened stretching timestep `dt_osgood`.
#[derive(Clone, Debug)]
pub struct OsgoodBlowupMonitor {
    safety: f64,
    dt_max: f64,
    bkm_integral: f64,
    observations: Vec<OsgoodObservation>,
}

impl OsgoodBlowupMonitor {
    pub fn new(safety: f64, dt_max: f64) -> Result<Self, String> {
        if !safety.is_finite() || safety <= 0.0 {
            return Err("safety must be finite and positive".into());
        }
        if !dt_max.is_finite() || dt_max <= 0.0 {
            return Err("dt_max must be finite and positive".into());
        }
        Ok(Self {
            safety,
            dt_max,
            bkm_integral: 0.0,
            observations: Vec::new(),
        })
    }

    pub fn observe(
        &mut self,
        time: f64,
        max_vorticity: f64,
        max_strain_frob: f64,
        max_stretching_efficiency: f64,
        max_betchov_ratio: f64,
    ) -> Result<OsgoodObservation, String> {
        if ![
            time,
            max_vorticity,
            max_strain_frob,
            max_stretching_efficiency,
            max_betchov_ratio,
        ]
        .into_iter()
        .all(f64::is_finite)
        {
            return Err("OsgoodBlowupMonitor inputs must be finite".into());
        }
        if let Some(prev) = self.observations.last()
            && time < prev.time
        {
            return Err("OsgoodBlowupMonitor requires non-decreasing times".into());
        }

        let mut growth_rate = 0.0;
        let mut bkm_t_star = None;
        let mut cm_t_star = None;
        if let Some(prev) = self.observations.last() {
            let dt = time - prev.time;
            if dt > 0.0 {
                self.bkm_integral += 0.5 * dt * (prev.max_vorticity + max_vorticity);
                if prev.max_vorticity > 0.0 && max_vorticity > 0.0 {
                    growth_rate = (max_vorticity.ln() - prev.max_vorticity.ln()) / dt;
                }
                if max_vorticity > prev.max_vorticity && prev.max_vorticity > 0.0 {
                    let inv_prev = 1.0 / prev.max_vorticity;
                    let inv_curr = 1.0 / max_vorticity;
                    let slope_inv = (inv_curr - inv_prev) / dt;
                    if slope_inv < -1.0e-15 {
                        bkm_t_star = Some(time - inv_curr / slope_inv);
                    }
                    let y_prev = inv_prev.powi(4);
                    let y_curr = inv_curr.powi(4);
                    let slope_y = (y_curr - y_prev) / dt;
                    if slope_y < -1.0e-30 {
                        cm_t_star = Some(time - y_curr / slope_y);
                    }
                }
            }
        }

        let eff_capped = max_stretching_efficiency.clamp(0.0, DEWITT_CEILING);
        let stretch_rate = (eff_capped * max_strain_frob)
            .max(max_vorticity)
            .max(1.0e-12);
        let dt_osgood = self.dt_max.min(self.safety / stretch_rate);

        let obs = OsgoodObservation {
            time,
            max_vorticity,
            max_strain_frob,
            max_stretching_efficiency,
            max_betchov_ratio,
            bkm_integral: self.bkm_integral,
            vorticity_growth_rate: growth_rate,
            bkm_t_star_estimate: bkm_t_star,
            critical_mild_t_star_estimate: cm_t_star,
            dt_osgood,
        };
        self.observations.push(obs);
        Ok(obs)
    }

    pub fn observe_diagnostics(
        &mut self,
        diag: &DeWittBetchovDiagnostics,
    ) -> Result<OsgoodObservation, String> {
        self.observe(
            diag.time,
            diag.max_vorticity,
            diag.max_strain_frob,
            diag.max_stretching_efficiency,
            diag.max_betchov_ratio,
        )
    }

    pub fn observations(&self) -> &[OsgoodObservation] {
        &self.observations
    }

    pub fn bkm_integral(&self) -> f64 {
        self.bkm_integral
    }
}

#[derive(Default)]
struct FftScratch {
    scratch: Vec<Complex64>,
    plane: Vec<Complex64>,
    slab: Vec<Complex64>,
}

#[derive(Default)]
struct StepWorkspace {
    cached_dt: f64,
    e_full: Vec<f64>,
    e_half: Vec<f64>,
    a: Vec<Complex64>,
    bc: Vec<Complex64>,
    cd: Vec<Complex64>,
    stage: Vec<Complex64>,
    vel: Vec<Complex64>,
    curl: Vec<Complex64>,
}

impl Clone for StepWorkspace {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl StepWorkspace {
    fn ensure_buffers(&mut self, total: usize) {
        if self.a.len() != total {
            self.a.resize(total, Complex64::default());
            self.bc.resize(total, Complex64::default());
            self.cd.resize(total, Complex64::default());
            self.stage.resize(total, Complex64::default());
            self.vel.resize(total, Complex64::default());
            self.curl.resize(total, Complex64::default());
        }
    }

    fn ensure_factors(&mut self, dt: f64, viscosity: f64, k2: &[f64]) {
        if self.cached_dt == dt && self.e_full.len() == k2.len() {
            return;
        }
        self.e_full.resize(k2.len(), 0.0);
        self.e_half.resize(k2.len(), 0.0);
        let neg_nu_dt = -viscosity * dt;
        let neg_half_nu_dt = -0.5 * viscosity * dt;
        for (q, &v) in k2.iter().enumerate() {
            self.e_full[q] = (neg_nu_dt * v).exp();
            self.e_half[q] = (neg_half_nu_dt * v).exp();
        }
        self.cached_dt = dt;
    }
}

pub struct SpectralSolver {
    n: usize,
    len: usize,
    viscosity: f64,
    time: f64,
    steps: u64,
    max_tail_energy_fraction: f64,
    underresolved: bool,
    energy_budget: EnergyBudgetTracker,
    state: Vec<Complex64>,
    wave: Vec<[f64; 3]>,
    k2: Vec<f64>,
    inv_k2: Vec<f64>,
    dealias: Vec<bool>,
    fft_forward: Arc<dyn Fft<f64>>,
    fft_inverse: Arc<dyn Fft<f64>>,
    fft_scratch: RefCell<FftScratch>,
    workspace: StepWorkspace,
}

impl Clone for SpectralSolver {
    fn clone(&self) -> Self {
        Self {
            n: self.n,
            len: self.len,
            viscosity: self.viscosity,
            time: self.time,
            steps: self.steps,
            max_tail_energy_fraction: self.max_tail_energy_fraction,
            underresolved: self.underresolved,
            energy_budget: self.energy_budget.clone(),
            state: self.state.clone(),
            wave: self.wave.clone(),
            k2: self.k2.clone(),
            inv_k2: self.inv_k2.clone(),
            dealias: self.dealias.clone(),
            fft_forward: Arc::clone(&self.fft_forward),
            fft_inverse: Arc::clone(&self.fft_inverse),
            fft_scratch: RefCell::new(FftScratch::default()),
            workspace: StepWorkspace::default(),
        }
    }
}

impl SpectralSolver {
    pub fn new(n: usize, viscosity: f64) -> Result<Self, String> {
        let len = validate_grid(n)?;
        if !viscosity.is_finite() || viscosity < 0.0 {
            return Err("viscosity must be finite and nonnegative".into());
        }
        let mut planner = FftPlanner::<f64>::new();
        let fft_forward = planner.plan_fft_forward(n);
        let fft_inverse = planner.plan_fft_inverse(n);
        let cutoff = n as f64 / 3.0;
        let frequencies: Vec<f64> = (0..n)
            .map(|i| {
                if i < n / 2 {
                    i as f64
                } else {
                    i as f64 - n as f64
                }
            })
            .collect();
        let mut wave = Vec::with_capacity(len);
        let mut k2 = Vec::with_capacity(len);
        let mut inv_k2 = Vec::with_capacity(len);
        let mut dealias = Vec::with_capacity(len);
        for i in 0..n {
            for j in 0..n {
                for k in 0..n {
                    let w = [frequencies[i], frequencies[j], frequencies[k]];
                    let norm2 = w[0] * w[0] + w[1] * w[1] + w[2] * w[2];
                    wave.push(w);
                    k2.push(norm2);
                    inv_k2.push(if norm2 == 0.0 { 0.0 } else { 1.0 / norm2 });
                    dealias.push(w.into_iter().all(|value| value.abs() < cutoff));
                }
            }
        }
        let mut result = Self {
            n,
            len,
            viscosity,
            time: 0.0,
            steps: 0,
            max_tail_energy_fraction: 0.0,
            underresolved: false,
            energy_budget: EnergyBudgetTracker::new(0.0, 0.0),
            state: vec![Complex64::default(); COMPONENTS * len],
            wave,
            k2,
            inv_k2,
            dealias,
            fft_forward,
            fft_inverse,
            fft_scratch: RefCell::new(FftScratch::default()),
            workspace: StepWorkspace::default(),
        };
        result.reset_taylor_green();
        Ok(result)
    }

    pub fn n(&self) -> usize {
        self.n
    }
    pub fn viscosity(&self) -> f64 {
        self.viscosity
    }
    pub fn metadata(&self) -> SpectralConventionMetadata {
        SpectralConventionMetadata::new(self.n, self.viscosity)
    }
    pub fn time(&self) -> f64 {
        self.time
    }
    pub fn steps(&self) -> u64 {
        self.steps
    }
    pub fn state_hat(&self) -> &[Complex64] {
        &self.state
    }

    pub fn reset_taylor_green(&mut self) {
        let mut physical = vec![Complex64::default(); COMPONENTS * self.len];
        for i in 0..self.n {
            let x = TAU * i as f64 / self.n as f64;
            for j in 0..self.n {
                let y = TAU * j as f64 / self.n as f64;
                for k in 0..self.n {
                    let z = TAU * k as f64 / self.n as f64;
                    let q = self.index(i, j, k);
                    physical[q] = Complex64::new(x.sin() * y.cos() * z.cos(), 0.0);
                    physical[self.len + q] = Complex64::new(-x.cos() * y.sin() * z.cos(), 0.0);
                }
            }
        }
        self.transform_components(&mut physical, false);
        self.project(&mut physical);
        self.state = physical;
        self.time = 0.0;
        self.steps = 0;
        self.reset_resolution_warning();
        self.energy_budget.reset(0.0, 0.125, 0.75 * self.viscosity);
    }

    pub fn reset_zero(&mut self) {
        self.state.fill(Complex64::default());
        self.time = 0.0;
        self.steps = 0;
        self.reset_resolution_warning();
        self.energy_budget.reset(0.0, 0.0, 0.0);
    }

    /// Divergence-free shear `u=(sin(mode*y),0,0)`, an exact viscous mode.
    pub fn reset_shear(&mut self, mode: usize) -> Result<(), String> {
        if mode == 0 || mode as f64 >= self.n as f64 / 3.0 {
            return Err("shear mode must satisfy 0 < mode < n/3".into());
        }
        let mut physical = vec![Complex64::default(); COMPONENTS * self.len];
        for i in 0..self.n {
            for j in 0..self.n {
                let y = TAU * j as f64 / self.n as f64;
                for k in 0..self.n {
                    physical[self.index(i, j, k)] = Complex64::new((mode as f64 * y).sin(), 0.0);
                }
            }
        }
        self.transform_components(&mut physical, false);
        self.project(&mut physical);
        self.state = physical;
        self.time = 0.0;
        self.steps = 0;
        self.reset_resolution_warning();
        self.energy_budget
            .reset(0.0, 0.25, 0.5 * self.viscosity * (mode as f64).powi(2));
        Ok(())
    }

    pub fn set_state_hat(&mut self, mut state: Vec<Complex64>) -> Result<(), String> {
        if state.len() != COMPONENTS * self.len {
            return Err(format!(
                "spectral state must have {} complex values",
                COMPONENTS * self.len
            ));
        }
        if state.iter().any(|z| !z.re.is_finite() || !z.im.is_finite()) {
            return Err("spectral state must be finite".into());
        }
        self.project(&mut state);
        if state.iter().any(|z| !z.re.is_finite() || !z.im.is_finite()) {
            return Err("Leray projection produced a non-finite spectral state".into());
        }
        self.state = state;
        self.time = 0.0;
        self.steps = 0;
        self.reset_resolution_warning();
        let (energy, enstrophy) = self.spectral_energy_enstrophy();
        self.energy_budget
            .reset(0.0, energy, 2.0 * self.viscosity * enstrophy);
        Ok(())
    }

    pub fn step(&mut self, dt: f64) -> Result<(), String> {
        self.step_internal(dt, None)
    }

    pub fn step_with_forcing<F>(&mut self, dt: f64, forcing: F) -> Result<(), String>
    where
        F: Fn(f64) -> Vec<Complex64>,
    {
        self.step_internal(dt, Some(&forcing))
    }

    /// One IFRK4 step through the unified E8 spectral kernel
    /// (`e8/spectral_step.e8`, double-single f32 arithmetic with
    /// transcendentals/divisions as f64-derived DS tables), admitted only
    /// through the identity gate in `crate::e8_kernel::bridge`.
    ///
    /// Convergence contract (Z8FLUID-1212): this is the ONE spectral
    /// step uniting the CPU f64 (rustfft), WebGPU f32 (WGSL) and WASM
    /// paths at the algorithm/convention level. Production default
    /// remains `step` (rustfft): the E8 DFT is a naive O(n^4) line
    /// transform vs rustfft's O(n^3 log n), so `step_e8` is opt-in for
    /// parity/consumers that name the E8 route, never a silent swap.
    /// Native-only (no dlopen on wasm32); no forcing (the E8 kernel
    /// carries no forcing term — use `step_with_forcing` for that).
    /// Refuses with the typed bridge state when the twin is not
    /// admitted; never falls back silently.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn step_e8(&mut self, dt: f64) -> Result<(), String> {
        use crate::e8_kernel::bridge::{load_bridge, Backend, E8Bridge};
        if !dt.is_finite() || dt <= 0.0 {
            return Err("dt must be finite and positive".into());
        }
        let next_time = self.time + dt;
        if !next_time.is_finite() || next_time == self.time {
            return Err("dt cannot be represented at the current time".into());
        }
        static CACHE: std::sync::OnceLock<
            std::sync::Mutex<Option<E8Bridge>>,
        > = std::sync::OnceLock::new();
        let cache = CACHE.get_or_init(|| std::sync::Mutex::new(None));
        let mut guard = cache
            .lock()
            .map_err(|_| "e8 bridge cache lock poisoned".to_string())?;
        if guard.is_none() {
            *guard = load_bridge().bridge;
        }
        let bridge = guard
            .as_mut()
            .ok_or_else(|| "e8 bridge not admitted".to_string())?;
        let outcome = bridge.try_step(&self.state, self.n, self.viscosity, dt);
        if outcome.backend != Backend::E8 {
            return Err(format!(
                "e8 bridge fell back to reference: {}",
                bridge.state_str()
            ));
        }
        if outcome
            .state
            .iter()
            .any(|z| !z.re.is_finite() || !z.im.is_finite())
        {
            return Err("non-finite spectral state produced".into());
        }
        self.state = outcome.state;
        self.time = next_time;
        self.steps += 1;
        self.update_resolution_warning();
        self.energy_budget.invalidate();
        Ok(())
    }

    fn step_internal(
        &mut self,
        dt: f64,
        forcing: Option<&dyn Fn(f64) -> Vec<Complex64>>,
    ) -> Result<(), String> {
        if !dt.is_finite() || dt <= 0.0 {
            return Err("dt must be finite and positive".into());
        }
        let next_time = self.time + dt;
        if !next_time.is_finite() || next_time == self.time {
            return Err("dt cannot be represented at the current time".into());
        }
        let len = self.len;
        let total = COMPONENTS * len;
        let mut ws = std::mem::take(&mut self.workspace);
        ws.ensure_buffers(total);
        ws.ensure_factors(dt, self.viscosity, &self.k2);

        let result = (|| -> Result<(), String> {
            // Stage 1: a = scaled_rhs(u_n, t)
            self.scaled_rhs_into(
                &self.state,
                dt,
                forcing,
                self.time,
                &mut ws.vel,
                &mut ws.curl,
                &mut ws.a,
            )?;

            // Stage 2: stage = e_half * (u_n + 0.5 * a), bc = scaled_rhs(stage, t + dt/2)
            for component in 0..COMPONENTS {
                let offset = component * len;
                let s_slice = &self.state[offset..offset + len];
                let a_slice = &ws.a[offset..offset + len];
                let out_slice = &mut ws.stage[offset..offset + len];
                for q in 0..len {
                    out_slice[q] = ws.e_half[q] * (s_slice[q] + 0.5 * a_slice[q]);
                }
            }
            self.scaled_rhs_into(
                &ws.stage,
                dt,
                forcing,
                self.time + 0.5 * dt,
                &mut ws.vel,
                &mut ws.curl,
                &mut ws.bc,
            )?;

            // Stage 3: stage = e_half * u_n + 0.5 * b, cd = scaled_rhs(stage, t + dt/2)
            for component in 0..COMPONENTS {
                let offset = component * len;
                let s_slice = &self.state[offset..offset + len];
                let b_slice = &ws.bc[offset..offset + len];
                let out_slice = &mut ws.stage[offset..offset + len];
                for q in 0..len {
                    out_slice[q] = ws.e_half[q] * s_slice[q] + 0.5 * b_slice[q];
                }
            }
            self.scaled_rhs_into(
                &ws.stage,
                dt,
                forcing,
                self.time + 0.5 * dt,
                &mut ws.vel,
                &mut ws.curl,
                &mut ws.cd,
            )?;

            // Stage 4 input: stage = e_full * u_n + e_half * c
            // Accumulate b + c into ws.bc so ws.cd can be reused for stage 4 output d.
            for component in 0..COMPONENTS {
                let offset = component * len;
                let s_slice = &self.state[offset..offset + len];
                let b_slice = &mut ws.bc[offset..offset + len];
                let c_slice = &ws.cd[offset..offset + len];
                let out_slice = &mut ws.stage[offset..offset + len];
                for q in 0..len {
                    let c_val = c_slice[q];
                    out_slice[q] = ws.e_full[q] * s_slice[q] + ws.e_half[q] * c_val;
                    b_slice[q] += c_val;
                }
            }
            self.scaled_rhs_into(
                &ws.stage,
                dt,
                forcing,
                self.time + dt,
                &mut ws.vel,
                &mut ws.curl,
                &mut ws.cd,
            )?;

            // Landauer-fused final IFRK4 combine + Leray projection + finiteness check in one pass:
            // eliminates a full-grid complex read+write DRAM pass (3 * N^3 * 16 bytes) per step.
            let sixth = 1.0 / 6.0;
            let (ox, o_rest) = ws.stage.split_at_mut(len);
            let (oy, oz) = o_rest.split_at_mut(len);
            let s0 = &self.state[..len];
            let s1 = &self.state[len..2 * len];
            let s2 = &self.state[2 * len..3 * len];
            let a0 = &ws.a[..len];
            let a1 = &ws.a[len..2 * len];
            let a2 = &ws.a[2 * len..3 * len];
            let bc0 = &ws.bc[..len];
            let bc1 = &ws.bc[len..2 * len];
            let bc2 = &ws.bc[2 * len..3 * len];
            let d0 = &ws.cd[..len];
            let d1 = &ws.cd[len..2 * len];
            let d2 = &ws.cd[2 * len..3 * len];
            let mut all_finite = true;
            for q in 0..len {
                let ef = ws.e_full[q];
                let eh2 = 2.0 * ws.e_half[q];
                let mut v0 = ef * s0[q] + (ef * a0[q] + eh2 * bc0[q] + d0[q]) * sixth;
                let mut v1 = ef * s1[q] + (ef * a1[q] + eh2 * bc1[q] + d1[q]) * sixth;
                let mut v2 = ef * s2[q] + (ef * a2[q] + eh2 * bc2[q] + d2[q]) * sixth;
                let inv = self.inv_k2[q];
                if inv != 0.0 {
                    let [kx, ky, kz] = self.wave[q];
                    let scale = (kx * v0 + ky * v1 + kz * v2) * inv;
                    v0 -= kx * scale;
                    v1 -= ky * scale;
                    v2 -= kz * scale;
                }
                ox[q] = v0;
                oy[q] = v1;
                oz[q] = v2;
                if !(v0.re.is_finite()
                    && v0.im.is_finite()
                    && v1.re.is_finite()
                    && v1.im.is_finite()
                    && v2.re.is_finite()
                    && v2.im.is_finite())
                {
                    all_finite = false;
                }
            }
            if !all_finite {
                return Err("non-finite spectral state produced".into());
            }
            std::mem::swap(&mut self.state, &mut ws.stage);
            self.time = next_time;
            self.steps += 1;
            self.update_resolution_warning();
            if forcing.is_some() {
                self.energy_budget.invalidate();
            }
            Ok(())
        })();

        self.workspace = ws;
        result
    }

    pub fn step_many(&mut self, dt: f64, steps: usize) -> Result<(), String> {
        for _ in 0..steps {
            self.step(dt)?;
        }
        Ok(())
    }

    pub fn stable_dt(&self, cfl: f64) -> Result<f64, String> {
        if !cfl.is_finite() || cfl <= 0.0 {
            return Err("CFL limit must be finite and positive".into());
        }
        let speed = self.max_speed()?;
        Ok(if speed == 0.0 {
            f64::INFINITY
        } else {
            cfl * (TAU / self.n as f64) / speed
        })
    }

    /// Advance an exact duration with bounded fixed IFRK4 substeps and an
    /// independent advective CFL guard. This is not an error-adaptive solve.
    pub fn advance_bounded(
        &mut self,
        duration: f64,
        max_dt: f64,
        cfl: f64,
        max_substeps: usize,
    ) -> Result<AdvanceReport, String> {
        if !duration.is_finite() || duration < 0.0 {
            return Err("duration must be finite and nonnegative".into());
        }
        if !max_dt.is_finite() || max_dt <= 0.0 {
            return Err("max_dt must be finite and positive".into());
        }
        if !cfl.is_finite() || cfl <= 0.0 {
            return Err("CFL limit must be finite and positive".into());
        }
        if max_substeps == 0 {
            return Err("max_substeps must be >= 1".into());
        }
        if duration == 0.0 {
            return Ok(AdvanceReport {
                elapsed: 0.0,
                substeps: 0,
                rejected_steps: 0,
                min_dt: 0.0,
                max_dt: 0.0,
                max_cfl: 0.0,
                max_tail_energy_fraction: self.max_tail_energy_fraction,
                underresolved: self.underresolved,
            });
        }
        let start_time = self.time;
        let target = start_time + duration;
        if !target.is_finite() || target == start_time {
            return Err("duration cannot be represented at the current time".into());
        }
        let dx = TAU / self.n as f64;
        let mut accepted = 0usize;
        let mut rejected = 0usize;
        let mut min_used = f64::INFINITY;
        let mut max_used: f64 = 0.0;
        let mut max_cfl: f64 = 0.0;
        let mut proposed = max_dt;
        let mut start_speed = self.max_speed()?;
        while self.time < target {
            if accepted + rejected >= max_substeps {
                return Err(format!(
                    "bounded advance exceeded max_substeps={max_substeps}"
                ));
            }
            let remaining = target - self.time;
            let start_bound = if start_speed == 0.0 {
                f64::INFINITY
            } else {
                cfl * dx / start_speed
            };
            let dt = proposed.min(max_dt).min(start_bound).min(remaining);
            if dt <= 0.0 || self.time + dt == self.time {
                return Err("bounded timestep underflow".into());
            }
            let snapshot = (
                self.state.clone(),
                self.time,
                self.steps,
                self.max_tail_energy_fraction,
                self.underresolved,
            );
            self.step(dt)?;
            let end_speed = self.max_speed()?;
            let trial_cfl = start_speed.max(end_speed) * dt / dx;
            if trial_cfl > cfl * (1.0 + 32.0 * f64::EPSILON) {
                self.state = snapshot.0;
                self.time = snapshot.1;
                self.steps = snapshot.2;
                self.max_tail_energy_fraction = snapshot.3;
                self.underresolved = snapshot.4;
                proposed = 0.9 * cfl * dx / start_speed.max(end_speed);
                rejected += 1;
                continue;
            }
            accepted += 1;
            min_used = min_used.min(dt);
            max_used = max_used.max(dt);
            max_cfl = max_cfl.max(trial_cfl);
            proposed = max_dt;
            start_speed = end_speed;
        }
        Ok(AdvanceReport {
            elapsed: self.time - start_time,
            substeps: accepted,
            rejected_steps: rejected,
            min_dt: min_used,
            max_dt: max_used,
            max_cfl,
            max_tail_energy_fraction: self.max_tail_energy_fraction,
            underresolved: self.underresolved,
        })
    }

    pub fn velocity_f64(&self) -> Vec<f64> {
        let mut physical = self.state.clone();
        self.transform_components(&mut physical, true);
        physical.into_iter().map(|z| z.re).collect()
    }

    /// Peak physical-space velocity magnitude. This is the narrow reduction
    /// needed by the CFL guard and avoids computing vorticity, divergence, and
    /// spectral-tail diagnostics at every trial substep.
    pub fn max_speed(&self) -> Result<f64, String> {
        let mut velocity = self.state.clone();
        self.transform_components(&mut velocity, true);
        let mut maximum_squared: f64 = 0.0;
        let mut speed_squared_sum: f64 = 0.0;
        for q in 0..self.len {
            let speed_squared = velocity[q].re.powi(2)
                + velocity[self.len + q].re.powi(2)
                + velocity[2 * self.len + q].re.powi(2);
            if !speed_squared.is_finite() {
                return Err("cannot compute a stable timestep from non-finite velocity".into());
            }
            speed_squared_sum += speed_squared;
            if !speed_squared_sum.is_finite() {
                return Err("cannot compute a stable timestep from non-finite velocity".into());
            }
            maximum_squared = maximum_squared.max(speed_squared);
        }
        Ok(maximum_squared.sqrt())
    }

    /// Interleaved xyz values for rendering, one triplet per grid point.
    pub fn velocity_f32_interleaved(&self) -> Vec<f32> {
        let components = self.velocity_f64();
        let mut result = Vec::with_capacity(COMPONENTS * self.len);
        for q in 0..self.len {
            result.extend_from_slice(&[
                components[q] as f32,
                components[self.len + q] as f32,
                components[2 * self.len + q] as f32,
            ]);
        }
        result
    }

    pub fn diagnostics(&self) -> Diagnostics {
        let velocity = self.velocity_f64();
        let mut vorticity_hat = vec![Complex64::default(); COMPONENTS * self.len];
        self.curl_into(&self.state, &mut vorticity_hat);
        self.transform_components(&mut vorticity_hat, true);
        let mut energy_sum = 0.0;
        let mut enstrophy_sum = 0.0;
        let mut max_speed2: f64 = 0.0;
        let mut max_vorticity2: f64 = 0.0;
        let mut finite = true;
        for q in 0..self.len {
            let speed2 = (0..COMPONENTS)
                .map(|c| velocity[c * self.len + q].powi(2))
                .sum::<f64>();
            let vorticity2 = (0..COMPONENTS)
                .map(|c| vorticity_hat[c * self.len + q].re.powi(2))
                .sum::<f64>();
            energy_sum += 0.5 * speed2;
            enstrophy_sum += 0.5 * vorticity2;
            max_speed2 = max_speed2.max(speed2);
            max_vorticity2 = max_vorticity2.max(vorticity2);
            finite &= speed2.is_finite() && vorticity2.is_finite();
        }
        let mut div_hat = vec![Complex64::default(); self.len];
        for (q, out) in div_hat.iter_mut().enumerate() {
            let dot = self.wave[q][0] * self.state[q]
                + self.wave[q][1] * self.state[self.len + q]
                + self.wave[q][2] * self.state[2 * self.len + q];
            *out = Complex64::new(-dot.im, dot.re);
        }
        self.transform_scalar(&mut div_hat, true);
        let divergence_rms =
            (div_hat.iter().map(|z| z.re * z.re).sum::<f64>() / self.len as f64).sqrt();
        let energy = energy_sum / self.len as f64;
        let enstrophy = enstrophy_sum / self.len as f64;
        let velocity_rms = (2.0 * energy).max(0.0).sqrt();
        let vorticity_rms = (2.0 * enstrophy).max(0.0).sqrt();
        let max_speed = max_speed2.sqrt();
        let max_vorticity = max_vorticity2.sqrt();
        let energy_dissipation_rate = 2.0 * self.viscosity * enstrophy;
        let energy_budget = self
            .energy_budget
            .observe(self.time, energy, energy_dissipation_rate);
        let high_frequency_energy_fraction = self.high_frequency_energy_fraction(0.75);
        finite &= [
            self.time,
            energy,
            enstrophy,
            velocity_rms,
            vorticity_rms,
            divergence_rms,
            max_speed,
            max_vorticity,
            energy_dissipation_rate,
            energy_budget.initial_energy,
            energy_budget.cumulative_energy_dissipation,
            energy_budget.energy_balance_defect,
            energy_budget.energy_balance_relative_error,
            energy_budget.mean_energy_dissipation_rate,
            energy_budget.minimum_sampled_energy_dissipation_rate,
            energy_budget.minimum_sampled_dissipation_time,
            energy_budget.start_time,
            energy_budget.end_time,
            energy_budget.max_interval,
            high_frequency_energy_fraction,
        ]
        .into_iter()
        .all(f64::is_finite);
        Diagnostics {
            time: self.time,
            energy,
            enstrophy,
            velocity_rms,
            vorticity_rms,
            divergence_rms,
            max_speed,
            max_vorticity,
            energy_dissipation_rate,
            initial_energy: energy_budget.initial_energy,
            cumulative_energy_dissipation: energy_budget.cumulative_energy_dissipation,
            energy_balance_defect: energy_budget.energy_balance_defect,
            energy_balance_relative_error: energy_budget.energy_balance_relative_error,
            mean_energy_dissipation_rate: energy_budget.mean_energy_dissipation_rate,
            minimum_sampled_energy_dissipation_rate: energy_budget
                .minimum_sampled_energy_dissipation_rate,
            minimum_sampled_dissipation_time: energy_budget.minimum_sampled_dissipation_time,
            energy_budget_start_time: energy_budget.start_time,
            energy_budget_end_time: energy_budget.end_time,
            energy_budget_max_interval: energy_budget.max_interval,
            energy_budget_samples: energy_budget.samples,
            energy_budget_quadrature: ENERGY_BUDGET_QUADRATURE,
            energy_balance_applicable: energy_budget.applicable,
            high_frequency_energy_fraction,
            tail_start_fraction_of_dealias_cutoff: 0.75,
            tail_tolerance: 1.0e-8,
            underresolved: self.underresolved,
            finite: finite && energy_budget.finite(),
        }
    }

    /// Compute DeWitt traceless-strain vortex-stretching efficiency (`<= sqrt(2/3)`)
    /// and Betchov cubic invariant (`<= 1/sqrt(6)`) plus the periodic Betchov
    /// integral identity residual `<tr(D^3)> + (3/4) <omega^T D omega>`.
    pub fn dewitt_betchov_diagnostics(&self) -> DeWittBetchovDiagnostics {
        let len = self.len;
        let mut omega = vec![Complex64::default(); COMPONENTS * len];
        let mut s11 = vec![Complex64::default(); len];
        let mut s22 = vec![Complex64::default(); len];
        let mut s33 = vec![Complex64::default(); len];
        let mut s12 = vec![Complex64::default(); len];
        let mut s13 = vec![Complex64::default(); len];
        let mut s23 = vec![Complex64::default(); len];

        let u0 = &self.state[..len];
        let u1 = &self.state[len..2 * len];
        let u2 = &self.state[2 * len..3 * len];
        let (wx_hat, w_rest) = omega.split_at_mut(len);
        let (wy_hat, wz_hat) = w_rest.split_at_mut(len);

        for q in 0..len {
            let [kx, ky, kz] = self.wave[q];
            let a = u0[q];
            let b = u1[q];
            let c = u2[q];

            // omega_hat = i * (k x u_hat)
            let t0 = ky * c - kz * b;
            let t1 = kz * a - kx * c;
            let t2 = kx * b - ky * a;
            wx_hat[q] = Complex64::new(-t0.im, t0.re);
            wy_hat[q] = Complex64::new(-t1.im, t1.re);
            wz_hat[q] = Complex64::new(-t2.im, t2.re);

            // S_ab = (i/2) (k_a u_b + k_b u_a)
            s11[q] = Complex64::new(-kx * a.im, kx * a.re);
            s22[q] = Complex64::new(-ky * b.im, ky * b.re);
            s33[q] = Complex64::new(-kz * c.im, kz * c.re);

            let g12 = ky * a + kx * b;
            let g13 = kz * a + kx * c;
            let g23 = kz * b + ky * c;
            s12[q] = Complex64::new(-0.5 * g12.im, 0.5 * g12.re);
            s13[q] = Complex64::new(-0.5 * g13.im, 0.5 * g13.re);
            s23[q] = Complex64::new(-0.5 * g23.im, 0.5 * g23.re);
        }

        self.transform_components(&mut omega, true);
        self.transform_scalar(&mut s11, true);
        self.transform_scalar(&mut s22, true);
        self.transform_scalar(&mut s33, true);
        self.transform_scalar(&mut s12, true);
        self.transform_scalar(&mut s13, true);
        self.transform_scalar(&mut s23, true);

        let inv3 = 1.0 / 3.0;
        let mut max_eff: f64 = 0.0;
        let mut max_betchov: f64 = 0.0;
        let mut max_sf: f64 = 0.0;
        let mut max_w2: f64 = 0.0;
        let mut sum_stretch = 0.0;
        let mut sum_tr_s3 = 0.0;
        let mut sum_w2 = 0.0;
        let mut sum_sf2 = 0.0;
        let mut finite = true;

        for q in 0..len {
            let ox = omega[q].re;
            let oy = omega[len + q].re;
            let oz = omega[2 * len + q].re;

            let a11 = s11[q].re;
            let a22 = s22[q].re;
            let a33 = s33[q].re;
            let tr3 = (a11 + a22 + a33) * inv3;
            let d11 = a11 - tr3;
            let d22 = a22 - tr3;
            let d33 = a33 - tr3;
            let d12 = s12[q].re;
            let d13 = s13[q].re;
            let d23 = s23[q].re;

            let omega2 = ox * ox + oy * oy + oz * oz;
            let sf2 = d11 * d11 + d22 * d22 + d33 * d33 + 2.0 * (d12 * d12 + d13 * d13 + d23 * d23);
            let sf = sf2.max(0.0).sqrt();

            let stretch = d11 * ox * ox
                + d22 * oy * oy
                + d33 * oz * oz
                + 2.0 * (d12 * ox * oy + d13 * ox * oz + d23 * oy * oz);
            let eff = if sf > DEFAULT_EPS_STRAIN && omega2 > DEFAULT_EPS_OMEGA2 {
                stretch.abs() / (omega2 * sf)
            } else {
                0.0
            };

            let det_d = d11 * d22 * d33 + 2.0 * d12 * d13 * d23
                - d11 * d23 * d23
                - d22 * d13 * d13
                - d33 * d12 * d12;
            let tr_s3 = 3.0 * det_d;
            let betchov = if sf > DEFAULT_EPS_STRAIN {
                tr_s3.abs() / (sf2 * sf)
            } else {
                0.0
            };

            finite &= stretch.is_finite()
                && eff.is_finite()
                && betchov.is_finite()
                && sf.is_finite()
                && omega2.is_finite();
            max_eff = max_eff.max(eff);
            max_betchov = max_betchov.max(betchov);
            max_sf = max_sf.max(sf);
            max_w2 = max_w2.max(omega2);
            sum_stretch += stretch;
            sum_tr_s3 += tr_s3;
            sum_w2 += omega2;
            sum_sf2 += sf2;
        }

        let inv_n = 1.0 / len as f64;
        let mean_stretch = sum_stretch * inv_n;
        let mean_tr_s3 = sum_tr_s3 * inv_n;
        let betchov_integral_residual = mean_tr_s3 + 0.75 * mean_stretch;
        let enstrophy = 0.5 * sum_w2 * inv_n;
        let mean_strain_sq = sum_sf2 * inv_n;
        let max_vorticity = max_w2.sqrt();
        let tol = 1.0e-11;
        finite &= [
            max_eff,
            max_betchov,
            max_sf,
            max_vorticity,
            mean_stretch,
            mean_tr_s3,
            betchov_integral_residual,
            enstrophy,
            mean_strain_sq,
        ]
        .into_iter()
        .all(f64::is_finite);

        DeWittBetchovDiagnostics {
            time: self.time,
            max_stretching_efficiency: max_eff,
            max_betchov_ratio: max_betchov,
            max_strain_frob: max_sf,
            max_vorticity,
            mean_stretch,
            mean_tr_s3,
            betchov_integral_residual,
            enstrophy,
            mean_strain_sq,
            dewitt_ceiling: DEWITT_CEILING,
            betchov_ceiling: BETCHOV_CEILING,
            dewitt_bound_satisfied: finite && max_eff <= DEWITT_CEILING + tol,
            betchov_bound_satisfied: finite && max_betchov <= BETCHOV_CEILING + tol,
            finite,
        }
    }

    /// DeWitt-sharpened Osgood stretching timestep bound for the current state.
    pub fn osgood_dt(
        &self,
        safety: f64,
        dt_max: f64,
    ) -> Result<(f64, DeWittBetchovDiagnostics), String> {
        if !safety.is_finite() || safety <= 0.0 {
            return Err("safety must be finite and positive".into());
        }
        if !dt_max.is_finite() || dt_max <= 0.0 {
            return Err("dt_max must be finite and positive".into());
        }
        let diag = self.dewitt_betchov_diagnostics();
        if !diag.finite {
            return Err("cannot compute osgood_dt from non-finite diagnostics".into());
        }
        let eff_capped = diag.max_stretching_efficiency.clamp(0.0, DEWITT_CEILING);
        let rate = (eff_capped * diag.max_strain_frob)
            .max(diag.max_vorticity)
            .max(1.0e-12);
        Ok((dt_max.min(safety / rate), diag))
    }

    fn spectral_energy_enstrophy(&self) -> (f64, f64) {
        let mut energy_sum = 0.0;
        let mut enstrophy_sum = 0.0;
        for q in 0..self.len {
            let density = (0..COMPONENTS)
                .map(|component| self.state[component * self.len + q].norm_sqr())
                .sum::<f64>();
            energy_sum += density;
            enstrophy_sum += self.k2[q] * density;
        }
        let normalization = (self.len as f64).powi(2);
        (
            0.5 * energy_sum / normalization,
            0.5 * enstrophy_sum / normalization,
        )
    }

    pub fn high_frequency_energy_fraction(&self, tail_start: f64) -> f64 {
        if !(tail_start.is_finite() && 0.0 < tail_start && tail_start <= 1.0) {
            return f64::NAN;
        }
        let edge = tail_start * self.n as f64 / 3.0;
        let mut total = 0.0;
        let mut tail = 0.0;
        for q in 0..self.len {
            let density = (0..COMPONENTS)
                .map(|component| self.state[component * self.len + q].norm_sqr())
                .sum::<f64>();
            total += density;
            if self.wave[q].into_iter().any(|value| value.abs() >= edge) {
                tail += density;
            }
        }
        if total == 0.0 { 0.0 } else { tail / total }
    }

    fn reset_resolution_warning(&mut self) {
        let tail = self.high_frequency_energy_fraction(0.75);
        self.max_tail_energy_fraction = tail;
        self.underresolved = tail > 1.0e-8;
    }

    fn update_resolution_warning(&mut self) {
        let tail = self.high_frequency_energy_fraction(0.75);
        self.max_tail_energy_fraction = self.max_tail_energy_fraction.max(tail);
        self.underresolved |= tail > 1.0e-8;
    }

    pub fn project_state(&mut self) {
        let mut state = std::mem::take(&mut self.state);
        self.project(&mut state);
        self.state = state;
        let (energy, enstrophy) = self.spectral_energy_enstrophy();
        self.energy_budget
            .reset(self.time, energy, 2.0 * self.viscosity * enstrophy);
    }

    #[cfg(test)]
    fn nonlinear_hat(&self, state: &[Complex64]) -> Vec<Complex64> {
        let total = COMPONENTS * self.len;
        let mut vel = vec![Complex64::default(); total];
        let mut curl = vec![Complex64::default(); total];
        let mut out = vec![Complex64::default(); total];
        self.nonlinear_hat_scaled_into(state, 1.0, &mut vel, &mut curl, &mut out);
        out
    }

    fn dealias_project_scale_in_place(&self, out: &mut [Complex64], scale_factor: f64) {
        let len = self.len;
        let zero = Complex64::default();
        let (ox, o_rest) = out.split_at_mut(len);
        let (oy, oz) = o_rest.split_at_mut(len);
        for q in 0..len {
            if !self.dealias[q] {
                ox[q] = zero;
                oy[q] = zero;
                oz[q] = zero;
                continue;
            }
            let inv = self.inv_k2[q];
            if inv == 0.0 {
                ox[q] *= scale_factor;
                oy[q] *= scale_factor;
                oz[q] *= scale_factor;
                continue;
            }
            let [kx, ky, kz] = self.wave[q];
            let dot = kx * ox[q] + ky * oy[q] + kz * oz[q];
            let proj = dot * inv;
            ox[q] = (ox[q] - kx * proj) * scale_factor;
            oy[q] = (oy[q] - ky * proj) * scale_factor;
            oz[q] = (oz[q] - kz * proj) * scale_factor;
        }
    }

    fn nonlinear_hat_scaled_into(
        &self,
        state: &[Complex64],
        scale_factor: f64,
        vel: &mut [Complex64],
        curl: &mut [Complex64],
        out: &mut [Complex64],
    ) {
        let len = self.len;
        let zero = Complex64::default();
        // Fused dealias copy + curl computation in a single pass over `state`.
        {
            let (vx, v_rest) = vel.split_at_mut(len);
            let (vy, vz) = v_rest.split_at_mut(len);
            let (cx, c_rest) = curl.split_at_mut(len);
            let (cy, cz) = c_rest.split_at_mut(len);
            let s0 = &state[..len];
            let s1 = &state[len..2 * len];
            let s2 = &state[2 * len..3 * len];
            for q in 0..len {
                if self.dealias[q] {
                    let ux = s0[q];
                    let uy = s1[q];
                    let uz = s2[q];
                    vx[q] = ux;
                    vy[q] = uy;
                    vz[q] = uz;
                    let [kx, ky, kz] = self.wave[q];
                    let t0 = ky * uz - kz * uy;
                    let t1 = kz * ux - kx * uz;
                    let t2 = kx * uy - ky * ux;
                    cx[q] = Complex64::new(-t0.im, t0.re);
                    cy[q] = Complex64::new(-t1.im, t1.re);
                    cz[q] = Complex64::new(-t2.im, t2.re);
                } else {
                    vx[q] = zero;
                    vy[q] = zero;
                    vz[q] = zero;
                    cx[q] = zero;
                    cy[q] = zero;
                    cz[q] = zero;
                }
            }
        }
        self.transform_components(vel, true);
        self.transform_components(curl, true);
        {
            let (ox, o_rest) = out.split_at_mut(len);
            let (oy, oz) = o_rest.split_at_mut(len);
            let v0 = &vel[..len];
            let v1 = &vel[len..2 * len];
            let v2 = &vel[2 * len..3 * len];
            let c0 = &curl[..len];
            let c1 = &curl[len..2 * len];
            let c2 = &curl[2 * len..3 * len];
            for q in 0..len {
                let ux = v0[q].re;
                let uy = v1[q].re;
                let uz = v2[q].re;
                let wx = c0[q].re;
                let wy = c1[q].re;
                let wz = c2[q].re;
                ox[q] = Complex64::new(wy * uz - wz * uy, 0.0);
                oy[q] = Complex64::new(wz * ux - wx * uz, 0.0);
                oz[q] = Complex64::new(wx * uy - wy * ux, 0.0);
            }
        }
        self.transform_components(out, false);
        self.dealias_project_scale_in_place(out, scale_factor);
    }

    fn curl_into(&self, state: &[Complex64], out: &mut [Complex64]) {
        let len = self.len;
        let (ox, o_rest) = out.split_at_mut(len);
        let (oy, oz) = o_rest.split_at_mut(len);
        let s0 = &state[..len];
        let s1 = &state[len..2 * len];
        let s2 = &state[2 * len..3 * len];
        for q in 0..len {
            let [kx, ky, kz] = self.wave[q];
            let ux = s0[q];
            let uy = s1[q];
            let uz = s2[q];
            let t0 = ky * uz - kz * uy;
            let t1 = kz * ux - kx * uz;
            let t2 = kx * uy - ky * ux;
            ox[q] = Complex64::new(-t0.im, t0.re);
            oy[q] = Complex64::new(-t1.im, t1.re);
            oz[q] = Complex64::new(-t2.im, t2.re);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn scaled_rhs_into(
        &self,
        state: &[Complex64],
        dt: f64,
        forcing: Option<&dyn Fn(f64) -> Vec<Complex64>>,
        time: f64,
        vel: &mut [Complex64],
        curl: &mut [Complex64],
        out: &mut [Complex64],
    ) -> Result<(), String> {
        self.nonlinear_hat_scaled_into(state, -dt, vel, curl, out);
        if let Some(sample) = forcing {
            let mut force = sample(time);
            if force.len() != out.len() {
                return Err(format!("forcing must have {} complex values", out.len()));
            }
            if force.iter().any(|z| !z.re.is_finite() || !z.im.is_finite()) {
                return Err("forcing must be finite".into());
            }
            self.project(&mut force);
            for (value, force_value) in out.iter_mut().zip(force) {
                *value += dt * force_value;
            }
        }
        Ok(())
    }

    fn project(&self, vector: &mut [Complex64]) {
        let len = self.len;
        let (vx, rest) = vector.split_at_mut(len);
        let (vy, vz) = rest.split_at_mut(len);
        for q in 0..len {
            let inv = self.inv_k2[q];
            if inv == 0.0 {
                continue;
            }
            let [kx, ky, kz] = self.wave[q];
            let dot = kx * vx[q] + ky * vy[q] + kz * vz[q];
            let scale = dot * inv;
            vx[q] -= kx * scale;
            vy[q] -= ky * scale;
            vz[q] -= kz * scale;
        }
    }

    fn transform_components(&self, data: &mut [Complex64], inverse: bool) {
        for component in 0..COMPONENTS {
            self.transform_scalar(
                &mut data[component * self.len..(component + 1) * self.len],
                inverse,
            );
        }
    }

    fn transform_scalar(&self, data: &mut [Complex64], inverse: bool) {
        let fft = if inverse {
            &self.fft_inverse
        } else {
            &self.fft_forward
        };
        let n = self.n;
        let n2 = n * n;
        let scratch_len = fft.get_inplace_scratch_len();
        let mut guard = self.fft_scratch.borrow_mut();
        if guard.scratch.len() < scratch_len {
            guard.scratch.resize(scratch_len, Complex64::default());
        }
        if guard.plane.len() < n2 {
            guard.plane.resize(n2, Complex64::default());
        }
        if guard.slab.len() < FFT_TILE * n {
            guard.slab.resize(FFT_TILE * n, Complex64::default());
        }
        let FftScratch {
            scratch,
            plane,
            slab,
        } = &mut *guard;
        let scratch = &mut scratch[..scratch_len];
        let plane = &mut plane[..n2];

        // 1. k-axis: already stride-1 contiguous — zero-copy in-place FFT.
        for row in data.chunks_exact_mut(n) {
            fft.process_with_scratch(row, scratch);
        }

        // 2. j-axis: per i-plane, 8x8 cache-blocked transpose -> contiguous FFT -> transpose back.
        for i in 0..n {
            let slice = &mut data[i * n2..(i + 1) * n2];
            for j0 in (0..n).step_by(FFT_TILE) {
                let j_end = (j0 + FFT_TILE).min(n);
                for k0 in (0..n).step_by(FFT_TILE) {
                    let k_end = (k0 + FFT_TILE).min(n);
                    for j in j0..j_end {
                        let row_off = j * n;
                        for k in k0..k_end {
                            plane[k * n + j] = slice[row_off + k];
                        }
                    }
                }
            }
            for row in plane.chunks_exact_mut(n) {
                fft.process_with_scratch(row, scratch);
            }
            for k0 in (0..n).step_by(FFT_TILE) {
                let k_end = (k0 + FFT_TILE).min(n);
                for j0 in (0..n).step_by(FFT_TILE) {
                    let j_end = (j0 + FFT_TILE).min(n);
                    for k in k0..k_end {
                        let col_off = k * n;
                        for j in j0..j_end {
                            slice[j * n + k] = plane[col_off + j];
                        }
                    }
                }
            }
        }

        // 3. i-axis: tile FFT_TILE contiguous k-columns per gather/scatter to eliminate
        //    power-of-2 cache-set aliasing across stride-n^2 accesses.
        for j in 0..n {
            let j_off = j * n;
            for k0 in (0..n).step_by(FFT_TILE) {
                let k_end = (k0 + FFT_TILE).min(n);
                let width = k_end - k0;
                for i in 0..n {
                    let base = i * n2 + j_off + k0;
                    let src = &data[base..base + width];
                    for t in 0..width {
                        slab[t * n + i] = src[t];
                    }
                }
                for t in 0..width {
                    fft.process_with_scratch(&mut slab[t * n..(t + 1) * n], scratch);
                }
                for i in 0..n {
                    let base = i * n2 + j_off + k0;
                    let dst = &mut data[base..base + width];
                    for t in 0..width {
                        dst[t] = slab[t * n + i];
                    }
                }
            }
        }

        if inverse {
            let scale = 1.0 / self.len as f64;
            for value in data {
                *value *= scale;
            }
        }
    }

    #[inline]
    fn index(&self, i: usize, j: usize, k: usize) -> usize {
        (i * self.n + j) * self.n + k
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn amplitude(t: f64) -> f64 {
        (-0.3 * t).exp() * (1.7 * t).cos()
    }

    fn amplitude_dot(t: f64) -> f64 {
        (-0.3 * t).exp() * (-0.3 * (1.7 * t).cos() - 1.7 * (1.7 * t).sin())
    }

    #[test]
    fn grid_validator_is_uncapped_for_even_grids_and_rejects_odd_or_tiny_grids() {
        assert!(validate_grid(4).is_ok());
        assert!(validate_grid(64).is_ok());
        assert!(validate_grid(66).is_ok());
        assert!(validate_grid(256).is_ok());
        assert!(validate_grid(512).is_ok());
        assert!(validate_grid(2).is_err());
        assert!(validate_grid(63).is_err());
        assert!(validate_grid(usize::MAX - 1).is_err());
    }

    #[test]
    fn narrow_max_speed_matches_full_diagnostics() {
        let solver = SpectralSolver::new(12, 0.05).unwrap();
        let narrow = solver.max_speed().unwrap();
        let full = solver.diagnostics().max_speed;
        assert!((narrow - full).abs() <= 8.0 * f64::EPSILON);
    }

    /// Manual timing probe for the reduction used by every bounded CFL step.
    /// Kept ignored so ordinary correctness tests remain timing-independent.
    #[test]
    #[ignore]
    fn cpu_cfl_reduction_benchmark() {
        use std::time::Instant;

        let solver = SpectralSolver::new(24, 0.05).unwrap();
        solver.max_speed().unwrap();
        solver.diagnostics();

        let narrow_start = Instant::now();
        for _ in 0..8 {
            solver.max_speed().unwrap();
        }
        let narrow = narrow_start.elapsed() / 8;

        let full_start = Instant::now();
        for _ in 0..8 {
            solver.diagnostics();
        }
        let full = full_start.elapsed() / 8;

        eprintln!("N=24 CFL max_speed={narrow:?} full diagnostics={full:?}");
        assert!(
            narrow < full,
            "narrow CFL reduction did not beat diagnostics"
        );
    }

    #[test]
    fn manufactured_solution_with_live_nonlinearity_matches_python() {
        let mut solver = SpectralSolver::new(8, 0.05).unwrap();
        let base = solver.state.clone();
        let nonlinear = solver.nonlinear_hat(&base);
        let viscosity = solver.viscosity;
        let k2 = solver.k2.clone();
        let len = solver.len;
        for _ in 0..4 {
            solver
                .step_with_forcing(0.05, |time| {
                    let s = amplitude(time);
                    let sd = amplitude_dot(time);
                    let mut force = vec![Complex64::default(); base.len()];
                    for component in 0..COMPONENTS {
                        for (q, wave_number2) in k2.iter().enumerate() {
                            let idx = component * len + q;
                            force[idx] = sd * base[idx]
                                + s * s * nonlinear[idx]
                                + viscosity * *wave_number2 * s * base[idx];
                        }
                    }
                    force
                })
                .unwrap();
        }
        let exact: Vec<_> = base.iter().map(|z| amplitude(0.2) * z).collect();
        let numerator = solver
            .state
            .iter()
            .zip(&exact)
            .map(|(a, b)| (*a - *b).norm_sqr())
            .sum::<f64>()
            .sqrt();
        let denominator = exact.iter().map(|z| z.norm_sqr()).sum::<f64>().sqrt();
        let relative_l2 = numerator / denominator;
        assert!((relative_l2 - 1.8953385027576588e-8).abs() < 2e-12);
        assert!((solver.diagnostics().energy - 0.09853534649002092).abs() < 3e-12);
    }

    #[test]
    fn imported_state_rejects_projection_overflow_without_mutating_solver() {
        let mut solver = SpectralSolver::new(4, 0.05).unwrap();
        let original = solver.state.clone();
        let mut state = vec![Complex64::default(); COMPONENTS * solver.len];
        let q = solver.index(1, 1, 0);
        state[q] = Complex64::new(f64::MAX, 0.0);
        state[solver.len + q] = Complex64::new(f64::MAX, 0.0);

        assert!(solver.set_state_hat(state).is_err());
        assert_eq!(solver.state, original);
    }

    #[test]
    fn overflowing_diagnostics_are_unhealthy_and_cannot_drive_cfl() {
        let mut solver = SpectralSolver::new(4, 0.05).unwrap();
        let mut state = vec![Complex64::default(); COMPONENTS * solver.len];
        state[0] = Complex64::new(5.0e155, 0.0);
        solver.set_state_hat(state).unwrap();

        let diagnostics = solver.diagnostics();
        assert!(diagnostics.energy.is_infinite());
        assert!(!diagnostics.finite);
        assert!(solver.stable_dt(0.4).is_err());
    }

    #[test]
    fn step_rejects_an_unrepresentable_time_increment_before_mutation() {
        let mut solver = SpectralSolver::new(4, 0.05).unwrap();
        solver.time = f64::MAX;
        let original = solver.state.clone();

        assert!(solver.step(1.0).is_err());
        assert_eq!(solver.time, f64::MAX);
        assert_eq!(solver.state, original);
        assert_eq!(solver.steps, 0);
    }

    #[test]
    fn forced_evolution_invalidates_unforced_budget_until_reset() {
        let mut solver = SpectralSolver::new(8, 0.05).unwrap();
        let state_len = solver.state.len();
        solver
            .step_with_forcing(0.01, |_| vec![Complex64::default(); state_len])
            .unwrap();
        let forced = solver.diagnostics();
        assert!(!forced.energy_balance_applicable);
        assert!(forced.energy_balance_relative_error.is_nan());
        assert!(!forced.finite);

        solver.step(0.01).unwrap();
        assert!(!solver.diagnostics().energy_balance_applicable);

        solver.reset_taylor_green();
        let reset = solver.diagnostics();
        assert!(reset.energy_balance_applicable);
        assert_eq!(reset.energy_budget_samples, 1);
        assert!(reset.energy_balance_relative_error.abs() <= f64::EPSILON);
        assert!(reset.finite);
    }

    #[test]
    fn dewitt_betchov_bounds_and_periodic_identity_hold_on_taylor_green() {
        let mut solver = SpectralSolver::new(16, 0.05).unwrap();
        solver.step_many(0.01, 4).unwrap();
        let diag = solver.diagnostics();
        let db = solver.dewitt_betchov_diagnostics();

        assert!(db.finite);
        assert!(db.dewitt_bound_satisfied);
        assert!(db.betchov_bound_satisfied);
        assert!(db.max_stretching_efficiency <= DEWITT_CEILING + 1.0e-11);
        assert!(db.max_betchov_ratio <= BETCHOV_CEILING + 1.0e-11);
        assert!(
            db.betchov_integral_residual.abs() < 1.0e-12,
            "periodic Betchov identity residual={}",
            db.betchov_integral_residual
        );
        assert!((db.enstrophy - diag.enstrophy).abs() < 1.0e-12);
        assert!((db.max_vorticity - diag.max_vorticity).abs() < 1.0e-12);

        let (dt_osgood, _) = solver.osgood_dt(0.25, 0.05).unwrap();
        assert!(dt_osgood > 0.0 && dt_osgood <= 0.05);
    }

    #[test]
    fn osgood_monitor_recovers_bkm_and_critical_mild_blowup_times() {
        let t_star = 2.0_f64;

        // Exact BKM scaling ||omega||_inf = 1 / (T* - t)
        let mut bkm = OsgoodBlowupMonitor::new(0.25, 0.05).unwrap();
        let o1 = bkm
            .observe(0.5, 1.0 / (t_star - 0.5), 1.0, DEWITT_CEILING, 0.2)
            .unwrap();
        assert!(o1.bkm_t_star_estimate.is_none());
        let o2 = bkm
            .observe(1.0, 1.0 / (t_star - 1.0), 2.0, DEWITT_CEILING, 0.2)
            .unwrap();
        assert!((o2.bkm_t_star_estimate.unwrap() - t_star).abs() < 1.0e-12);
        assert!(o2.vorticity_growth_rate > 0.0);
        assert!(o2.bkm_integral > 0.0);

        // Exact CriticalMild scaling ||omega||_inf = (T* - t)^(-1/4)
        let mut cm = OsgoodBlowupMonitor::new(0.25, 0.05).unwrap();
        cm.observe(0.5, (t_star - 0.5).powf(-0.25), 1.0, DEWITT_CEILING, 0.2)
            .unwrap();
        let c2 = cm
            .observe(1.0, (t_star - 1.0).powf(-0.25), 2.0, DEWITT_CEILING, 0.2)
            .unwrap();
        assert!((c2.critical_mild_t_star_estimate.unwrap() - t_star).abs() < 1.0e-12);

        // Rejects non-monotone time
        assert!(cm.observe(0.9, 1.0, 1.0, 0.5, 0.1).is_err());
    }
}
