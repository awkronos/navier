import Navier.Analysis.VorticityStretchingDeWitt
import Navier.Analysis.EnergyViscousDissipation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unified Gravitational Compaction Pin: Continuity, Stress-Energy, Jeans Stability, Buchdahl & Raychaudhuri

This module formalizes the unified fluid-to-gravity compaction chain in `Navier`:

1. **Fluid Mass-Flow Continuity & Two-Sided Exponential Density Envelope**:
   - Compressible continuity `rhoDot + rho * theta = 0` (`theta = div u`), sign
     trichotomy for `rho > 0`, and exact Eulerian-to-Lagrangian mass-flux
     bridge `∂_t ρ + div(ρ u) = 0 ↔ D_t ρ + ρ div u = 0` via
     `Navier.staticDivergence_smul`.
   - Sharp two-sided exponential Lagrangian compaction envelope
     `ρ(0) exp(-θ_max T) ≤ ρ(T) ≤ ρ(0) exp(-θ_min T)` along any differentiable
     trajectory with `θ_min ≤ θ(t) ≤ θ_max`, with exact constant-expansion
     attainment witnesses on both sides.

2. **Navier–Stokes Momentum-Flux Stress-Energy Tensor & Viscous–Raychaudhuri Shear Identity**:
   - Full 3×3 momentum-flux stress-energy tensor
     `T_{ij} = p δ_{ij} - 2 ν S_{ij} + ρ u_i u_j`, symmetry, trace identity
     `tr T = 3 p - 2 ν θ + ρ ‖u‖₂²`, and mechanical work / dissipation
     contractions `⟨τ_visc, S⟩_F = 2 ν ‖S‖_F² ≥ 0` and
     `⟨σ_Cauchy, ∇u⟩_F = -p θ + 2 ν ‖S‖_F²`.
   - Exact orthogonal decomposition of symmetric strain into traceless shear
     `σ = S - (θ / 3) I₃` and isotropic expansion `(θ / 3) I₃`:
     `‖S‖_F² = 2 σ² + θ² / 3` where `2 σ² = ‖σ‖_F² ≥ 0` is the Hawking–Ellis
     Raychaudhuri shear scalar, yielding the exact viscous-to-Raychaudhuri
     energy-dissipation identity
     `2 ν ‖S‖_F² = 2 ν (2 σ²) + (2 / 3) ν θ²`,
     the Raychaudhuri kinematic trace identity
     `-tr((∇u)²) = -θ² / 3 - 2 σ² + 2 ω² = -(2 ν ‖S‖_F²) / (2 ν) + 2 ω²`,
     sharp two-sided dissipation pins, bridge to
     `Navier.Analysis.EnergyViscousDissipation.derivativeEnergyDensity`, and
     extremal isotropic-compaction, pure-shear, and rigid-rotation witnesses.

3. **Jeans Gravitational Compaction Threshold & Sharp Two-Sided Stability Pin**:
   - Jeans dispersion relation `ω² = c_s² k² - 4 π G ρ` with critical
     wavenumber `k_J² = 4 π G ρ / c_s²` and instability growth rate
     `γ² = 4 π G ρ - c_s² k² = -ω²`.
   - Sharp trichotomy (`c_s ≠ 0`): acoustic stabilization `ω² > 0 ↔ k² > k_J²`,
     exact neutral marginal stability `ω² = 0 ↔ k² = k_J²`, and gravitational
     compaction instability `ω² < 0 ↔ γ² > 0 ↔ k² < k_J²`, plus dual critical
     density characterization.
   - Sharp two-sided bounds `-4 π G ρ ≤ ω² ≤ c_s² k²` and
     `0 ≤ γ² ≤ 4 π G ρ` on the unstable band, linearized ODE mode realizations
     (`δ'' + ω² δ = 0`: growing exponential, neutral linear, and bounded
     energy-conserving acoustic oscillation), and explicit extremal witnesses.

4. **Fluid-to-Horizon Compactness Ladder, Buchdahl `8/9` Ceiling, Raychaudhuri Caustic Bound & Incompressible Obstruction**:
   - Exact Bekenstein-to-horizon entropy compactness ratio
     `S_Bek(R, M) / S_BH_sphere(R) = C(M, R) = 2 G M / (R c²)` and exact
     three-tier geometric ladder
     `S_BH_mass(M) = C(M, R) S_Bek(R, M) = C(M, R)² S_BH_sphere(R)` with
     simultaneous coalescence iff `C(M, R) = 1` (`R = R_s`).
   - Calculus/FTC proof of Buchdahl's `8/9` isotropic fluid ceiling: from
     surface junction `ζ(R) = √(1 - C)` and Buchdahl's monotonicity inequality
     `ζ'(r) ≥ (C / (2 R²)) r / √(1 - C (r / R)²)`, proves the sharp central
     lapse upper bound `ζ(0) ≤ (3/2) √(1 - C) - 1/2`, implying `C < 8/9` for
     `ζ(0) > 0` (`C ≤ 8/9` for `ζ(0) ≥ 0`), surface redshift ceiling `z < 2`,
     horizon entropy gap `S_BH_sphere - S_Bek ≥ (1/9) S_BH_sphere`, and exact
     sharpness via the uniform-density interior Schwarzschild star witness.
   - Differential-inequality proof of the Raychaudhuri caustic time upper bound
     `τ_* < (d - 1) / |θ₀|` (hence `τ_* ≤ (d - 1) / |θ₀|`) for every smooth
     focusing interval `[0, τ_*]` obeying `θ' ≤ -θ² / (d - 1)` with `θ(0) < 0`,
     pointwise Riccati envelope `θ(τ) ≤ θ₀ / (1 + θ₀ τ / (d - 1))`, viscous
     shear-accelerated caustic tightening, and exact blow-up attainment witness
     at `τ_* = (d - 1) / |θ₀|`.
   - Incompressible (`θ = 0`) obstruction theorems: pointwise `rhoDot = 0`,
     Lagrangian density constancy `ρ(t) = ρ(0)`, parcel volume preservation
     `V(t) = V(0)`, `Navier.Incompressible` bridge, control-volume necessity
     dichotomy (local compaction requires compressibility or boundary mass
     inflow), and irrotational incompressible Raychaudhuri rigidity.
-/

set_option autoImplicit false

noncomputable section

open Matrix Set Filter intervalIntegral
open scoped BigOperators Matrix

namespace Navier.Analysis.GravitationalCompactionStressEnergy

open Navier
open Navier.Analysis.VorticityStretchingDeWitt
open Navier.Analysis.EnergyViscousDissipation

/-! ## Section 1: Fluid Mass-Flow Continuity & Two-Sided Exponential Density Envelope -/

/-- Pointwise compressible mass-flow continuity residual `ρ̇ + ρ θ` where `θ = div u`. -/
def continuityResidual (rhoDot rho theta : ℝ) : ℝ :=
  rhoDot + rho * theta

/-- Compressible continuity law `ρ̇ + ρ θ = 0`. -/
def SatisfiesContinuity (rhoDot rho theta : ℝ) : Prop :=
  continuityResidual rhoDot rho theta = 0

/-- Continuity is equivalent to `ρ̇ = -ρ θ`. -/
theorem continuity_rhoDot_eq (rhoDot rho theta : ℝ) :
    SatisfiesContinuity rhoDot rho theta ↔ rhoDot = -(rho * theta) := by
  unfold SatisfiesContinuity continuityResidual
  constructor <;> intro h <;> linarith

/-- Sharp sign trichotomy for compressible continuity at positive density `ρ > 0`:
local compaction (`ρ̇ > 0`) occurs iff divergence is negative (`θ < 0`),
density preservation (`ρ̇ = 0`) iff incompressible (`θ = 0`), and rarefaction
(`ρ̇ < 0`) iff divergence is positive (`θ > 0`). -/
theorem continuity_sign_trichotomy {rhoDot rho theta : ℝ}
    (hρ : 0 < rho) (hcont : SatisfiesContinuity rhoDot rho theta) :
    (0 < rhoDot ↔ theta < 0) ∧
    (rhoDot = 0 ↔ theta = 0) ∧
    (rhoDot < 0 ↔ 0 < theta) := by
  have hdot : rhoDot = -(rho * theta) := (continuity_rhoDot_eq rhoDot rho theta).mp hcont
  refine ⟨?_, ?_, ?_⟩
  · rw [hdot]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · rw [hdot]
    constructor
    · intro h
      have hmul : rho * theta = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hρ.ne'
    · intro h
      simp [h]
  · rw [hdot]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith

/-- Exact Eulerian mass-flux divergence product rule in `Navier.Space`:
`div(ρ u) = (u · ∇ρ) + ρ div u`. -/
theorem eulerian_mass_flux_divergence
    (ρ : PressureField) (u : VelocityField) (x : Space)
    (hρ : DifferentiableAt ℝ ρ x) (hu : DifferentiableAt ℝ u x) :
    staticDivergence (fun y => ρ y • u y) x =
      (∑ i : Fin 3, staticGradient ρ x i * u x i) + ρ x * staticDivergence u x :=
  staticDivergence_smul ρ u x hρ hu

/-- Equivalence of Eulerian mass conservation `∂_t ρ + div(ρ u) = 0` and
Lagrangian material continuity `D_t ρ + ρ div u = 0` with material derivative
`D_t ρ = ∂_t ρ + u · ∇ρ`. -/
theorem material_continuity_iff_eulerian
    (ρ : PressureField) (u : VelocityField) (x : Space) (rho_t : ℝ)
    (hρ : DifferentiableAt ℝ ρ x) (hu : DifferentiableAt ℝ u x) :
    rho_t + staticDivergence (fun y => ρ y • u y) x = 0 ↔
      SatisfiesContinuity
        (rho_t + ∑ i : Fin 3, staticGradient ρ x i * u x i)
        (ρ x) (staticDivergence u x) := by
  rw [eulerian_mass_flux_divergence ρ u x hρ hu]
  unfold SatisfiesContinuity continuityResidual
  constructor <;> intro h <;> linarith

/-- Exact constant-expansion Lagrangian density solution `ρ(t) = ρ₀ exp(-θ₀ t)`. -/
def lagrangianDensity (ρ₀ θ₀ t : ℝ) : ℝ :=
  ρ₀ * Real.exp (-(θ₀ * t))

theorem lagrangianDensity_zero (ρ₀ θ₀ : ℝ) :
    lagrangianDensity ρ₀ θ₀ 0 = ρ₀ := by
  simp [lagrangianDensity]

theorem lagrangianDensity_pos {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (θ₀ t : ℝ) :
    0 < lagrangianDensity ρ₀ θ₀ t :=
  mul_pos hρ₀ (Real.exp_pos _)

/-- `lagrangianDensity ρ₀ θ₀` solves the exact Lagrangian continuity ODE
`ρ'(t) = -ρ(t) θ₀` everywhere on `ℝ`. -/
theorem lagrangianDensity_hasDerivAt (ρ₀ θ₀ t : ℝ) :
    HasDerivAt (lagrangianDensity ρ₀ θ₀) (-(lagrangianDensity ρ₀ θ₀ t * θ₀)) t := by
  have hlin : HasDerivAt (fun s : ℝ => -(θ₀ * s)) (-θ₀) t := by
    have h1 : HasDerivAt (fun s : ℝ => θ₀ * s) θ₀ t := by
      simpa using (hasDerivAt_id t).const_mul θ₀
    exact h1.neg
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(θ₀ * s)))
      (Real.exp (-(θ₀ * t)) * (-θ₀)) t := hlin.exp
  exact (hexp.const_mul ρ₀).congr_deriv (by unfold lagrangianDensity; ring)

/-- Sharp two-sided exponential compaction envelope for any differentiable
nonnegative density trajectory solving `ρ'(t) + ρ(t) θ(t) = 0` with bounded
expansion `θ_min ≤ θ(t) ≤ θ_max` on `[0, T]`:
`ρ(0) exp(-θ_max T) ≤ ρ(T) ≤ ρ(0) exp(-θ_min T)`. -/
theorem lagrangian_density_two_sided_envelope
    {ρ θ : ℝ → ℝ} {θ_min θ_max T : ℝ} (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt ρ (-(ρ t * θ t)) t)
    (hρ_nonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ ρ t)
    (hθ_bounds : ∀ t ∈ Icc (0 : ℝ) T, θ_min ≤ θ t ∧ θ t ≤ θ_max) :
    ρ 0 * Real.exp (-(θ_max * T)) ≤ ρ T ∧
      ρ T ≤ ρ 0 * Real.exp (-(θ_min * T)) := by
  constructor
  · let F := fun t => ρ t * Real.exp (θ_max * t)
    have hF : ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivAt F (ρ t * (θ_max - θ t) * Real.exp (θ_max * t)) t := by
      intro t ht
      have hlin : HasDerivAt (fun s : ℝ => θ_max * s) θ_max t := by
        simpa using (hasDerivAt_id t).const_mul θ_max
      have hm := (hderiv t ht).mul hlin.exp
      convert hm using 1
      ring
    have hmono : MonotoneOn F (Icc (0 : ℝ) T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      intro t ht
      have hmem : t ∈ Icc (0 : ℝ) T := interior_subset ht
      rw [(hF t hmem).deriv]
      have h1 : 0 ≤ ρ t := hρ_nonneg t hmem
      have h2 : 0 ≤ θ_max - θ t := sub_nonneg.mpr (hθ_bounds t hmem).2
      have h3 : 0 ≤ Real.exp (θ_max * t) := (Real.exp_pos _).le
      exact mul_nonneg (mul_nonneg h1 h2) h3
    have hle := hmono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
    change ρ 0 * Real.exp (θ_max * 0) ≤ ρ T * Real.exp (θ_max * T) at hle
    simp only [mul_zero, Real.exp_zero, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(θ_max * T))).le
    have hcancel : ρ T * Real.exp (θ_max * T) * Real.exp (-(θ_max * T)) = ρ T := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rwa [hcancel] at hmul
  · let G := fun t => ρ t * Real.exp (θ_min * t)
    have hG : ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivAt G (ρ t * (θ_min - θ t) * Real.exp (θ_min * t)) t := by
      intro t ht
      have hlin : HasDerivAt (fun s : ℝ => θ_min * s) θ_min t := by
        simpa using (hasDerivAt_id t).const_mul θ_min
      have hm := (hderiv t ht).mul hlin.exp
      convert hm using 1
      ring
    have hanti : AntitoneOn G (Icc (0 : ℝ) T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hG t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      intro t ht
      have hmem : t ∈ Icc (0 : ℝ) T := interior_subset ht
      rw [(hG t hmem).deriv]
      have h1 : 0 ≤ ρ t := hρ_nonneg t hmem
      have h2 : θ_min - θ t ≤ 0 := sub_nonpos.mpr (hθ_bounds t hmem).1
      have h3 : 0 ≤ Real.exp (θ_min * t) := (Real.exp_pos _).le
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) h3
    have hle := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
    change ρ T * Real.exp (θ_min * T) ≤ ρ 0 * Real.exp (θ_min * 0) at hle
    simp only [mul_zero, Real.exp_zero, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(θ_min * T))).le
    have hcancel : ρ T * Real.exp (θ_min * T) * Real.exp (-(θ_min * T)) = ρ T := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rwa [hcancel] at hmul

/-- Both endpoints of `lagrangian_density_two_sided_envelope` are exactly
attained by constant-expansion trajectories `θ(t) ≡ θ_max` (lower) and
`θ(t) ≡ θ_min` (upper). -/
theorem lagrangian_density_envelope_attained (ρ₀ θ_min θ_max T : ℝ) :
    (∀ t, HasDerivAt (lagrangianDensity ρ₀ θ_max)
        (-(lagrangianDensity ρ₀ θ_max t * θ_max)) t) ∧
    lagrangianDensity ρ₀ θ_max T = ρ₀ * Real.exp (-(θ_max * T)) ∧
    (∀ t, HasDerivAt (lagrangianDensity ρ₀ θ_min)
        (-(lagrangianDensity ρ₀ θ_min t * θ_min)) t) ∧
    lagrangianDensity ρ₀ θ_min T = ρ₀ * Real.exp (-(θ_min * T)) :=
  ⟨fun t => lagrangianDensity_hasDerivAt ρ₀ θ_max t, rfl,
   fun t => lagrangianDensity_hasDerivAt ρ₀ θ_min t, rfl⟩

/-! ## Section 2: Navier–Stokes Stress-Energy Tensor & Viscous–Raychaudhuri Shear Identity -/

/-- Rank-1 velocity outer product `(u ⊗ u)_{ij} = u_i u_j`. -/
def velocityOuter (u : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => u i * u j

/-- Navier–Stokes momentum-flux stress-energy tensor
`T_{ij} = p δ_{ij} - 2 ν S_{ij} + ρ u_i u_j`. -/
def stressEnergyTensor (p ν ρ : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) (u : Space) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  p • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (2 * ν) • S + ρ • velocityOuter u

/-- Viscous stress tensor `τ_{ij} = 2 ν S_{ij}`. -/
def viscousStressTensor (ν : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (2 * ν) • S

/-- Cauchy stress tensor `σ_Cauchy = -p I₃ + 2 ν S`. -/
def cauchyStressTensor (p ν : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  -(p • (1 : Matrix (Fin 3) (Fin 3) ℝ)) + viscousStressTensor ν S

/-- Pointwise viscous energy dissipation density `Φ = 2 ν ‖S‖_F²`. -/
def viscousDissipation (ν : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  2 * ν * frobSq S

/-- Entrywise formula for `stressEnergyTensor`: `T_{ij} = p δ_{ij} - 2 ν S_{ij} + ρ u_i u_j`. -/
theorem stressEnergyTensor_apply (p ν ρ : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) (u : Space)
    (i j : Fin 3) :
    stressEnergyTensor p ν ρ S u i j =
      (if i = j then p else 0) - 2 * ν * S i j + ρ * (u i * u j) := by
  simp only [stressEnergyTensor, velocityOuter, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Momentum-flux tensor equals minus the Cauchy stress plus advective momentum flux. -/
theorem stressEnergyTensor_eq_neg_cauchy_add_advective
    (p ν ρ : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) (u : Space) :
    stressEnergyTensor p ν ρ S u = -cauchyStressTensor p ν S + ρ • velocityOuter u := by
  ext i j
  simp only [stressEnergyTensor, cauchyStressTensor, viscousStressTensor,
    Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Symmetry of the Navier–Stokes stress-energy tensor whenever `S` is symmetric. -/
theorem stressEnergyTensor_transpose (p ν ρ : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) (u : Space)
    (hS : Sᵀ = S) :
    (stressEnergyTensor p ν ρ S u)ᵀ = stressEnergyTensor p ν ρ S u := by
  ext i j
  have hSij : S j i = S i j := by
    have := congr_fun (congr_fun hS i) j
    simpa [Matrix.transpose_apply] using this
  simp only [Matrix.transpose_apply, stressEnergyTensor_apply, eq_comm, hSij, mul_comm (u j)]

/-- Exact trace identity `tr T = 3 p - 2 ν tr S + ρ ‖u‖₂²`. -/
theorem trace_stressEnergyTensor (p ν ρ : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) (u : Space) :
    Matrix.trace (stressEnergyTensor p ν ρ S u) =
      3 * p - 2 * ν * Matrix.trace S + ρ * euclidSq u := by
  simp only [Matrix.trace, Matrix.diag_apply, stressEnergyTensor_apply, euclidSq, dotProduct,
    Fin.sum_univ_three, ↓reduceIte]
  ring

/-- Exact Frobenius contraction of viscous stress with strain yields viscous dissipation:
`⟨2 ν S, S⟩_F = 2 ν ‖S‖_F²`. -/
theorem frobInner_viscousStress_strain (ν : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (viscousStressTensor ν S) S = viscousDissipation ν S := by
  simp only [frobInner, viscousStressTensor, viscousDissipation, frobSq,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- Nonnegativity of viscous dissipation `2 ν ‖S‖_F² ≥ 0` for `ν ≥ 0`. -/
theorem viscousDissipation_nonneg {ν : ℝ} (hν : 0 ≤ ν) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ viscousDissipation ν S :=
  mul_nonneg (mul_nonneg (by norm_num) hν) (frobSq_nonneg S)

/-- Characterization of zero squared Frobenius norm on 3×3 matrices. -/
theorem frobSq_eq_zero_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hsum : ∑ a : Fin 3, ∑ b : Fin 3, (A a b) ^ 2 = 0 := h
    have hi : ∑ b : Fin 3, (A i b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg (A a b)).mp hsum i (Finset.mem_univ i)
    have hij : (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (A i b)).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · intro h
    subst h
    simp [frobSq]

/-- For positive viscosity `ν > 0`, viscous dissipation vanishes iff the strain vanishes. -/
theorem viscousDissipation_eq_zero_iff {ν : ℝ} (hν : 0 < ν) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    viscousDissipation ν S = 0 ↔ S = 0 := by
  unfold viscousDissipation
  have h2ν : (2 * ν : ℝ) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right h2ν, frobSq_eq_zero_iff]

/-- Exact Cauchy-stress mechanical work contraction with the full velocity gradient `G = S + Ω`:
`⟨-p I₃ + 2 ν S, G⟩_F = -p tr G + 2 ν ‖S‖_F²`. Antisymmetric vorticity performs zero work. -/
theorem frobInner_cauchyStress_grad (p ν : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (cauchyStressTensor p ν (strain G)) G =
      -(p * Matrix.trace G) + viscousDissipation ν (strain G) := by
  simp only [frobInner, cauchyStressTensor, viscousStressTensor, viscousDissipation,
    frobSq, strain, Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply, smul_eq_mul,
    Fin.sum_univ_three, ↓reduceIte, Fin.isValue]
  norm_num
  ring

/-- Exact stress-energy contraction with strain:
`⟨T, S⟩_F = p tr S - 2 ν ‖S‖_F² + ρ ⟨u, S u⟩`. -/
theorem frobInner_stressEnergy_strain (p ν ρ : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) (u : Space) :
    frobInner (stressEnergyTensor p ν ρ S u) S =
      p * Matrix.trace S - viscousDissipation ν S + ρ * (u ⬝ᵥ S.mulVec u) := by
  simp only [frobInner, stressEnergyTensor_apply, Matrix.trace, Matrix.diag_apply,
    viscousDissipation, frobSq, dotProduct, Matrix.mulVec, Fin.sum_univ_three, ↓reduceIte]
  norm_num
  ring

/-- Traceless shear tensor `σ = S - (tr S / 3) I₃` of a 3×3 symmetric strain tensor. -/
def tracelessShear (S : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  S - (Matrix.trace S / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Hawking–Ellis Raychaudhuri shear scalar squared `σ² = (1/2) ‖σ‖_F²`,
so the Raychaudhuri shear focusing term is `2 σ² = ‖σ‖_F² ≥ 0`. -/
def shearScalarSq (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobSq (tracelessShear (strain G))

/-- Hawking–Ellis Raychaudhuri vorticity scalar squared `ω² = (1/2) ‖Ω‖_F²`,
so the Raychaudhuri vorticity defocusing term is `2 ω² = ‖Ω‖_F² = (1/2) ‖curl u‖₂² ≥ 0`. -/
def vorticityScalarSq (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobSq (vorticityTensor G)

theorem trace_tracelessShear (S : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace (tracelessShear S) = 0 := by
  simp only [tracelessShear, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three, ↓reduceIte]
  ring

theorem tracelessShear_transpose (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) :
    (tracelessShear S)ᵀ = tracelessShear S := by
  ext i j
  have hSij : S j i = S i j := by
    have := congr_fun (congr_fun hS i) j
    simpa [Matrix.transpose_apply] using this
  simp only [Matrix.transpose_apply, tracelessShear, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, eq_comm, hSij]

/-- Traceless shear is Frobenius-orthogonal to the isotropic expansion tensor `(θ/3) I₃`. -/
theorem frobInner_tracelessShear_isotropic (S : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (tracelessShear S) ((Matrix.trace S / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
  simp only [frobInner, tracelessShear, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three, ↓reduceIte]
  norm_num
  ring

/-- Exact Pythagorean split of the strain tensor norm into Raychaudhuri shear and
isotropic expansion: `‖S‖_F² = 2 σ² + θ² / 3`. -/
theorem frobSq_strain_eq_shear_add_expansion (G : Matrix (Fin 3) (Fin 3) ℝ) :
    frobSq (strain G) = 2 * shearScalarSq G + (Matrix.trace G) ^ 2 / 3 := by
  simp only [shearScalarSq, tracelessShear, frobSq, strain, Matrix.trace, Matrix.diag_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three, ↓reduceIte]
  norm_num
  ring

/-- Nonnegativity of the Raychaudhuri shear focusing term `2 σ² ≥ 0`. -/
theorem two_shearScalarSq_nonneg (G : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ 2 * shearScalarSq G := by
  unfold shearScalarSq
  have h := frobSq_nonneg (tracelessShear (strain G))
  linarith

/-- Nonnegativity of the Raychaudhuri vorticity defocusing term `2 ω² ≥ 0`. -/
theorem two_vorticityScalarSq_nonneg (G : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ 2 * vorticityScalarSq G := by
  unfold vorticityScalarSq
  have h := frobSq_nonneg (vorticityTensor G)
  linarith

theorem two_shearScalarSq_eq_zero_iff (G : Matrix (Fin 3) (Fin 3) ℝ) :
    2 * shearScalarSq G = 0 ↔ tracelessShear (strain G) = 0 := by
  have h : 2 * shearScalarSq G = frobSq (tracelessShear (strain G)) := by
    unfold shearScalarSq; ring
  rw [h, frobSq_eq_zero_iff]

theorem two_vorticityScalarSq_eq_half_enstrophy (G : Matrix (Fin 3) (Fin 3) ℝ) :
    2 * vorticityScalarSq G = (1 / 2 : ℝ) * euclidSq (vorticityVec G) := by
  have h : 2 * vorticityScalarSq G = frobSq (vorticityTensor G) := by
    unfold vorticityScalarSq; ring
  rw [h, frobSq_vorticityTensor_eq]

/-- **Exact Viscous-Dissipation to Raychaudhuri Shear Identity**:
`2 ν ‖S‖_F² = 2 ν (2 σ²) + (2/3) ν θ²`.
Every unit of traceless shear `2 σ² ≥ 0` in Raychaudhuri focusing carries
exact viscous dissipation `2 ν (2 σ²) ≥ 0`. -/
theorem viscousDissipation_eq_raychaudhuri_split (ν : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    viscousDissipation ν (strain G) =
      2 * ν * (2 * shearScalarSq G) + (2 / 3 : ℝ) * ν * (Matrix.trace G) ^ 2 := by
  unfold viscousDissipation
  rw [frobSq_strain_eq_shear_add_expansion]
  ring

/-- Normalized form for `ν ≠ 0`: the entire symmetric focusing sum
`θ² / 3 + 2 σ²` in 3D Raychaudhuri's equation equals `viscousDissipation ν (strain G) / (2 ν)`. -/
theorem raychaudhuri_focusing_sum_eq_viscousDissipation_div
    {ν : ℝ} (hν : ν ≠ 0) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.trace G) ^ 2 / 3 + 2 * shearScalarSq G =
      viscousDissipation ν (strain G) / (2 * ν) := by
  rw [viscousDissipation_eq_raychaudhuri_split]
  field_simp
  ring

/-- **Exact 3D Raychaudhuri Kinematic Trace Identity**:
`-tr(G²) = -θ²/3 - 2 σ² + 2 ω²`, bridging `VorticityStretchingDeWitt.trace_grad_sq_eq`
directly to Raychaudhuri's congruence focusing decomposition. -/
theorem raychaudhuri_kinematic_trace_identity (G : Matrix (Fin 3) (Fin 3) ℝ) :
    -Matrix.trace (G * G) =
      -(Matrix.trace G) ^ 2 / 3 - 2 * shearScalarSq G + 2 * vorticityScalarSq G := by
  rw [trace_grad_sq_eq, frobSq_strain_eq_shear_add_expansion,
    ← two_vorticityScalarSq_eq_half_enstrophy]
  ring

/-- Viscous-dissipation form of the Raychaudhuri kinematic identity (`ν ≠ 0`):
`-tr(G²) = -(2 ν ‖S‖_F²) / (2 ν) + 2 ω²`. -/
theorem raychaudhuri_kinematic_via_viscousDissipation
    {ν : ℝ} (hν : ν ≠ 0) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    -Matrix.trace (G * G) =
      -(viscousDissipation ν (strain G) / (2 * ν)) + 2 * vorticityScalarSq G := by
  rw [raychaudhuri_kinematic_trace_identity, ← raychaudhuri_focusing_sum_eq_viscousDissipation_div hν]
  ring

/-- **Sharp Two-Sided Viscous-to-Raychaudhuri Dissipation Pin** (`ν ≥ 0`):
1. `2 ν (2 σ²) ≤ 2 ν ‖S‖_F²` (attained iff incompressible `tr G = 0`, for `ν > 0`);
2. `(2/3) ν θ² ≤ 2 ν ‖S‖_F²` (attained iff shear-free `σ = 0`, for `ν > 0`);
3. `0 ≤ 2 ν ‖S‖_F² ≤ 2 ν ‖G‖_F²` (lower attained iff `S = 0`; upper attained iff irrotational `ω = 0`). -/
theorem viscousDissipation_two_sided_pin {ν : ℝ} (hν : 0 ≤ ν) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    2 * ν * (2 * shearScalarSq G) ≤ viscousDissipation ν (strain G) ∧
    (2 / 3 : ℝ) * ν * (Matrix.trace G) ^ 2 ≤ viscousDissipation ν (strain G) ∧
    0 ≤ viscousDissipation ν (strain G) ∧
    viscousDissipation ν (strain G) ≤ 2 * ν * frobSq G := by
  have hsplit := viscousDissipation_eq_raychaudhuri_split ν G
  have hgrad := frobSq_grad_eq G
  have hsh := two_shearScalarSq_nonneg G
  have heuc := euclidSq_nonneg (vorticityVec G)
  have hsq : 0 ≤ (Matrix.trace G) ^ 2 := sq_nonneg _
  refine ⟨?_, ?_, viscousDissipation_nonneg hν (strain G), ?_⟩
  · rw [hsplit]
    nlinarith
  · rw [hsplit]
    nlinarith
  · unfold viscousDissipation
    rw [hgrad]
    nlinarith

/-- Exact attainment characterizations for the viscous-to-Raychaudhuri pin (`ν > 0`). -/
theorem viscousDissipation_pin_equality_iff {ν : ℝ} (hν : 0 < ν) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (viscousDissipation ν (strain G) = 2 * ν * (2 * shearScalarSq G) ↔ Matrix.trace G = 0) ∧
    (viscousDissipation ν (strain G) = (2 / 3 : ℝ) * ν * (Matrix.trace G) ^ 2 ↔
      tracelessShear (strain G) = 0) ∧
    (viscousDissipation ν (strain G) = 2 * ν * frobSq G ↔ vorticityVec G = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [viscousDissipation_eq_raychaudhuri_split]
    constructor
    · intro h
      have hsq : (Matrix.trace G) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsq
    · intro h
      simp [h]
  · rw [viscousDissipation_eq_raychaudhuri_split, ← two_shearScalarSq_eq_zero_iff]
    constructor
    · intro h; nlinarith
    · intro h; simp [h]
  · unfold viscousDissipation
    rw [frobSq_grad_eq G]
    constructor
    · intro h
      have he : euclidSq (vorticityVec G) = 0 := by nlinarith
      ext i
      have hsum : ∑ k : Fin 3, (vorticityVec G k) ^ 2 = 0 := by
        simpa [euclidSq_eq_sum_sq] using he
      have hi : (vorticityVec G i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    · intro h
      simp [h, euclidSq]

/-- Bridge to `Navier.Analysis.EnergyViscousDissipation`: the coordinate
derivative-energy density equals `frobSq (velocityGrad u x)` identically. -/
theorem derivativeEnergyDensity_eq_frobSq_velocityGrad (u : VelocityField) (x : Space) :
    derivativeEnergyDensity u x = frobSq (velocityGrad u x) := by
  unfold derivativeEnergyDensity coordinateDerivativeField frobSq velocityGrad
  rw [Finset.sum_comm]
  rfl

/-- Pointwise Navier viscous dissipation split linking `EnergyViscousDissipation`,
`VorticityStretchingDeWitt`, and Raychaudhuri shear:
`2 ν |∇u|² = 2 ν (2 σ²) + (2/3) ν (div u)² + ν ‖curl u‖₂²`. -/
theorem navier_pointwise_dissipation_raychaudhuri_bridge
    (ν : ℝ) (u : VelocityField) (x : Space) :
    2 * ν * derivativeEnergyDensity u x =
      2 * ν * (2 * shearScalarSq (velocityGrad u x)) +
      (2 / 3 : ℝ) * ν * (staticDivergence u x) ^ 2 +
      ν * euclidSq (Vorticity.staticCurl u x) := by
  rw [derivativeEnergyDensity_eq_frobSq_velocityGrad, frobSq_grad_eq,
    frobSq_strain_eq_shear_add_expansion, trace_velocityGrad, vorticityVec_velocityGrad]
  ring

/-- Pure isotropic compaction velocity gradient `G = (θ / 3) I₃` (shear-free, irrotational). -/
def isotropicCompactionMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (θ / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Incompressible pure shear velocity gradient `G = diag(γ, -γ, 0)` (expansion-free, irrotational). -/
def pureShearMat (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![γ, -γ, 0]

/-- Pure rigid rotation velocity gradient (zero strain, zero dissipation, nonzero vorticity). -/
def pureRigidRotationMat (ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -ω, 0], ![ω, 0, 0], ![0, 0, 0]]

/-- Extremal witnesses attaining every endpoint of the viscous-to-Raychaudhuri pin. -/
theorem viscous_raychaudhuri_extremal_witnesses (ν θ γ ω : ℝ) :
    -- 1. Pure isotropic compaction: shear = 0, vorticity = 0, attains (2/3) ν θ² and 2 ν ‖G‖_F²
    (Matrix.trace (isotropicCompactionMat θ) = θ ∧
      2 * shearScalarSq (isotropicCompactionMat θ) = 0 ∧
      viscousDissipation ν (strain (isotropicCompactionMat θ)) = (2 / 3 : ℝ) * ν * θ ^ 2 ∧
      viscousDissipation ν (strain (isotropicCompactionMat θ)) =
        2 * ν * frobSq (isotropicCompactionMat θ)) ∧
    -- 2. Incompressible pure shear: trace = 0, 2 σ² = 2 γ², attains 2 ν (2 σ²) = 4 ν γ²
    (Matrix.trace (pureShearMat γ) = 0 ∧
      2 * shearScalarSq (pureShearMat γ) = 2 * γ ^ 2 ∧
      viscousDissipation ν (strain (pureShearMat γ)) = 4 * ν * γ ^ 2) ∧
    -- 3. Pure rigid rotation: trace = 0, strain = 0, viscous dissipation = 0, 2 ω_R² = 2 ω²
    (Matrix.trace (pureRigidRotationMat ω) = 0 ∧
      viscousDissipation ν (strain (pureRigidRotationMat ω)) = 0 ∧
      2 * vorticityScalarSq (pureRigidRotationMat ω) = 2 * ω ^ 2) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp [isotropicCompactionMat, Matrix.trace, Matrix.diag_apply]
    ring
  · simp [isotropicCompactionMat, shearScalarSq, tracelessShear, frobSq, strain,
      Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    ring
  · simp [isotropicCompactionMat, viscousDissipation, frobSq, strain, Fin.sum_univ_three]
    ring
  · simp only [isotropicCompactionMat, viscousDissipation, frobSq, strain,
      Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_three, ↓reduceIte]
    norm_num
    ring
  · simp [pureShearMat, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  · simp [pureShearMat, shearScalarSq, tracelessShear, frobSq, strain,
      Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    ring
  · simp [pureShearMat, viscousDissipation, frobSq, strain, Fin.sum_univ_three]
    ring
  · simp [pureRigidRotationMat, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  · simp [pureRigidRotationMat, viscousDissipation, frobSq, strain, Fin.sum_univ_three]
  · simp [pureRigidRotationMat, vorticityScalarSq, frobSq, vorticityTensor, Fin.sum_univ_three]
    ring

/-! ## Section 3: Jeans Gravitational Compaction Threshold & Two-Sided Stability Pin -/

/-- Squared Jeans critical wavenumber `k_J² = 4 π G ρ / c_s²`. -/
def jeansWavenumberSq (G ρ c_s : ℝ) : ℝ :=
  4 * Real.pi * G * ρ / c_s ^ 2

/-- Jeans critical wavenumber `k_J = √(4 π G ρ / c_s²)`. -/
def jeansWavenumber (G ρ c_s : ℝ) : ℝ :=
  Real.sqrt (jeansWavenumberSq G ρ c_s)

/-- Jeans dispersion relation `ω² = c_s² k² - 4 π G ρ`. -/
def jeansDispersionSq (c_s G ρ k : ℝ) : ℝ :=
  c_s ^ 2 * k ^ 2 - 4 * Real.pi * G * ρ

/-- Gravitational compaction instability growth rate squared `γ² = 4 π G ρ - c_s² k² = -ω²`. -/
def jeansGrowthRateSq (c_s G ρ k : ℝ) : ℝ :=
  4 * Real.pi * G * ρ - c_s ^ 2 * k ^ 2

/-- Critical Jeans density `ρ_J(k) = c_s² k² / (4 π G)` for fixed wavenumber `k`. -/
def jeansCriticalDensity (c_s G k : ℝ) : ℝ :=
  c_s ^ 2 * k ^ 2 / (4 * Real.pi * G)

theorem jeansDispersionSq_eq_neg_growthRateSq (c_s G ρ k : ℝ) :
    jeansDispersionSq c_s G ρ k = -jeansGrowthRateSq c_s G ρ k := by
  unfold jeansDispersionSq jeansGrowthRateSq
  ring

theorem jeansWavenumber_sq {G ρ c_s : ℝ} (hG : 0 ≤ G) (hρ : 0 ≤ ρ) :
    (jeansWavenumber G ρ c_s) ^ 2 = jeansWavenumberSq G ρ c_s := by
  unfold jeansWavenumber jeansWavenumberSq
  apply Real.sq_sqrt
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  positivity

/-- Exact factorization of the Jeans dispersion relation around `k_J²`:
`ω² = c_s² (k² - k_J²)`. -/
theorem jeansDispersionSq_factor {c_s : ℝ} (hc : c_s ≠ 0) (G ρ k : ℝ) :
    jeansDispersionSq c_s G ρ k = c_s ^ 2 * (k ^ 2 - jeansWavenumberSq G ρ c_s) := by
  unfold jeansDispersionSq jeansWavenumberSq
  have hc2 : c_s ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp

/-- Exact factorization of the Jeans growth rate around `k_J²`:
`γ² = c_s² (k_J² - k²)`. -/
theorem jeansGrowthRateSq_factor {c_s : ℝ} (hc : c_s ≠ 0) (G ρ k : ℝ) :
    jeansGrowthRateSq c_s G ρ k = c_s ^ 2 * (jeansWavenumberSq G ρ c_s - k ^ 2) := by
  rw [show jeansGrowthRateSq c_s G ρ k = -jeansDispersionSq c_s G ρ k by
        rw [jeansDispersionSq_eq_neg_growthRateSq, neg_neg],
      jeansDispersionSq_factor hc]
  ring

/-- **Sharp Two-Sided Jeans Stability Dichotomy / Trichotomy** (`c_s ≠ 0`):
1. Acoustic stabilization: `ω² > 0 ↔ k² > k_J²`;
2. Exact neutral marginal stability: `ω² = 0 ↔ k² = k_J²`;
3. Gravitational compaction instability: `ω² < 0 ↔ k² < k_J²`,
   equivalently positive growth rate `γ² > 0 ↔ k² < k_J²`. -/
theorem jeans_stability_trichotomy {c_s : ℝ} (hc : c_s ≠ 0) (G ρ k : ℝ) :
    (0 < jeansDispersionSq c_s G ρ k ↔ jeansWavenumberSq G ρ c_s < k ^ 2) ∧
    (jeansDispersionSq c_s G ρ k = 0 ↔ k ^ 2 = jeansWavenumberSq G ρ c_s) ∧
    (jeansDispersionSq c_s G ρ k < 0 ↔ k ^ 2 < jeansWavenumberSq G ρ c_s) ∧
    (0 < jeansGrowthRateSq c_s G ρ k ↔ k ^ 2 < jeansWavenumberSq G ρ c_s) := by
  have hc2 : 0 < c_s ^ 2 := sq_pos_of_ne_zero hc
  have hfac := jeansDispersionSq_factor hc G ρ k
  have hgfac := jeansGrowthRateSq_factor hc G ρ k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfac, mul_pos_iff_of_pos_left hc2, sub_pos]
  · rw [hfac, mul_eq_zero, or_iff_right hc2.ne', sub_eq_zero]
  · rw [hfac]
    constructor
    · intro h
      have hsub : k ^ 2 - jeansWavenumberSq G ρ c_s < 0 := by nlinarith
      linarith
    · intro h
      have hsub : k ^ 2 - jeansWavenumberSq G ρ c_s < 0 := by linarith
      exact mul_neg_of_pos_of_neg hc2 hsub
  · rw [hgfac, mul_pos_iff_of_pos_left hc2, sub_pos]

/-- Dual critical-density criterion (`G > 0`): gravitational compaction occurs iff
`ρ > ρ_J(k) = c_s² k² / (4 π G)`. -/
theorem jeans_critical_density_iff {G : ℝ} (hG : 0 < G) (c_s ρ k : ℝ) :
    jeansDispersionSq c_s G ρ k < 0 ↔ jeansCriticalDensity c_s G k < ρ := by
  unfold jeansDispersionSq jeansCriticalDensity
  have h4piG : 0 < 4 * Real.pi * G := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [div_lt_iff₀ h4piG]
  constructor <;> intro h <;> linarith

/-- **Sharp Two-Sided Jeans Dispersion Envelope**: for all `k` and `G, ρ ≥ 0`,
`-4 π G ρ ≤ ω² ≤ c_s² k²`, with exact lower attainment iff `c_s * k = 0`
(free-fall mode `k = 0`) and exact upper attainment iff `G * ρ = 0` (gravity-free acoustic limit). -/
theorem jeansDispersionSq_two_sided_pin {G ρ : ℝ} (hG : 0 ≤ G) (hρ : 0 ≤ ρ) (c_s k : ℝ) :
    -(4 * Real.pi * G * ρ) ≤ jeansDispersionSq c_s G ρ k ∧
    jeansDispersionSq c_s G ρ k ≤ c_s ^ 2 * k ^ 2 ∧
    (jeansDispersionSq c_s G ρ k = -(4 * Real.pi * G * ρ) ↔ c_s * k = 0) ∧
    (jeansDispersionSq c_s G ρ k = c_s ^ 2 * k ^ 2 ↔ G * ρ = 0) := by
  unfold jeansDispersionSq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgrav : 0 ≤ 4 * Real.pi * G * ρ := by positivity
  have hcs : 0 ≤ c_s ^ 2 * k ^ 2 := by positivity
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · constructor
    · intro h
      have hsq : (c_s * k) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsq
    · intro h
      have hsq : c_s ^ 2 * k ^ 2 = 0 := by
        calc
          c_s ^ 2 * k ^ 2 = (c_s * k) ^ 2 := by ring
          _ = 0 := by simp [h]
      linarith
  · constructor
    · intro h
      have hmul : 4 * Real.pi * (G * ρ) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
    · intro h
      have : 4 * Real.pi * G * ρ = 4 * Real.pi * (G * ρ) := by ring
      rw [this, h, mul_zero, sub_zero]

/-- **Sharp Two-Sided Unstable Compaction Growth-Rate Pin**: on the unstable band
`k² ≤ k_J²` (`c_s ≠ 0`), `0 ≤ γ² ≤ 4 π G ρ`, with lower attainment iff `k² = k_J²`
(neutral Jeans mode) and upper attainment iff `k = 0` (maximum free-fall instability). -/
theorem jeansGrowthRateSq_two_sided_pin {c_s : ℝ} (hc : c_s ≠ 0) {G ρ k : ℝ}
    (hband : k ^ 2 ≤ jeansWavenumberSq G ρ c_s) :
    0 ≤ jeansGrowthRateSq c_s G ρ k ∧
    jeansGrowthRateSq c_s G ρ k ≤ 4 * Real.pi * G * ρ ∧
    (jeansGrowthRateSq c_s G ρ k = 0 ↔ k ^ 2 = jeansWavenumberSq G ρ c_s) ∧
    (jeansGrowthRateSq c_s G ρ k = 4 * Real.pi * G * ρ ↔ k = 0) := by
  have hc2 : 0 < c_s ^ 2 := sq_pos_of_ne_zero hc
  have hfac := jeansGrowthRateSq_factor hc G ρ k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfac]
    exact mul_nonneg hc2.le (sub_nonneg.mpr hband)
  · unfold jeansGrowthRateSq
    nlinarith [sq_nonneg (c_s * k)]
  · rw [hfac, mul_eq_zero, or_iff_right hc2.ne', sub_eq_zero, eq_comm]
  · unfold jeansGrowthRateSq
    constructor
    · intro h
      have hk2 : c_s ^ 2 * k ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hk2).resolve_left hc2.ne')
    · intro h
      simp [h]

/-- Linearized Jeans unstable compaction mode `δ(t) = δ₀ exp(γ t)`. -/
def jeansUnstableMode (δ₀ γ t : ℝ) : ℝ :=
  δ₀ * Real.exp (γ * t)

/-- Linearized Jeans acoustic oscillatory mode `δ(t) = A cos(ω t) + B sin(ω t)`. -/
def jeansAcousticMode (A B ω t : ℝ) : ℝ :=
  A * Real.cos (ω * t) + B * Real.sin (ω * t)

/-- Linearized Jeans neutral marginal mode `δ(t) = δ₀ + v₀ t`. -/
def jeansMarginalMode (δ₀ v₀ t : ℝ) : ℝ :=
  δ₀ + v₀ * t

/-- Unstable exponential mode solves the linearized Jeans ODE `δ'' + ω² δ = 0`
and grows strictly for `δ₀ > 0, γ > 0, t > 0`. -/
theorem jeansUnstableMode_solves_ode
    {c_s G ρ k δ₀ γ : ℝ} (hγ : γ ^ 2 = jeansGrowthRateSq c_s G ρ k) :
    (∀ t, HasDerivAt (jeansUnstableMode δ₀ γ) (γ * jeansUnstableMode δ₀ γ t) t) ∧
    (∀ t, HasDerivAt (fun s => γ * jeansUnstableMode δ₀ γ s)
      (-(jeansDispersionSq c_s G ρ k) * jeansUnstableMode δ₀ γ t) t) ∧
    (0 < δ₀ → 0 < γ → ∀ t, 0 < t → δ₀ < jeansUnstableMode δ₀ γ t) := by
  have hd1 : ∀ t, HasDerivAt (jeansUnstableMode δ₀ γ) (γ * jeansUnstableMode δ₀ γ t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => γ * s) γ t := by
      simpa using (hasDerivAt_id t).const_mul γ
    exact ((hlin.exp).const_mul δ₀).congr_deriv (by unfold jeansUnstableMode; ring)
  refine ⟨hd1, ?_, ?_⟩
  · intro t
    exact ((hd1 t).const_mul γ).congr_deriv (by
      rw [jeansDispersionSq_eq_neg_growthRateSq, neg_neg, ← hγ]
      ring)
  · intro hδ hγpos t ht
    unfold jeansUnstableMode
    have hexp : 1 < Real.exp (γ * t) := Real.one_lt_exp_iff.mpr (mul_pos hγpos ht)
    nlinarith

/-- Acoustic oscillatory mode solves the linearized Jeans ODE `δ'' + ω² δ = 0`,
conserves the exact mode energy `(δ')² + ω² δ² = ω² (A² + B²)`, and obeys the
sharp two-sided amplitude envelope `0 ≤ δ(t)² ≤ A² + B²`. -/
theorem jeansAcousticMode_solves_ode_and_conserves_energy
    {c_s G ρ k A B ω : ℝ} (hω : ω ^ 2 = jeansDispersionSq c_s G ρ k) :
    let δ' := fun t => -A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t)
    (∀ t, HasDerivAt (jeansAcousticMode A B ω) (δ' t) t) ∧
    (∀ t, HasDerivAt δ' (-(jeansDispersionSq c_s G ρ k) * jeansAcousticMode A B ω t) t) ∧
    (∀ t, (δ' t) ^ 2 + ω ^ 2 * (jeansAcousticMode A B ω t) ^ 2 = ω ^ 2 * (A ^ 2 + B ^ 2)) ∧
    (∀ t, 0 ≤ (jeansAcousticMode A B ω t) ^ 2 ∧
      (jeansAcousticMode A B ω t) ^ 2 ≤ A ^ 2 + B ^ 2) := by
  dsimp only
  have hd1 : ∀ t, HasDerivAt (jeansAcousticMode A B ω)
      (-A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hcos : HasDerivAt (fun s : ℝ => A * Real.cos (ω * s))
        (A * (-Real.sin (ω * t) * ω)) t :=
      ((Real.hasDerivAt_cos (ω * t)).comp t hlin).const_mul A
    have hsin : HasDerivAt (fun s : ℝ => B * Real.sin (ω * s))
        (B * (Real.cos (ω * t) * ω)) t :=
      ((Real.hasDerivAt_sin (ω * t)).comp t hlin).const_mul B
    have hadd : HasDerivAt (jeansAcousticMode A B ω)
        (A * (-Real.sin (ω * t) * ω) + B * (Real.cos (ω * t) * ω)) t := hcos.add hsin
    exact hadd.congr_deriv (by ring)
  refine ⟨hd1, ?_, ?_, ?_⟩
  · intro t
    have hlin : HasDerivAt (fun s : ℝ => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hsin : HasDerivAt (fun s : ℝ => -A * ω * Real.sin (ω * s))
        (-A * ω * (Real.cos (ω * t) * ω)) t :=
      ((Real.hasDerivAt_sin (ω * t)).comp t hlin).const_mul (-A * ω)
    have hcos : HasDerivAt (fun s : ℝ => B * ω * Real.cos (ω * s))
        (B * ω * (-Real.sin (ω * t) * ω)) t :=
      ((Real.hasDerivAt_cos (ω * t)).comp t hlin).const_mul (B * ω)
    have hadd : HasDerivAt (fun s => -A * ω * Real.sin (ω * s) + B * ω * Real.cos (ω * s))
        (-A * ω * (Real.cos (ω * t) * ω) + B * ω * (-Real.sin (ω * t) * ω)) t := hsin.add hcos
    exact hadd.congr_deriv (by unfold jeansAcousticMode; rw [← hω]; ring)
  · intro t
    unfold jeansAcousticMode
    calc
      (-A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t)) ^ 2 +
          ω ^ 2 * (A * Real.cos (ω * t) + B * Real.sin (ω * t)) ^ 2
        = ω ^ 2 * (A ^ 2 + B ^ 2) * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) := by ring
      _ = ω ^ 2 * (A ^ 2 + B ^ 2) := by rw [Real.sin_sq_add_cos_sq, mul_one]
  · intro t
    refine ⟨sq_nonneg _, ?_⟩
    unfold jeansAcousticMode
    have htrig := Real.sin_sq_add_cos_sq (ω * t)
    have hcs : 0 ≤ (A * Real.sin (ω * t) - B * Real.cos (ω * t)) ^ 2 := sq_nonneg _
    nlinarith

/-- Neutral marginal mode at `k² = k_J²` (`ω² = 0`) solves `δ'' = 0`. -/
theorem jeansMarginalMode_solves_ode (δ₀ v₀ : ℝ) :
    (∀ t, HasDerivAt (jeansMarginalMode δ₀ v₀) v₀ t) ∧
    (∀ t, HasDerivAt (fun _ : ℝ => v₀) (0 : ℝ) t) := by
  refine ⟨fun t => ?_, fun t => hasDerivAt_const t v₀⟩
  have hlin : HasDerivAt (fun s : ℝ => v₀ * s) v₀ t := by
    simpa using (hasDerivAt_id t).const_mul v₀
  exact hlin.const_add δ₀

/-- Explicit extremal witnesses spanning all three Jeans regimes for any `G, ρ, c_s > 0`:
- `k = 0` (free-fall maximum instability `ω² = -4 π G ρ`, `γ² = 4 π G ρ`),
- `k = k_J / 2` (sub-Jeans compaction `γ² = 3 π G ρ > 0`),
- `k = k_J` (exact neutral marginal equilibrium `ω² = γ² = 0`),
- `k = 2 k_J` (super-Jeans acoustic stabilization `ω² = 12 π G ρ > 0`). -/
theorem jeans_extremal_witnesses {G ρ c_s : ℝ} (hG : 0 < G) (hρ : 0 < ρ) (hc : 0 < c_s) :
    let kJ := jeansWavenumber G ρ c_s
    (jeansDispersionSq c_s G ρ 0 = -(4 * Real.pi * G * ρ) ∧
      jeansGrowthRateSq c_s G ρ 0 = 4 * Real.pi * G * ρ ∧
      jeansDispersionSq c_s G ρ 0 < 0) ∧
    (jeansGrowthRateSq c_s G ρ (kJ / 2) = 3 * Real.pi * G * ρ ∧
      jeansDispersionSq c_s G ρ (kJ / 2) < 0) ∧
    (jeansDispersionSq c_s G ρ kJ = 0 ∧
      jeansGrowthRateSq c_s G ρ kJ = 0) ∧
    (jeansDispersionSq c_s G ρ (2 * kJ) = 12 * Real.pi * G * ρ ∧
      0 < jeansDispersionSq c_s G ρ (2 * kJ)) := by
  dsimp only
  have hkJsq : (jeansWavenumber G ρ c_s) ^ 2 = jeansWavenumberSq G ρ c_s :=
    jeansWavenumber_sq hG.le hρ.le
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc2 : c_s ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  have hprod : c_s ^ 2 * jeansWavenumberSq G ρ c_s = 4 * Real.pi * G * ρ := by
    unfold jeansWavenumberSq
    field_simp
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [jeansDispersionSq]
  · simp [jeansGrowthRateSq]
  · unfold jeansDispersionSq
    nlinarith [mul_pos (mul_pos hpi hG) hρ]
  · unfold jeansGrowthRateSq
    have hpow : c_s ^ 2 * (jeansWavenumber G ρ c_s / 2) ^ 2 =
        (1 / 4 : ℝ) * (c_s ^ 2 * (jeansWavenumber G ρ c_s) ^ 2) := by ring
    rw [hpow, hkJsq, hprod]
    ring
  · rw [jeansDispersionSq_eq_neg_growthRateSq]
    have hpow : c_s ^ 2 * (jeansWavenumber G ρ c_s / 2) ^ 2 =
        (1 / 4 : ℝ) * (c_s ^ 2 * (jeansWavenumber G ρ c_s) ^ 2) := by ring
    have hg : jeansGrowthRateSq c_s G ρ (jeansWavenumber G ρ c_s / 2) = 3 * Real.pi * G * ρ := by
      unfold jeansGrowthRateSq
      rw [hpow, hkJsq, hprod]
      ring
    rw [hg]
    nlinarith [mul_pos (mul_pos hpi hG) hρ]
  · unfold jeansDispersionSq
    rw [hkJsq, hprod, sub_self]
  · unfold jeansGrowthRateSq
    rw [hkJsq, hprod, sub_self]
  · unfold jeansDispersionSq
    have hpow : c_s ^ 2 * (2 * jeansWavenumber G ρ c_s) ^ 2 =
        4 * (c_s ^ 2 * (jeansWavenumber G ρ c_s) ^ 2) := by ring
    rw [hpow, hkJsq, hprod]
    ring
  · have heq : jeansDispersionSq c_s G ρ (2 * jeansWavenumber G ρ c_s) =
        12 * Real.pi * G * ρ := by
      unfold jeansDispersionSq
      have hpow : c_s ^ 2 * (2 * jeansWavenumber G ρ c_s) ^ 2 =
          4 * (c_s ^ 2 * (jeansWavenumber G ρ c_s) ^ 2) := by ring
      rw [hpow, hkJsq, hprod]
      ring
    rw [heq]
    positivity

/-! ## Section 4: Fluid-to-Horizon Compactness Ladder, Buchdahl `8/9`, Raychaudhuri Caustic & Incompressible Obstruction -/

/-! ### 4.1 Entropy-Compactness Identity & Horizon Saturation Ladder -/

/-- Schwarzschild radius `R_s = 2 G M / c²`. -/
def schwarzschildRadius (G M c : ℝ) : ℝ :=
  2 * G * M / c ^ 2

/-- Dimensionless gravitational compactness `C(M, R) = 2 G M / (R c²) = R_s / R`. -/
def compactness (G M R c : ℝ) : ℝ :=
  2 * G * M / (R * c ^ 2)

/-- Bekenstein universal entropy bound `S_Bek(R, M) = 2 π k_B R (M c²) / (ℏ c)`. -/
def bekensteinEntropy (k_B hbar c R M : ℝ) : ℝ :=
  2 * Real.pi * k_B * R * (M * c ^ 2) / (hbar * c)

/-- Bekenstein–Hawking holographic area entropy of a sphere of radius `R`:
`S_BH(R) = k_B A(R) / (4 l_P²) = k_B (4 π R²) / (4 ℏ G / c³)`. -/
def bekensteinHawkingSphereEntropy (k_B hbar G c R : ℝ) : ℝ :=
  k_B * (4 * Real.pi * R ^ 2) / (4 * (hbar * G / c ^ 3))

/-- Bekenstein–Hawking horizon entropy of a Schwarzschild black hole of mass `M`:
`S_BH(M) = S_BH_sphere(R_s) = 4 π k_B G M² / (ℏ c)`. -/
def bekensteinHawkingMassEntropy (k_B hbar G c M : ℝ) : ℝ :=
  bekensteinHawkingSphereEntropy k_B hbar G c (schwarzschildRadius G M c)

theorem compactness_eq_rs_div_R (G M R c : ℝ) :
    compactness G M R c = schwarzschildRadius G M c / R := by
  unfold compactness schwarzschildRadius
  ring

theorem bekensteinHawkingMassEntropy_eq
    {hbar G c : ℝ} (hhbar : hbar ≠ 0) (hG : G ≠ 0) (hc : c ≠ 0) (k_B M : ℝ) :
    bekensteinHawkingMassEntropy k_B hbar G c M =
      4 * Real.pi * k_B * G * M ^ 2 / (hbar * c) := by
  unfold bekensteinHawkingMassEntropy bekensteinHawkingSphereEntropy schwarzschildRadius
  field_simp
  ring

/-- **Exact Bekenstein-to-BH Compactness Ratio Theorem**:
`S_Bek(R, M) / S_BH(R) = C(M, R) = 2 G M / (R c²)`. -/
theorem bekenstein_div_bhSphere_eq_compactness
    {k_B hbar G c R : ℝ} (hkB : k_B ≠ 0) (hhbar : hbar ≠ 0)
    (hG : G ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0) (M : ℝ) :
    bekensteinEntropy k_B hbar c R M / bekensteinHawkingSphereEntropy k_B hbar G c R =
      compactness G M R c := by
  unfold bekensteinEntropy bekensteinHawkingSphereEntropy compactness
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp

/-- **Exact Three-Tier Entropy-Compactness Geometric Ladder**:
`S_BH(M) = C(M, R) · S_Bek(R, M) = C(M, R)² · S_BH(R)`. -/
theorem entropy_compactness_geometric_ladder
    {hbar G c R : ℝ} (hhbar : hbar ≠ 0) (hG : G ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0) (k_B M : ℝ) :
    bekensteinEntropy k_B hbar c R M =
      compactness G M R c * bekensteinHawkingSphereEntropy k_B hbar G c R ∧
    bekensteinHawkingMassEntropy k_B hbar G c M =
      compactness G M R c * bekensteinEntropy k_B hbar c R M ∧
    bekensteinHawkingMassEntropy k_B hbar G c M =
      compactness G M R c ^ 2 * bekensteinHawkingSphereEntropy k_B hbar G c R := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bekensteinEntropy bekensteinHawkingSphereEntropy compactness
    field_simp
  · rw [bekensteinHawkingMassEntropy_eq hhbar hG hc]
    unfold bekensteinEntropy compactness
    field_simp <;> ring
  · rw [bekensteinHawkingMassEntropy_eq hhbar hG hc]
    unfold bekensteinHawkingSphereEntropy compactness
    field_simp <;> ring

/-- **Two-Sided Horizon Saturation Pin**: for positive physical constants and `M, R > 0`,
`S_Bek ≤ S_BH(R) ↔ C(M, R) ≤ 1`, and on the sub-horizon regime `C(M, R) ≤ 1`,
`S_BH(M) ≤ S_Bek(R, M) ≤ S_BH(R)` with simultaneous equality iff `C(M, R) = 1` (`R = R_s`). -/
theorem horizon_entropy_ladder_pin
    {k_B hbar G c R M : ℝ}
    (hkB : 0 < k_B) (hhbar : 0 < hbar) (hG : 0 < G) (hc : 0 < c) (hR : 0 < R) (hM : 0 < M) :
    (bekensteinEntropy k_B hbar c R M ≤ bekensteinHawkingSphereEntropy k_B hbar G c R ↔
      compactness G M R c ≤ 1) ∧
    (bekensteinEntropy k_B hbar c R M = bekensteinHawkingSphereEntropy k_B hbar G c R ↔
      compactness G M R c = 1) ∧
    (compactness G M R c ≤ 1 →
      bekensteinHawkingMassEntropy k_B hbar G c M ≤ bekensteinEntropy k_B hbar c R M ∧
      bekensteinEntropy k_B hbar c R M ≤ bekensteinHawkingSphereEntropy k_B hbar G c R) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hS_pos : 0 < bekensteinHawkingSphereEntropy k_B hbar G c R := by
    unfold bekensteinHawkingSphereEntropy
    positivity
  have hBek_pos : 0 < bekensteinEntropy k_B hbar c R M := by
    unfold bekensteinEntropy
    positivity
  have hlad := entropy_compactness_geometric_ladder hhbar.ne' hG.ne' hc.ne' hR.ne' k_B M
  refine ⟨?_, ?_, ?_⟩
  · rw [hlad.1]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · rw [hlad.1]
    constructor
    · intro h
      have : (compactness G M R c - 1) * bekensteinHawkingSphereEntropy k_B hbar G c R = 0 := by
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hS_pos.ne')
    · intro h
      rw [h, one_mul]
  · intro hC
    rw [hlad.2.1, hlad.1]
    constructor
    · nlinarith [hlad.1]
    · nlinarith

/-! ### 4.2 Buchdahl `8/9` Isotropic Fluid Ceiling (FTC Proof & Uniform-Star Sharpness Witness) -/

/-- Exact Buchdahl isotropic perfect-fluid compactness ceiling `8 / 9`. -/
def buchdahlCeiling : ℝ := 8 / 9

/-- Buchdahl central lapse upper bound `(3/2) √(1 - C) - 1/2`. -/
def buchdahlCentralLapseBound (C : ℝ) : ℝ :=
  (3 / 2 : ℝ) * Real.sqrt (1 - C) - 1 / 2

/-- Interior Schwarzschild uniform-density metric lapse profile
`ζ_unif(r) = (3/2) √(1 - C) - (1/2) √(1 - C (r / R)²)` (the exact extremal Buchdahl star). -/
def uniformStarLapse (C R r : ℝ) : ℝ :=
  (3 / 2 : ℝ) * Real.sqrt (1 - C) - (1 / 2 : ℝ) * Real.sqrt (1 - C * (r / R) ^ 2)

/-- Exact interior Schwarzschild central pressure-to-energy-density ratio
`p_c / (ρ₀ c²) = (1 - √(1 - C)) / (3 √(1 - C) - 1)`. -/
def uniformStarCentralPressureRatio (C : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - C)) / (3 * Real.sqrt (1 - C) - 1)

/-- Sharp algebraic equivalence for the Buchdahl central lapse bound (`C ≤ 1`):
- `buchdahlCentralLapseBound C > 0 ↔ C < 8/9`,
- `buchdahlCentralLapseBound C ≥ 0 ↔ C ≤ 8/9`,
- `buchdahlCentralLapseBound C = 0 ↔ C = 8/9`. -/
theorem buchdahlCentralLapseBound_iff {C : ℝ} (hC : C ≤ 1) :
    (0 < buchdahlCentralLapseBound C ↔ C < buchdahlCeiling) ∧
    (0 ≤ buchdahlCentralLapseBound C ↔ C ≤ buchdahlCeiling) ∧
    (buchdahlCentralLapseBound C = 0 ↔ C = buchdahlCeiling) := by
  have h1C : 0 ≤ 1 - C := sub_nonneg.mpr hC
  have hsq : Real.sqrt (1 - C) ^ 2 = 1 - C := Real.sq_sqrt h1C
  have hrt : 0 ≤ Real.sqrt (1 - C) := Real.sqrt_nonneg _
  unfold buchdahlCentralLapseBound buchdahlCeiling
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have hgt : (1 / 3 : ℝ) < Real.sqrt (1 - C) := by linarith
      have hsq_gt : (1 / 9 : ℝ) < 1 - C := by nlinarith
      linarith
    · intro h
      have hsq_gt : (1 / 9 : ℝ) < Real.sqrt (1 - C) ^ 2 := by linarith
      have hgt : (1 / 3 : ℝ) < Real.sqrt (1 - C) := by nlinarith
      linarith
  · constructor
    · intro h
      have hge : (1 / 3 : ℝ) ≤ Real.sqrt (1 - C) := by linarith
      have hsq_ge : (1 / 9 : ℝ) ≤ 1 - C := by nlinarith
      linarith
    · intro h
      have hsq_ge : (1 / 9 : ℝ) ≤ Real.sqrt (1 - C) ^ 2 := by linarith
      have hge : (1 / 3 : ℝ) ≤ Real.sqrt (1 - C) := by nlinarith
      linarith
  · constructor
    · intro h
      have heq : Real.sqrt (1 - C) = 1 / 3 := by linarith
      have h1 : 1 - C = 1 / 9 := by nlinarith
      linarith
    · intro h
      rw [h]
      have h9 : (1 : ℝ) - 8 / 9 = (1 / 3 : ℝ) ^ 2 := by norm_num
      rw [h9, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      ring

/-- Sharp two-sided Buchdahl surface gravitational redshift pin:
for `0 ≤ C < 8/9`, `1 ≤ (√(1 - C))⁻¹ < 3` (surface redshift `0 ≤ z < 2`),
and at the Buchdahl limit `C = 8/9`, `(√(1 - 8/9))⁻¹ = 3` (`z = 2`). -/
theorem buchdahl_surface_redshift_pin {C : ℝ} (hC0 : 0 ≤ C) (hC : C < buchdahlCeiling) :
    1 ≤ (Real.sqrt (1 - C))⁻¹ ∧ (Real.sqrt (1 - C))⁻¹ < 3 ∧
    (Real.sqrt (1 - buchdahlCeiling))⁻¹ = 3 := by
  have h1C : 1 / 9 < 1 - C := by unfold buchdahlCeiling at hC; linarith
  have hrt_gt : (1 / 3 : ℝ) < Real.sqrt (1 - C) := by
    have hsq : Real.sqrt (1 - C) ^ 2 = 1 - C := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (1 - C)]
  have hrt_le : Real.sqrt (1 - C) ≤ 1 := by
    have hsq : Real.sqrt (1 - C) ^ 2 = 1 - C := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (1 - C)]
  have hrt_pos : 0 < Real.sqrt (1 - C) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [le_inv_comm₀ (by norm_num) hrt_pos]
    simpa using hrt_le
  · rw [inv_lt_comm₀ hrt_pos (by norm_num)]
    linarith
  · unfold buchdahlCeiling
    have h9 : (1 : ℝ) - 8 / 9 = (1 / 3 : ℝ) ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num

/-- Auxiliary positivity lemma for `1 - C (r / R)²` on `[0, R]` when `0 ≤ C < 1`. -/
private lemma one_sub_compactness_sq_pos {C R r : ℝ}
    (hR : 0 < R) (hC0 : 0 ≤ C) (hC1 : C < 1) (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    0 < 1 - C * (r / R) ^ 2 := by
  have hdiv : r / R ≤ 1 := (div_le_one hR).mpr hrR
  have hdiv0 : 0 ≤ r / R := div_nonneg hr0 hR.le
  have hsq : (r / R) ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- Derivative of the uniform-density interior Schwarzschild lapse profile `uniformStarLapse C R`
equals the exact Buchdahl extremal integrand `(C / (2 R²)) r / √(1 - C (r / R)²)`. -/
theorem uniformStarLapse_hasDerivAt {C R r : ℝ}
    (hR : 0 < R) (hC0 : 0 ≤ C) (hC1 : C < 1) (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    HasDerivAt (uniformStarLapse C R)
      ((C / (2 * R ^ 2)) * r / Real.sqrt (1 - C * (r / R) ^ 2)) r := by
  have hpos := one_sub_compactness_sq_pos hR hC0 hC1 hr0 hrR
  have hinner : HasDerivAt (fun s : ℝ => 1 - C * (s / R) ^ 2)
      (-(2 * C * r / R ^ 2)) r := by
    have hdiv : HasDerivAt (fun s : ℝ => s / R) (1 / R) r := by
      simpa using (hasDerivAt_id r).div_const R
    have hsq : HasDerivAt (fun s : ℝ => (s / R) ^ 2) (2 * (r / R) ^ 1 * (1 / R)) r :=
      hdiv.pow 2
    have hmul := hsq.const_mul C
    convert (hasDerivAt_const r (1 : ℝ)).sub hmul using 1
    field_simp
    ring
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (1 - C * (s / R) ^ 2))
      ((1 / (2 * Real.sqrt (1 - C * (r / R) ^ 2))) * (-(2 * C * r / R ^ 2))) r :=
    (Real.hasDerivAt_sqrt hpos.ne').comp r hinner
  have hfull : HasDerivAt (uniformStarLapse C R)
      (0 - (1 / 2 : ℝ) * ((1 / (2 * Real.sqrt (1 - C * (r / R) ^ 2))) * (-(2 * C * r / R ^ 2)))) r :=
    (hasDerivAt_const r ((3 / 2 : ℝ) * Real.sqrt (1 - C))).sub
      (hsqrt.const_mul (1 / 2 : ℝ))
  exact hfull.congr_deriv (by
    have hrt_ne : Real.sqrt (1 - C * (r / R) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp <;> ring)

/-- **Buchdahl (1959) Isotropic Fluid Ceiling Theorem (FTC Proof)**:
Let a static spherically symmetric isotropic fluid sphere of radius `R > 0` and
sub-horizon compactness `0 ≤ C < 1` have metric lapse `ζ` satisfying the surface
junction `ζ(R) = √(1 - C)` and Buchdahl's density-monotonicity inequality
`(C / (2 R²)) r / √(1 - C (r / R)²) ≤ ζ'(r)` on `[0, R]`. Then:
1. Central lapse upper bound: `ζ(0) ≤ (3/2) √(1 - C) - 1/2`;
2. Finite central pressure (`0 < ζ(0)`) forces strict Buchdahl ceiling `C < 8/9`;
3. Nonnegative central lapse (`0 ≤ ζ(0)`) forces closed Buchdahl ceiling `C ≤ 8/9`. -/
theorem buchdahl_isotropic_fluid_ceiling
    {ζ ζ' : ℝ → ℝ} {C R : ℝ} (hR : 0 < R) (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hderiv : ∀ r ∈ Icc (0 : ℝ) R, HasDerivAt ζ (ζ' r) r)
    (hcont' : ContinuousOn ζ' (Icc (0 : ℝ) R))
    (hsurf : ζ R = Real.sqrt (1 - C))
    (hmono : ∀ r ∈ Icc (0 : ℝ) R,
      (C / (2 * R ^ 2)) * r / Real.sqrt (1 - C * (r / R) ^ 2) ≤ ζ' r) :
    ζ 0 ≤ buchdahlCentralLapseBound C ∧
    (0 < ζ 0 → C < buchdahlCeiling) ∧
    (0 ≤ ζ 0 → C ≤ buchdahlCeiling) := by
  let g := fun r => (C / (2 * R ^ 2)) * r / Real.sqrt (1 - C * (r / R) ^ 2)
  have hcont_g : ContinuousOn g (Icc (0 : ℝ) R) := by
    have hnum : ContinuousOn (fun r : ℝ => (C / (2 * R ^ 2)) * r) (Icc 0 R) :=
      continuousOn_const.mul continuousOn_id
    have hrad : ContinuousOn (fun r : ℝ => 1 - C * (r / R) ^ 2) (Icc 0 R) :=
      continuousOn_const.sub (continuousOn_const.mul ((continuousOn_id.div_const R).pow 2))
    have hden : ContinuousOn (fun r : ℝ => Real.sqrt (1 - C * (r / R) ^ 2)) (Icc 0 R) :=
      hrad.sqrt
    exact hnum.div hden fun r hr =>
      (Real.sqrt_pos.mpr (one_sub_compactness_sq_pos hR hC0 hC1 hr.1 hr.2)).ne'
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 R :=
    (show ContinuousOn g (uIcc 0 R) by rwa [uIcc_of_le hR.le]).intervalIntegrable
  have hζ'_int : IntervalIntegrable ζ' MeasureTheory.volume 0 R :=
    (show ContinuousOn ζ' (uIcc 0 R) by rwa [uIcc_of_le hR.le]).intervalIntegrable
  have hftc_g : ∫ r in (0 : ℝ)..R, g r =
      uniformStarLapse C R R - uniformStarLapse C R 0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := uniformStarLapse C R)
      (fun r hr => by
        rw [uIcc_of_le hR.le] at hr
        exact uniformStarLapse_hasDerivAt hR hC0 hC1 hr.1 hr.2)
      hg_int
  have hftc_ζ : ∫ r in (0 : ℝ)..R, ζ' r = ζ R - ζ 0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := ζ)
      (fun r hr => by
        rw [uIcc_of_le hR.le] at hr
        exact hderiv r hr)
      hζ'_int
  have hint_le : ∫ r in (0 : ℝ)..R, g r ≤ ∫ r in (0 : ℝ)..R, ζ' r :=
    intervalIntegral.integral_mono_on hR.le hg_int hζ'_int hmono
  rw [hftc_g, hftc_ζ, hsurf] at hint_le
  have huR : uniformStarLapse C R R = Real.sqrt (1 - C) := by
    unfold uniformStarLapse
    rw [div_self hR.ne', one_pow, mul_one]
    ring
  have hu0 : uniformStarLapse C R 0 = buchdahlCentralLapseBound C := by
    unfold uniformStarLapse buchdahlCentralLapseBound
    simp
  rw [huR, hu0] at hint_le
  have hζ0 : ζ 0 ≤ buchdahlCentralLapseBound C := by linarith
  have hiff := buchdahlCentralLapseBound_iff hC1.le
  refine ⟨hζ0, fun hpos => hiff.1.mp (lt_of_lt_of_le hpos hζ0),
    fun hnn => hiff.2.1.mp (le_trans hnn hζ0)⟩

/-- **Exact Sharpness Witness for Buchdahl's `8/9` Ceiling**:
the uniform-density interior Schwarzschild star `uniformStarLapse C R` saturates
Buchdahl's differential inequality identically, satisfies `ζ(R) = √(1 - C)`,
attains `ζ(0) = buchdahlCentralLapseBound C` with `ζ(0) > 0` and finite central
pressure for every `0 ≤ C < 8/9`, and hits `ζ(0) = 0` at `C = 8/9`. -/
theorem buchdahl_uniform_star_sharp_witness {C R : ℝ}
    (hR : 0 < R) (hC0 : 0 ≤ C) (hC1 : C < 1) :
    uniformStarLapse C R R = Real.sqrt (1 - C) ∧
    uniformStarLapse C R 0 = buchdahlCentralLapseBound C ∧
    (∀ r ∈ Icc (0 : ℝ) R, HasDerivAt (uniformStarLapse C R)
      ((C / (2 * R ^ 2)) * r / Real.sqrt (1 - C * (r / R) ^ 2)) r) ∧
    (C < buchdahlCeiling → 0 < uniformStarLapse C R 0 ∧ 0 ≤ uniformStarCentralPressureRatio C) ∧
    uniformStarLapse buchdahlCeiling R 0 = 0 := by
  refine ⟨?_, ?_, fun r hr => uniformStarLapse_hasDerivAt hR hC0 hC1 hr.1 hr.2, ?_, ?_⟩
  · unfold uniformStarLapse
    rw [div_self hR.ne', one_pow, mul_one]
    ring
  · unfold uniformStarLapse buchdahlCentralLapseBound
    simp
  · intro hCb
    have hpos : 0 < buchdahlCentralLapseBound C :=
      (buchdahlCentralLapseBound_iff hC1.le).1.mpr hCb
    have hnum : 0 ≤ 1 - Real.sqrt (1 - C) := by
      have hsq : Real.sqrt (1 - C) ^ 2 = 1 - C := Real.sq_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg (1 - C)]
    have hden : 0 < 3 * Real.sqrt (1 - C) - 1 := by
      unfold buchdahlCentralLapseBound at hpos
      linarith
    refine ⟨?_, div_nonneg hnum hden.le⟩
    simpa [uniformStarLapse, buchdahlCentralLapseBound] using hpos
  · have hzero : buchdahlCentralLapseBound buchdahlCeiling = 0 :=
      (buchdahlCentralLapseBound_iff (by unfold buchdahlCeiling; norm_num)).2.2.mpr rfl
    simpa [uniformStarLapse, buchdahlCentralLapseBound] using hzero

/-- **Buchdahl Fluid-to-Horizon Entropy Gap Theorem**:
any Buchdahl-bounded isotropic fluid star (`C(M, R) ≤ 8/9`) obeys
`S_Bek(R, M) / S_BH(R) ≤ 8/9 < 1` and maintains a strict horizon entropy gap
`S_BH(R) - S_Bek(R, M) ≥ (1/9) S_BH(R)` (attained identically at `C = 8/9`). -/
theorem buchdahl_horizon_entropy_gap
    {k_B hbar G c R M : ℝ}
    (hkB : 0 < k_B) (hhbar : 0 < hbar) (hG : 0 < G) (hc : 0 < c) (hR : 0 < R)
    (hBuch : compactness G M R c ≤ buchdahlCeiling) :
    bekensteinEntropy k_B hbar c R M ≤
      (8 / 9 : ℝ) * bekensteinHawkingSphereEntropy k_B hbar G c R ∧
    (1 / 9 : ℝ) * bekensteinHawkingSphereEntropy k_B hbar G c R ≤
      bekensteinHawkingSphereEntropy k_B hbar G c R - bekensteinEntropy k_B hbar c R M := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hS_pos : 0 < bekensteinHawkingSphereEntropy k_B hbar G c R := by
    unfold bekensteinHawkingSphereEntropy
    positivity
  have hlad := (entropy_compactness_geometric_ladder hhbar.ne' hG.ne' hc.ne' hR.ne' k_B M).1
  rw [hlad]
  unfold buchdahlCeiling at hBuch
  constructor <;> nlinarith

/-! ### 4.3 Raychaudhuri Caustic Time Upper Bound `τ_* ≤ (d - 1) / |θ₀|` & Exact Blow-Up Witness -/

/-- Raychaudhuri focusing caustic upper bound `(d - 1) / |θ₀|` in `d`-dimensional spacetime. -/
def raychaudhuriCausticBound (d : ℕ) (θ₀ : ℝ) : ℝ :=
  ((d : ℝ) - 1) / |θ₀|

/-- Exact shear-free, irrotational, vacuum Raychaudhuri extremal solution
`θ_ext(τ) = θ₀ / (1 + θ₀ τ / (d - 1))`. -/
def raychaudhuriExtremal (d : ℕ) (θ₀ τ : ℝ) : ℝ :=
  θ₀ / (1 + θ₀ * τ / ((d : ℝ) - 1))

/-- **Raychaudhuri Caustic Time Upper Bound & Pointwise Riccati Envelope**:
For spacetime dimension `d ≥ 2`, let `θ` be any smooth focusing expansion on
`[0, τ_*]` (`τ_* ≥ 0`) with `θ(0) < 0` obeying the Raychaudhuri differential
inequality `θ'(τ) ≤ -θ(τ)² / (d - 1)`. Then:
1. `θ(τ) ≤ θ(0) < 0` for all `τ ∈ [0, τ_*]` (monotone focusing);
2. Reciprocal lower bound `1 / θ(0) + τ / (d - 1) ≤ 1 / θ(τ)`;
3. **Sharp caustic time upper bound**: `τ_* < (d - 1) / |θ(0)|` (hence `τ_* ≤ (d - 1) / |θ(0)|`);
4. **Pointwise Riccati envelope**: `θ(τ) ≤ θ₀ / (1 + θ₀ τ / (d - 1))` on `[0, τ_*]`. -/
theorem raychaudhuri_caustic_time_bound
    {d : ℕ} (hd : 2 ≤ d) {θ θ' : ℝ → ℝ} {τs : ℝ} (hτ : 0 ≤ τs)
    (hθ0 : θ 0 < 0)
    (hderiv : ∀ τ ∈ Icc (0 : ℝ) τs, HasDerivAt θ (θ' τ) τ)
    (hfocus : ∀ τ ∈ Icc (0 : ℝ) τs, θ' τ ≤ -((θ τ) ^ 2) / ((d : ℝ) - 1)) :
    (∀ τ ∈ Icc (0 : ℝ) τs, θ τ ≤ θ 0 ∧ θ τ < 0) ∧
    (∀ τ ∈ Icc (0 : ℝ) τs, 1 / θ 0 + τ / ((d : ℝ) - 1) ≤ 1 / θ τ) ∧
    τs < raychaudhuriCausticBound d (θ 0) ∧
    τs ≤ raychaudhuriCausticBound d (θ 0) ∧
    (∀ τ ∈ Icc (0 : ℝ) τs, θ τ ≤ raychaudhuriExtremal d (θ 0) τ) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := hd1.ne'
  have hθ0_ne : θ 0 ≠ 0 := hθ0.ne
  -- Step 1: θ is antitone on [0, τs], so θ τ ≤ θ 0 < 0 everywhere
  have hanti : AntitoneOn θ (Icc (0 : ℝ) τs) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 τs)
      (fun τ hmem => (hderiv τ hmem).continuousAt.continuousWithinAt)
      (fun τ hmem => (hderiv τ (interior_subset hmem)).differentiableAt.differentiableWithinAt)
    intro τ hmem
    have hIcc : τ ∈ Icc (0 : ℝ) τs := interior_subset hmem
    rw [(hderiv τ hIcc).deriv]
    have hsq : 0 ≤ (θ τ) ^ 2 / ((d : ℝ) - 1) := div_nonneg (sq_nonneg _) hd1.le
    have hf := hfocus τ hIcc
    linarith
  have hθ_neg : ∀ τ ∈ Icc (0 : ℝ) τs, θ τ ≤ θ 0 ∧ θ τ < 0 := by
    intro τ hmem
    have hle : θ τ ≤ θ 0 := hanti (left_mem_Icc.mpr hτ) hmem hmem.1
    exact ⟨hle, lt_of_le_of_lt hle hθ0⟩
  -- Step 2: g(τ) = 1 / θ(τ) - τ / (d - 1) is monotone on [0, τs]
  let g := fun τ => 1 / θ τ - τ / ((d : ℝ) - 1)
  have hg : ∀ τ ∈ Icc (0 : ℝ) τs,
      HasDerivAt g (-(θ' τ) / (θ τ) ^ 2 - 1 / ((d : ℝ) - 1)) τ := by
    intro τ hmem
    have hne : θ τ ≠ 0 := (hθ_neg τ hmem).2.ne
    have hinv : HasDerivAt (fun s => 1 / θ s) (-(θ' τ) / (θ τ) ^ 2) τ := by
      have h : HasDerivAt (fun s => 1 / θ s) ((0 * θ τ - 1 * θ' τ) / (θ τ) ^ 2) τ :=
        (hasDerivAt_const τ (1 : ℝ)).div (hderiv τ hmem) hne
      exact h.congr_deriv (by ring)
    have hlin : HasDerivAt (fun s => s / ((d : ℝ) - 1)) (1 / ((d : ℝ) - 1)) τ := by
      simpa using (hasDerivAt_id τ).div_const ((d : ℝ) - 1)
    exact hinv.sub hlin
  have hmono : MonotoneOn g (Icc (0 : ℝ) τs) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 τs)
      (fun τ hmem => (hg τ hmem).continuousAt.continuousWithinAt)
      (fun τ hmem => (hg τ (interior_subset hmem)).differentiableAt.differentiableWithinAt)
    intro τ hmem
    have hIcc : τ ∈ Icc (0 : ℝ) τs := interior_subset hmem
    rw [(hg τ hIcc).deriv]
    have hsq_pos : 0 < (θ τ) ^ 2 := sq_pos_of_ne_zero (hθ_neg τ hIcc).2.ne
    have hf := hfocus τ hIcc
    have hdiv : 1 / ((d : ℝ) - 1) ≤ -(θ' τ) / (θ τ) ^ 2 := by
      rw [div_le_div_iff₀ hd1 hsq_pos]
      have hmul : (θ τ) ^ 2 ≤ -(θ' τ) * ((d : ℝ) - 1) := by
        have := (le_div_iff₀ hd1).mp (show (θ τ) ^ 2 / ((d : ℝ) - 1) ≤ -(θ' τ) by linarith)
        linarith
      linarith
    linarith
  have hrecip : ∀ τ ∈ Icc (0 : ℝ) τs, 1 / θ 0 + τ / ((d : ℝ) - 1) ≤ 1 / θ τ := by
    intro τ hmem
    have hle := hmono (left_mem_Icc.mpr hτ) hmem hmem.1
    change 1 / θ 0 - 0 / ((d : ℝ) - 1) ≤ 1 / θ τ - τ / ((d : ℝ) - 1) at hle
    simp only [zero_div, sub_zero] at hle
    linarith
  -- Step 3: Strict caustic bound τs < (d - 1) / |θ 0|
  have habs : |θ 0| = -(θ 0) := abs_of_neg hθ0
  have hlt : τs < raychaudhuriCausticBound d (θ 0) := by
    have hr := hrecip τs (right_mem_Icc.mpr hτ)
    have hneg : 1 / θ τs < 0 := div_neg_of_pos_of_neg one_pos (hθ_neg τs (right_mem_Icc.mpr hτ)).2
    have hsum_neg : 1 / θ 0 + τs / ((d : ℝ) - 1) < 0 := lt_of_le_of_lt hr hneg
    unfold raychaudhuriCausticBound
    rw [habs, lt_div_iff₀ (show 0 < -(θ 0) by linarith)]
    have h1 : τs / ((d : ℝ) - 1) < -(1 / θ 0) := by linarith
    have h2 : -(1 / θ 0) = 1 / (-(θ 0)) := (div_neg 1 (θ 0)).symm
    rw [h2, div_lt_div_iff₀ hd1 (show 0 < -(θ 0) by linarith)] at h1
    linarith
  -- Step 4: Pointwise Riccati envelope θ τ ≤ θ₀ / (1 + θ₀ τ / (d - 1))
  have henv : ∀ τ ∈ Icc (0 : ℝ) τs, θ τ ≤ raychaudhuriExtremal d (θ 0) τ := by
    intro τ hmem
    have hr := hrecip τ hmem
    have hθτ_neg : θ τ < 0 := (hθ_neg τ hmem).2
    have hneg_inv : 1 / θ τ < 0 := div_neg_of_pos_of_neg one_pos hθτ_neg
    have hdenom_pos : 0 < 1 + θ 0 * τ / ((d : ℝ) - 1) := by
      have h1 : 1 / θ 0 + τ / ((d : ℝ) - 1) < 0 := lt_of_le_of_lt hr hneg_inv
      have hmul : θ 0 * (1 / θ 0 + τ / ((d : ℝ) - 1)) > 0 :=
        mul_pos_of_neg_of_neg hθ0 h1
      have heq : θ 0 * (1 / θ 0 + τ / ((d : ℝ) - 1)) = 1 + θ 0 * τ / ((d : ℝ) - 1) := by
        field_simp <;> ring
      linarith
    unfold raychaudhuriExtremal
    rw [le_div_iff₀ hdenom_pos]
    have hmul : θ τ * (1 / θ τ) ≤ θ τ * (1 / θ 0 + τ / ((d : ℝ) - 1)) :=
      mul_le_mul_of_nonpos_left hr hθτ_neg.le
    rw [mul_one_div_cancel hθτ_neg.ne] at hmul
    have hmul2 : θ 0 * (θ τ * (1 / θ 0 + τ / ((d : ℝ) - 1))) ≤ θ 0 * 1 :=
      mul_le_mul_of_nonpos_left hmul hθ0.le
    have hsimp : θ 0 * (θ τ * (1 / θ 0 + τ / ((d : ℝ) - 1))) =
        θ τ * (1 + θ 0 * τ / ((d : ℝ) - 1)) := by
      field_simp <;> ring
    linarith
  exact ⟨hθ_neg, hrecip, hlt, hlt.le, henv⟩

/-- **3+1D Viscous-Shear Raychaudhuri Focusing Corollary** (`d = 4`, `d - 1 = 3`):
if an irrotational 3D fluid congruence obeys the full Raychaudhuri equation
`θ'(τ) = -θ(τ)² / 3 - 2 σ(τ)² - R_{ab} u^a u^b(τ)` with viscous-shear
`2 σ² ≥ 0` and Strong Energy Condition `R_{ab} u^a u^b ≥ 0`, then any smooth
interval `[0, τ_*]` starting at `θ(0) < 0` satisfies `τ_* < 3 / |θ(0)|`. -/
theorem raychaudhuri_viscous_3plus1_caustic_bound
    {θ θ' twoSigmaSq ricci : ℝ → ℝ} {τs : ℝ} (hτ : 0 ≤ τs) (hθ0 : θ 0 < 0)
    (hderiv : ∀ τ ∈ Icc (0 : ℝ) τs, HasDerivAt θ (θ' τ) τ)
    (hray : ∀ τ ∈ Icc (0 : ℝ) τs,
      θ' τ = -((θ τ) ^ 2) / 3 - twoSigmaSq τ - ricci τ)
    (hshear : ∀ τ ∈ Icc (0 : ℝ) τs, 0 ≤ twoSigmaSq τ)
    (hsec : ∀ τ ∈ Icc (0 : ℝ) τs, 0 ≤ ricci τ) :
    τs < 3 / |θ 0| ∧ τs ≤ 3 / |θ 0| := by
  have hfocus : ∀ τ ∈ Icc (0 : ℝ) τs, θ' τ ≤ -((θ τ) ^ 2) / ((4 : ℕ) - 1 : ℝ) := by
    intro τ hmem
    have h1 := hray τ hmem
    have h2 := hshear τ hmem
    have h3 := hsec τ hmem
    norm_num
    linarith
  have hres := raychaudhuri_caustic_time_bound (d := 4) (by norm_num) hτ hθ0 hderiv hfocus
  unfold raychaudhuriCausticBound at hres
  norm_num at hres
  exact ⟨hres.2.2.1, hres.2.2.2.1⟩

/-- **Exact Sharpness Witness for the Raychaudhuri Caustic Bound**:
for every `d ≥ 2` and `θ₀ < 0`, `raychaudhuriExtremal d θ₀` solves
`θ'(τ) = -θ(τ)² / (d - 1)` identically on `[0, (d - 1) / |θ₀|)` with
`θ(0) = θ₀ < 0`, stays strictly negative throughout `[0, (d - 1) / |θ₀|)`,
and diverges to `-∞` as `τ → ((d - 1) / |θ₀|)⁻`. -/
theorem raychaudhuri_caustic_bound_sharp_witness
    {d : ℕ} (hd : 2 ≤ d) {θ₀ : ℝ} (hθ0 : θ₀ < 0) :
    let τ_c := raychaudhuriCausticBound d θ₀
    raychaudhuriExtremal d θ₀ 0 = θ₀ ∧
    (∀ τ ∈ Ico (0 : ℝ) τ_c,
      raychaudhuriExtremal d θ₀ τ < 0 ∧
      HasDerivAt (raychaudhuriExtremal d θ₀)
        (-((raychaudhuriExtremal d θ₀ τ) ^ 2) / ((d : ℝ) - 1)) τ) ∧
    Tendsto (raychaudhuriExtremal d θ₀) (nhdsWithin τ_c (Iio τ_c)) atBot := by
  dsimp only
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := hd1.ne'
  have hθ0_ne : θ₀ ≠ 0 := hθ0.ne
  have habs : |θ₀| = -θ₀ := abs_of_neg hθ0
  have hdenom_pos : ∀ τ, τ < raychaudhuriCausticBound d θ₀ →
      0 < 1 + θ₀ * τ / ((d : ℝ) - 1) := by
    intro τ hτ
    unfold raychaudhuriCausticBound at hτ
    rw [habs, lt_div_iff₀ (show 0 < -θ₀ by linarith)] at hτ
    have hmul : -θ₀ * τ < (d : ℝ) - 1 := by linarith
    have hdiv : -(θ₀ * τ) / ((d : ℝ) - 1) < 1 := (div_lt_one hd1).mpr (by linarith)
    rw [neg_div] at hdiv
    linarith
  refine ⟨by simp [raychaudhuriExtremal], ?_, ?_⟩
  · intro τ hτ
    have hden := hdenom_pos τ hτ.2
    have hden_ne : 1 + θ₀ * τ / ((d : ℝ) - 1) ≠ 0 := hden.ne'
    refine ⟨div_neg_of_neg_of_pos hθ0 hden, ?_⟩
    have hlin : HasDerivAt (fun s : ℝ => 1 + θ₀ * s / ((d : ℝ) - 1))
        (θ₀ / ((d : ℝ) - 1)) τ := by
      have h1 : HasDerivAt (fun s : ℝ => θ₀ * s / ((d : ℝ) - 1)) (θ₀ / ((d : ℝ) - 1)) τ := by
        have hmul : HasDerivAt (fun s : ℝ => θ₀ * s) θ₀ τ := by
          simpa using (hasDerivAt_id τ).const_mul θ₀
        exact hmul.div_const ((d : ℝ) - 1)
      exact h1.const_add 1
    have hq : HasDerivAt (raychaudhuriExtremal d θ₀)
        ((0 * (1 + θ₀ * τ / ((d : ℝ) - 1)) - θ₀ * (θ₀ / ((d : ℝ) - 1))) /
          (1 + θ₀ * τ / ((d : ℝ) - 1)) ^ 2) τ :=
      (hasDerivAt_const τ θ₀).div hlin hden_ne
    exact hq.congr_deriv (by
      unfold raychaudhuriExtremal
      field_simp <;> ring)
  · -- Prove Tendsto to atBot as τ → τ_c⁻
    rw [Filter.tendsto_atBot]
    intro B
    -- Denominator D(τ) = (-θ₀ / (d - 1)) * (τ_c - τ) → 0⁺ as τ → τ_c⁻
    let c := (-θ₀) / ((d : ℝ) - 1)
    have hc_pos : 0 < c := div_pos (by linarith) hd1
    let M := max (-B) 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    let δ := (-θ₀) / (c * M)
    have hδ_pos : 0 < δ := div_pos (by linarith) (mul_pos hc_pos hM_pos)
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (raychaudhuriCausticBound d θ₀) hδ_pos)] with τ hτ
    have hden := hdenom_pos τ hτ.2
    have hden_eq : 1 + θ₀ * τ / ((d : ℝ) - 1) = c * (raychaudhuriCausticBound d θ₀ - τ) := by
      unfold raychaudhuriCausticBound c
      rw [habs]
      field_simp <;> ring
    have hgap : raychaudhuriCausticBound d θ₀ - τ < δ := by linarith [hτ.1]
    have hden_lt : 1 + θ₀ * τ / ((d : ℝ) - 1) < (-θ₀) / M := by
      rw [hden_eq]
      calc
        c * (raychaudhuriCausticBound d θ₀ - τ) < c * δ :=
          mul_lt_mul_of_pos_left hgap hc_pos
        _ = (-θ₀) / M := by
          dsimp [δ]
          field_simp
    unfold raychaudhuriExtremal
    have hle_negM : θ₀ / (1 + θ₀ * τ / ((d : ℝ) - 1)) ≤ -M := by
      rw [div_le_iff₀ hden]
      have h1 : M * (1 + θ₀ * τ / ((d : ℝ) - 1)) < -θ₀ := by
        exact (lt_div_iff₀' hM_pos).mp hden_lt
      linarith
    have hBM : -M ≤ B := by
      have : -B ≤ M := le_max_left _ _
      linarith
    exact le_trans hle_negM hBM

/-! ### 4.4 Incompressible (`θ = 0`) Obstruction Theorems -/

/-- Pointwise incompressible density preservation: `θ = 0` forces `ρ̇ = 0`. -/
theorem incompressible_density_preservation_pointwise {rhoDot rho : ℝ}
    (hcont : SatisfiesContinuity rhoDot rho 0) :
    rhoDot = 0 := by
  have h := (continuity_rhoDot_eq rhoDot rho 0).mp hcont
  simpa using h

/-- Local density compaction (`ρ̇ > 0` at `ρ > 0`) strictly requires compressibility (`θ < 0`). -/
theorem local_compaction_requires_compressibility {rhoDot rho theta : ℝ}
    (hρ : 0 < rho) (hcont : SatisfiesContinuity rhoDot rho theta) (hcomp : 0 < rhoDot) :
    theta < 0 ∧ theta ≠ 0 := by
  have hlt := (continuity_sign_trichotomy hρ hcont).1.mp hcomp
  exact ⟨hlt, hlt.ne⟩

/-- Temporal Lagrangian obstruction: along any incompressible trajectory (`θ ≡ 0` on `[0, T]`),
density is identically constant `ρ(t) = ρ(0)`. -/
theorem incompressible_lagrangian_density_const
    {ρ θ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt ρ (-(ρ t * θ t)) t)
    (hinc : ∀ t ∈ Icc (0 : ℝ) T, θ t = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, ρ t = ρ 0 := by
  have hzero : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt ρ 0 t := by
    intro t ht
    simpa [hinc t ht] using hderiv t ht
  have hmono : MonotoneOn ρ (Icc (0 : ℝ) T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun t ht => (hzero t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hzero t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hzero t (interior_subset ht)).deriv])
  have hanti : AntitoneOn ρ (Icc (0 : ℝ) T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht => (hzero t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hzero t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hzero t (interior_subset ht)).deriv])
  intro t ht
  exact le_antisymm
    (hanti (left_mem_Icc.mpr hT) ht ht.1)
    (hmono (left_mem_Icc.mpr hT) ht ht.1)

/-- Material parcel volume obstruction: a fluid parcel obeying Reynolds volume
transport `V'(t) = θ(t) V(t)` under `θ ≡ 0` preserves volume identically (`V(t) = V(0)`)
and cannot undergo local volume compaction. -/
theorem incompressible_parcel_volume_const
    {V θ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt V (θ t * V t) t)
    (hinc : ∀ t ∈ Icc (0 : ℝ) T, θ t = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, V t = V 0 := by
  have hzero : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt V 0 t := by
    intro t ht
    simpa [hinc t ht] using hderiv t ht
  have hmono : MonotoneOn V (Icc (0 : ℝ) T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun t ht => (hzero t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hzero t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hzero t (interior_subset ht)).deriv])
  have hanti : AntitoneOn V (Icc (0 : ℝ) T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht => (hzero t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hzero t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hzero t (interior_subset ht)).deriv])
  intro t ht
  exact le_antisymm
    (hanti (left_mem_Icc.mpr hT) ht ht.1)
    (hmono (left_mem_Icc.mpr hT) ht ht.1)

/-- **Incompressible `Navier.Incompressible` Obstruction Theorem**:
for any velocity evolution satisfying `Navier.Incompressible u`, at every `t ≥ 0`
and `x : Space`:
1. `tr(∇u) = 0` and `tr(S) = 0`;
2. continuity forces `rhoDot = 0` (exact density preservation);
3. viscous dissipation reduces purely to Raychaudhuri shear `2 ν (2 σ²)`;
4. stress-energy trace reduces to `tr T = 3 p + ρ ‖u‖₂²`. -/
theorem incompressible_navier_obstruction
    (u : VelocityEvolution) (hinc : Incompressible u)
    (t : ℝ) (ht : 0 ≤ t) (x : Space) :
    Matrix.trace (velocityGrad (u t) x) = 0 ∧
    Matrix.trace (strainAt (u t) x) = 0 ∧
    (∀ rhoDot ρ, SatisfiesContinuity rhoDot ρ (divergence u t x) → rhoDot = 0) ∧
    (∀ ν, viscousDissipation ν (strainAt (u t) x) =
      2 * ν * (2 * shearScalarSq (velocityGrad (u t) x))) ∧
    (∀ p ν ρ, Matrix.trace (stressEnergyTensor p ν ρ (strainAt (u t) x) (u t x)) =
      3 * p + ρ * euclidSq (u t x)) := by
  have hdiv : divergence u t x = 0 := hinc t ht x
  have htr : Matrix.trace (velocityGrad (u t) x) = 0 := by
    rw [trace_velocityGrad]
    exact hdiv
  have htrS : Matrix.trace (strainAt (u t) x) = 0 := by
    unfold strainAt
    rw [trace_strain, htr]
  refine ⟨htr, htrS, ?_, ?_, ?_⟩
  · intro rhoDot ρ hcont
    rw [hdiv] at hcont
    exact incompressible_density_preservation_pointwise hcont
  · intro ν
    unfold strainAt
    rw [viscousDissipation_eq_raychaudhuri_split, htr]
    ring
  · intro p ν ρ
    rw [trace_stressEnergyTensor, htrS]
    ring

/-- **Control-Volume Compaction Necessity Obstruction**:
for a region with mass balance `Ṁ = bulkCompactionRate + boundaryMassInflow`,
an incompressible interior (`bulkCompactionRate = 0`) with impermeable boundary
(`boundaryMassInflow = 0`) cannot change mass (`Ṁ = 0`), and net mass compaction
(`Ṁ > 0`) strictly requires either interior compressibility (`bulkCompactionRate > 0`)
or inward boundary mass flux (`boundaryMassInflow > 0`). -/
theorem control_volume_compaction_obstruction
    (massDot bulkCompactionRate boundaryMassInflow : ℝ)
    (hbal : massDot = bulkCompactionRate + boundaryMassInflow) :
    (bulkCompactionRate = 0 → boundaryMassInflow = 0 → massDot = 0) ∧
    (0 < massDot → 0 < bulkCompactionRate ∨ 0 < boundaryMassInflow) := by
  refine ⟨fun hb hf => by linarith, fun hpos => ?_⟩
  by_contra h
  push Not at h
  linarith

/-- Integrated temporal control-volume obstruction: an incompressible closed region
(`bulk ≡ 0`, `inflow ≡ 0` on `[0, T]`) conserves total mass identically `M(t) = M(0)`. -/
theorem control_volume_incompressible_closed_mass_const
    {M bulk inflow : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt M (bulk t + inflow t) t)
    (hbulk : ∀ t ∈ Icc (0 : ℝ) T, bulk t = 0)
    (hinflow : ∀ t ∈ Icc (0 : ℝ) T, inflow t = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, M t = M 0 := by
  have hzero : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt M 0 t := by
    intro t ht
    simpa [hbulk t ht, hinflow t ht] using hderiv t ht
  have hmono : MonotoneOn M (Icc (0 : ℝ) T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun t ht => (hzero t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hzero t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hzero t (interior_subset ht)).deriv])
  have hanti : AntitoneOn M (Icc (0 : ℝ) T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht => (hzero t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hzero t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hzero t (interior_subset ht)).deriv])
  intro t ht
  exact le_antisymm
    (hanti (left_mem_Icc.mpr hT) ht ht.1)
    (hmono (left_mem_Icc.mpr hT) ht ht.1)

/-- **Incompressible Irrotational Raychaudhuri Rigidity**:
if a stationary-expansion congruence (`θ = 0`, `θ' = 0`) is irrotational (`ω = 0`)
and obeys the Strong Energy Condition (`ricci ≥ 0`), then Raychaudhuri's equation
`0 = -θ² / 3 - 2 σ² + 2 ω² - ricci` forces BOTH zero shear (`σ = 0`, hence `G = 0`)
AND zero Ricci focusing (`ricci = 0`). -/
theorem incompressible_irrotational_raychaudhuri_rigidity
    (G : Matrix (Fin 3) (Fin 3) ℝ) (ricci : ℝ)
    (hinc : Matrix.trace G = 0)
    (hirrot : vorticityVec G = 0)
    (hsec : 0 ≤ ricci)
    (hray : -(Matrix.trace G) ^ 2 / 3 - 2 * shearScalarSq G +
      2 * vorticityScalarSq G - ricci = 0) :
    tracelessShear (strain G) = 0 ∧ strain G = 0 ∧ ricci = 0 := by
  have hvort : 2 * vorticityScalarSq G = 0 := by
    rw [two_vorticityScalarSq_eq_half_enstrophy, hirrot]
    simp [euclidSq]
  have hsh_nn := two_shearScalarSq_nonneg G
  rw [hinc, hvort] at hray
  have hsh0 : 2 * shearScalarSq G = 0 := by linarith
  have hricci0 : ricci = 0 := by linarith
  have hts0 : tracelessShear (strain G) = 0 := (two_shearScalarSq_eq_zero_iff G).mp hsh0
  have hstrain0 : strain G = 0 := by
    have htrS : Matrix.trace (strain G) = 0 := by rw [trace_strain, hinc]
    have hts_eq : tracelessShear (strain G) = strain G := by
      unfold tracelessShear
      rw [htrS]
      simp
    rwa [hts_eq] at hts0
  exact ⟨hts0, hstrain0, hricci0⟩

end Navier.Analysis.GravitationalCompactionStressEnergy
