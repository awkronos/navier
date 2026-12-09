import Navier.Analysis.HeatSemigroupSmoothing
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# 3D Periodic Heat-Kernel Poisson Summation Duality

Bridges the 3D whole-space Gaussian heat kernel
`Navier.Analysis.HeatSemigroupSmoothing.heatKernel`
(`G_t^ν(x) = (4πνt)^{-3/2} exp(-|x|²/(4νt))`) to the periodic heat trace on the 3D torus
`𝕋_L^3 = (ℝ / Lℤ)^3` via exact Jacobi-theta Poisson summation:

  `L⁻³ · (∑_{k ∈ ℤ} exp(-4π²νt k² / L²))³ = (4πνt)^{-3/2} (∑_{m ∈ ℤ} exp(-(L m)²/(4νt)))³`.

Consequences proved with zero `sorry` and standard axioms:
1. Exact 1D & 3D spatial-to-spectral Poisson duality linking `heatKernel ν t` to Fourier modes.
2. Exact Weyl short-time lower bound `Θ_3(ν, t, L) > L³ · heatKernel ν t 0 = L³ / (4πνt)^{3/2}`
   and long-time spectral floor `1 < Θ_3(ν, t, L)` for all `ν, t, L > 0`.
3. Self-dual diffusion time identity at `t_* = L² / (4πν)` where `heatKernel ν t_* 0 = L⁻³`
   and the Fourier and spatial lattice sums coincide identically.
-/

set_option autoImplicit false

namespace Navier.Analysis.PeriodicHeatKernelPoissonDuality

open Real Navier.Analysis.HeatSemigroupSmoothing

/-- Summability of `n ↦ exp(-c · n²)` over `ℤ` for every `c > 0`, via `1 + c n² ≤ exp(c n²)`. -/
theorem summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    rw [← summable_nat_add_iff 1]
    have hdom : Summable (fun n : ℕ => c⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      have hsq : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
        Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      exact ((summable_nat_add_iff 1).mpr hsq).mul_left c⁻¹
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hdom
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hcn : 0 < c * ((n + 1 : ℕ) : ℝ) ^ 2 := mul_pos hc hn1
    have h1 : c * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp (c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp (c * ((n + 1 : ℕ) : ℝ) ^ 2)]
    rw [show -c * ((n + 1 : ℕ) : ℝ) ^ 2 = -(c * ((n + 1 : ℕ) : ℝ) ^ 2) by ring, Real.exp_neg,
      show c⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ = (c * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ by
        rw [mul_inv, mul_comm]]
    exact inv_anti₀ hcn h1
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using hnat
  · refine hnat.congr fun n => ?_
    congr 1
    push_cast
    ring

/-- 1D Fourier-mode heat trace on `ℝ / Lℤ`: `∑_{k ∈ ℤ} exp(-4π²νt k² / L²)`. -/
noncomputable def heatTrace1D (ν t L : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-(4 * Real.pi ^ 2 * ν * t / L ^ 2) * (k : ℝ) ^ 2)

/-- 3D Fourier-mode heat trace on `𝕋_L^3`: `Θ_3(ν, t, L) = (heatTrace1D ν t L)³`. -/
noncomputable def heatTrace3D (ν t L : ℝ) : ℝ :=
  (heatTrace1D ν t L) ^ 3

/-- 1D spatial lattice sum of the 1D heat kernel at lattice sites `L · m`:
    `∑_{m ∈ ℤ} (4πνt)^{-1/2} exp(-(L m)² / (4νt))`. -/
noncomputable def periodicHeatSpatial1D (ν t L : ℝ) : ℝ :=
  (4 * Real.pi * ν * t) ^ (-(1 / 2 : ℝ)) *
    ∑' m : ℤ, Real.exp (-(L ^ 2 / (4 * ν * t)) * (m : ℝ) ^ 2)

/-- Exact 1D Poisson summation duality between the Fourier heat trace and the spatial
    Gaussian lattice sum on `ℝ / Lℤ`. -/
theorem heatTrace1D_poisson_duality {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    L⁻¹ * heatTrace1D ν t L = periodicHeatSpatial1D ν t L := by
  unfold heatTrace1D periodicHeatSpatial1D
  set a : ℝ := 4 * Real.pi * ν * t / L ^ 2 with ha_def
  have ha : 0 < a := by positivity
  have hps := Real.tsum_exp_neg_mul_int_sq ha
  have h_lhs : (∑' k : ℤ, Real.exp (-(4 * Real.pi ^ 2 * ν * t / L ^ 2) * (k : ℝ) ^ 2)) =
      ∑' k : ℤ, Real.exp (-Real.pi * a * (k : ℝ) ^ 2) := by
    refine tsum_congr fun k => ?_
    congr 1; rw [ha_def]; ring
  have h_rhs : (∑' m : ℤ, Real.exp (-Real.pi / a * (m : ℝ) ^ 2)) =
      ∑' m : ℤ, Real.exp (-(L ^ 2 / (4 * ν * t)) * (m : ℝ) ^ 2) := by
    refine tsum_congr fun m => ?_
    congr 1; rw [ha_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hν.ne', ht.ne', hL.ne']
  rw [h_lhs, hps, h_rhs, ← mul_assoc]
  congr 1
  have h4 : 0 < 4 * Real.pi * ν * t := by positivity
  rw [ha_def, Real.div_rpow h4.le (sq_nonneg L), ← Real.rpow_natCast L 2,
    ← Real.rpow_mul hL.le]
  norm_num
  rw [Real.rpow_neg h4.le]
  have hrp : (4 * Real.pi * ν * t) ^ (2 : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos h4 _).ne'
  field_simp [hL.ne', hrp]

/-- **Exact 3D Periodic Heat-Kernel Poisson Duality:**
    On `𝕋_L^3`, the normalized 3D Fourier heat trace `L⁻³ Θ_3(ν, t, L)` equals the cube
    of the 1D spatial Gaussian lattice sum, matching the 3D whole-space kernel prefactor
    `(4πνt)^{-3/2}` of `Navier.Analysis.HeatSemigroupSmoothing.heatKernel`. -/
theorem heatTrace3D_poisson_duality {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    L⁻¹ ^ 3 * heatTrace3D ν t L =
      (4 * Real.pi * ν * t) ^ (-(3 : ℝ) / 2) *
        (∑' m : ℤ, Real.exp (-(L ^ 2 / (4 * ν * t)) * (m : ℝ) ^ 2)) ^ 3 := by
  unfold heatTrace3D
  rw [← mul_pow, heatTrace1D_poisson_duality hν ht hL]
  unfold periodicHeatSpatial1D
  rw [mul_pow]
  congr 1
  have h4 : 0 < 4 * Real.pi * ν * t := by positivity
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul h4.le]
  norm_num

/-- At the origin `x = 0`, the 3D whole-space Gaussian kernel `heatKernel ν t 0` equals
    the Weyl leading coefficient `(4πνt)^{-3/2}`. -/
theorem heatKernel_zero_eq_weyl_coeff (ν t : ℝ) :
    heatKernel ν t 0 = (4 * Real.pi * ν * t) ^ (-(3 : ℝ) / 2) := by
  rw [heatKernel_eq]
  simp

/-- Positivity and strict lower bound `1 < heatTrace1D ν t L` for all `ν, t, L > 0`. -/
theorem one_lt_heatTrace1D {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    1 < heatTrace1D ν t L := by
  unfold heatTrace1D
  set c : ℝ := 4 * Real.pi ^ 2 * ν * t / L ^ 2
  have hc : 0 < c := by positivity
  have hsum := summable_exp_neg_mul_int_sq hc
  have hle := hsum.sum_le_tsum ({0, 1} : Finset ℤ) (fun _ _ => (Real.exp_pos _).le)
  have hpair : ∑ k ∈ ({0, 1} : Finset ℤ), Real.exp (-c * (k : ℝ) ^ 2) = 1 + Real.exp (-c) := by
    simp
  linarith [Real.exp_pos (-c)]

/-- Strict lower bound `1 < ∑_{m ∈ ℤ} exp(-(L² / (4νt)) m²)` for all `ν, t, L > 0`. -/
theorem one_lt_spatialTheta1D {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    1 < ∑' m : ℤ, Real.exp (-(L ^ 2 / (4 * ν * t)) * (m : ℝ) ^ 2) := by
  set c : ℝ := L ^ 2 / (4 * ν * t)
  have hc : 0 < c := by positivity
  have hsum := summable_exp_neg_mul_int_sq hc
  have hle := hsum.sum_le_tsum ({0, 1} : Finset ℤ) (fun _ _ => (Real.exp_pos _).le)
  have hpair : ∑ m ∈ ({0, 1} : Finset ℤ), Real.exp (-c * (m : ℝ) ^ 2) = 1 + Real.exp (-c) := by
    simp
  linarith [Real.exp_pos (-c)]

/-- **Exact 3D Weyl Short-Time Lower Bound & Long-Time Spectral Floor:**
    For every viscosity `ν > 0`, time `t > 0`, and period `L > 0`, the 3D periodic heat
    trace strictly dominates BOTH the long-time constant mode `1` and the short-time Weyl
    volume-kernel term `L³ · heatKernel ν t 0 = L³ / (4πνt)^{3/2}`. -/
theorem max_one_weyl_lt_heatTrace3D {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    max 1 (L ^ 3 * heatKernel ν t 0) < heatTrace3D ν t L := by
  refine max_lt ?_ ?_
  · unfold heatTrace3D
    have h1 := one_lt_heatTrace1D hν ht hL
    nlinarith [sq_nonneg (heatTrace1D ν t L)]
  · rw [heatKernel_zero_eq_weyl_coeff ν t]
    have hdual := heatTrace3D_poisson_duality hν ht hL
    have hsp := one_lt_spatialTheta1D hν ht hL
    have hsp3 : 1 < (∑' m : ℤ, Real.exp (-(L ^ 2 / (4 * ν * t)) * (m : ℝ) ^ 2)) ^ 3 := by
      nlinarith [sq_nonneg (∑' m : ℤ, Real.exp (-(L ^ 2 / (4 * ν * t)) * (m : ℝ) ^ 2))]
    have h4 : 0 < (4 * Real.pi * ν * t) ^ (-(3 : ℝ) / 2) := by positivity
    have hL3 : 0 < L ^ 3 := by positivity
    have hmul : (4 * Real.pi * ν * t) ^ (-(3 : ℝ) / 2) < L⁻¹ ^ 3 * heatTrace3D ν t L := by
      rw [hdual]; nlinarith
    have hinv : L ^ 3 * (L⁻¹ ^ 3 * heatTrace3D ν t L) = heatTrace3D ν t L := by
      field_simp [hL.ne']
    nlinarith

/-- **Self-Dual Diffusion Time Identity:**
    At the self-dual diffusion time `t_* = L² / (4πν)`, the Fourier mode sum and the
    spatial lattice sum are identically equal: `heatTrace1D ν t_* L = ∑ exp(-π m²)` and
    `heatKernel ν t_* 0 = L⁻³`. -/
theorem heatKernel_selfDual_time {ν L : ℝ} (hν : 0 < ν) (hL : 0 < L) :
    let tStar := L ^ 2 / (4 * Real.pi * ν)
    heatKernel ν tStar 0 = L⁻¹ ^ 3 ∧
    heatTrace1D ν tStar L = ∑' m : ℤ, Real.exp (-Real.pi * (m : ℝ) ^ 2) := by
  intro tStar
  refine ⟨?_, ?_⟩
  · rw [heatKernel_zero_eq_weyl_coeff ν tStar]
    have h4 : 4 * Real.pi * ν * tStar = L ^ 2 := by
      dsimp [tStar]
      field_simp [Real.pi_ne_zero, hν.ne']
    rw [h4, ← Real.rpow_natCast L 2, ← Real.rpow_mul hL.le]
    have hexp : ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = -((3 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hL.le, Real.rpow_natCast, inv_pow]
  · unfold heatTrace1D
    refine tsum_congr fun m => ?_
    congr 1
    dsimp [tStar]
    field_simp [Real.pi_ne_zero, hν.ne', hL.ne']

end Navier.Analysis.PeriodicHeatKernelPoissonDuality
