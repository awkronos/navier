import Navier.Analysis.PeriodicHeatKernelPoissonDuality
import Navier.Analysis.PeriodicHeatKernelDecayBounds
import Mathlib.Tactic

/-!
# Rectangular 24D periodic heat: weight-12 Poisson inversion and two-sided bounds

Integrates `Navier.Analysis.PeriodicHeatKernelPoissonDuality` and
`Navier.Analysis.PeriodicHeatKernelDecayBounds` for the rectangular torus
`(ℝ / Lℤ)²⁴`. Its dual frequency labels are `ℤ²⁴`, and the periodic heat trace is
`Θ₂₄(ν, t, L) = (heatTrace1D ν t L)²⁴`.

The historical module name is retained for compatibility. These definitions do
not encode the Leech lattice, `E₈³`, a vertex operator algebra, or a Monster
action. In conventional lattice-theta units `q^(‖v‖²/2)`, the 48 vectors
`±eⱼ` in the first rectangular shell occur at `q^(1/2)`. In contrast,
`E₈³` has 720 roots at `q`, and the Leech lattice has no roots at `q`.
Matching a dimension or Poisson weight does not match the marked lattice.

1. **Exact Weight-12 Modular S-Duality & Frame Factorizations (§1):**
   - `heatTrace24D_eq_heatTrace3D_pow_eight`: `Θ₂₄ = Θ₃⁸` (eight rectangular 3D factors).
   - `heatTrace24D_eq_heatTrace8D_pow_three`: `Θ₂₄ = Θ₈³` (three rectangular 8D factors).
   - `heatTrace24D_poisson_duality`: `L⁻²⁴ · Θ₂₄(ν, t, L) = (periodicHeatSpatial1D ν t L)²⁴`.
   - `heatTrace24D_weight12_modular_S_duality`:
     `L⁻²⁴ · Θ₂₄(ν, t, L) = ((4πνt)¹²)⁻¹ · (∑_{m ∈ ℤ} exp(-(L m)² / (4νt)))²⁴`
     (weight-12 Poisson prefactor from dimension 24; no identification with
     Ramanujan's `Δ(τ)` or `E₄(τ)³`).

2. **Exact Self-Dual Fixed Point `t_* = L² / (4πν)` (`τ = i` for the rectangular scale, §2):**
   - At `t_* = L² / (4πν)` (where `4πνt_* / L² = 1`), the Fourier and spatial 24D lattice sums
     coincide identically: `Θ₂₄(ν, t_*, L) = (∑_{m ∈ ℤ} exp(-π m²))²⁴ = L²⁴ · spatial₂₄(ν, t_*, L)`.

3. **Unconditional Two-Sided Sharp Bounds for All `ν, t, L > 0` (§3):**
   - **Strict lower bound** (Weyl short-time + spectral constant-mode floor):
     `max 1 (L²⁴ / (4πνt)¹²) < Θ₂₄(ν, t, L)`.
   - **Unconditional geometric upper envelope** (valid for ALL `ν, t, L > 0`, removing the
     `t ≥ L² / (4π²ν)` restriction of `PeriodicHeatKernelDecayBounds`):
     `heatTrace1D ν t L ≤ 1 + 2 / (exp(4π²νt / L²) - 1)` and hence
     `Θ₂₄(ν, t, L) ≤ (1 + 2 / (exp(4π²νt / L²) - 1))²⁴`.
   - **Sharp 24D excess decay lower bound**:
     `48 · exp(-(spectralRate ν L * t)) ≤ Θ₂₄(ν, t, L) - 1` (exact first-order coefficient `48 = 24 · 2`).

Zero `sorry`, zero `native_decide`, axioms strictly in `{propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false

namespace Navier.Analysis.MoonshineHeatModularPin

open Real Navier.Analysis.PeriodicHeatKernelPoissonDuality
  Navier.Analysis.PeriodicHeatKernelDecayBounds

/-! ### §1. 8D and 24D Periodic Heat Traces, Factorizations, and Weight-12 Modular S-Duality -/

/-- 8D Fourier-mode heat trace on `𝕋_L^8`: `Θ₈(ν, t, L) = (heatTrace1D ν t L)⁸` for rectangular frequency labels `ℤ⁸`. -/
noncomputable def heatTrace8D (ν t L : ℝ) : ℝ :=
  (heatTrace1D ν t L) ^ 8

/-- 24D Fourier-mode heat trace on `𝕋_L^24`: `Θ₂₄(ν, t, L) = (heatTrace1D ν t L)²⁴`
for rectangular frequency labels `ℤ²⁴`. -/
noncomputable def heatTrace24D (ν t L : ℝ) : ℝ :=
  (heatTrace1D ν t L) ^ 24

/-- 24D spatial Gaussian lattice sum `(periodicHeatSpatial1D ν t L)²⁴`. -/
noncomputable def periodicHeatSpatial24D (ν t L : ℝ) : ℝ :=
  (periodicHeatSpatial1D ν t L) ^ 24

/-- Exact 3D-to-24D factorization: `Θ₂₄ = Θ₃⁸` (eight 3D Navier–Stokes tori). -/
theorem heatTrace24D_eq_heatTrace3D_pow_eight (ν t L : ℝ) :
    heatTrace24D ν t L = (heatTrace3D ν t L) ^ 8 := by
  unfold heatTrace24D heatTrace3D
  rw [← pow_mul]

/-- Exact 8D-to-24D factorization: `Θ₂₄ = Θ₈³` (three rectangular 8D factors). -/
theorem heatTrace24D_eq_heatTrace8D_pow_three (ν t L : ℝ) :
    heatTrace24D ν t L = (heatTrace8D ν t L) ^ 3 := by
  unfold heatTrace24D heatTrace8D
  rw [← pow_mul]

/-- Exact 24D Poisson summation duality directly from `heatTrace1D_poisson_duality`. -/
theorem heatTrace24D_poisson_duality {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    (L⁻¹) ^ 24 * heatTrace24D ν t L = periodicHeatSpatial24D ν t L := by
  unfold heatTrace24D periodicHeatSpatial24D
  rw [← mul_pow, heatTrace1D_poisson_duality hν ht hL]

/-- **Weight-12 Modular S-Duality for the 24D Periodic Heat Trace:**
    `(L⁻¹)²⁴ · Θ₂₄(ν, t, L) = ((4πνt)¹²)⁻¹ · (∑_{m ∈ ℤ} exp(-(L² / (4νt)) m²))²⁴`. -/
theorem heatTrace24D_weight12_modular_S_duality {ν t L : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    (L⁻¹) ^ 24 * heatTrace24D ν t L =
      ((4 * Real.pi * ν * t) ^ 12)⁻¹ *
        (∑' m : ℤ, Real.exp (-(L ^ 2 / (4 * ν * t)) * (m : ℝ) ^ 2)) ^ 24 := by
  rw [heatTrace24D_poisson_duality hν ht hL]
  unfold periodicHeatSpatial24D periodicHeatSpatial1D
  rw [mul_pow]
  congr 1
  have h4 : 0 < 4 * Real.pi * ν * t := by positivity
  rw [← Real.rpow_natCast _ 24, ← Real.rpow_mul h4.le]
  have hexp : (-(1 / 2 : ℝ)) * ((24 : ℕ) : ℝ) = -((12 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg h4.le, Real.rpow_natCast]

/-! ### §2. Self-Dual Diffusion Time `t_* = L² / (4πν)` (`τ = i` for the rectangular scale) -/

/-- **Exact Self-Dual 24D Diffusion Time (`τ = i` Fixed Point):**
    At `t_* = L² / (4πν)`, `4πνt_* / L² = 1`, so `Θ₂₄(ν, t_*, L) = L²⁴ · spatial₂₄(ν, t_*, L)`
    and the Fourier and spatial 24D lattice sums coincide identically with
    `(∑_{m ∈ ℤ} exp(-π m²))²⁴`. -/
theorem heatTrace24D_selfDual_time {ν L : ℝ} (hν : 0 < ν) (hL : 0 < L) :
    let tStar := L ^ 2 / (4 * Real.pi * ν)
    heatTrace24D ν tStar L = L ^ 24 * periodicHeatSpatial24D ν tStar L ∧
    heatTrace24D ν tStar L = (∑' m : ℤ, Real.exp (-Real.pi * (m : ℝ) ^ 2)) ^ 24 ∧
    (∑' m : ℤ, Real.exp (-(L ^ 2 / (4 * ν * tStar)) * (m : ℝ) ^ 2)) ^ 24 =
      heatTrace24D ν tStar L := by
  intro tStar
  have htStar : 0 < tStar := by dsimp [tStar]; positivity
  have h1d := (heatKernel_selfDual_time hν hL).2
  have h24_eq : heatTrace24D ν tStar L = (∑' m : ℤ, Real.exp (-Real.pi * (m : ℝ) ^ 2)) ^ 24 := by
    unfold heatTrace24D
    rw [h1d]
  refine ⟨?_, h24_eq, ?_⟩
  · have hdual := heatTrace24D_poisson_duality hν htStar hL
    calc heatTrace24D ν tStar L
        = L ^ 24 * ((L⁻¹) ^ 24 * heatTrace24D ν tStar L) := by
            field_simp [hL.ne']
      _ = L ^ 24 * periodicHeatSpatial24D ν tStar L := by rw [hdual]
  · rw [h24_eq]
    refine congrArg (· ^ 24) ?_
    refine tsum_congr fun m => ?_
    refine congrArg Real.exp ?_
    simp only [tStar]
    field_simp [Real.pi_ne_zero, hν.ne', hL.ne']

/-! ### §3. Unconditional Two-Sided Sharp Bounds for `heatTrace1D` and `heatTrace24D` -/

/-- Exact `ℕ+` geometric sum for `0 ≤ r < 1`: `∑' n : ℕ+, r^n = r / (1 - r)`. -/
theorem tsum_pnat_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ+, r ^ (n : ℕ)) = r / (1 - r) := by
  have hsum : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hnat : (∑' n : ℕ, r ^ n) = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
  have hsplit := tsum_zero_pnat_eq_tsum_nat (f := fun n : ℕ => r ^ n) hsum
  have h1mr : 1 - r ≠ 0 := by linarith
  rw [hnat, pow_zero] at hsplit
  have hsub : (∑' n : ℕ+, r ^ (n : ℕ)) = (1 - r)⁻¹ - 1 := by linarith
  rw [hsub]
  field_simp [h1mr]
  ring

/-- **Unconditional Geometric Upper Envelope for `heatTrace1D`:**
    For EVERY `ν, t, L > 0` (with no large-time restriction),
    `heatTrace1D ν t L ≤ 1 + 2 / (exp(4π²νt / L²) - 1)`. -/
theorem heatTrace1D_le_geom_upper {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    heatTrace1D ν t L ≤ 1 + 2 / (Real.exp (spectralRate ν L * t) - 1) := by
  unfold heatTrace1D
  set a : ℝ := spectralRate ν L * t with ha_def
  have ha : 0 < a := mul_pos (spectralRate_pos hν hL) ht
  have hac : 4 * Real.pi ^ 2 * ν * t / L ^ 2 = a := by
    rw [ha_def]; unfold spectralRate; ring
  rw [hac]
  set r : ℝ := Real.exp (-a) with hr_def
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr_def, Real.exp_lt_one_iff]; linarith
  have hsum_f : Summable (fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2)) :=
    summable_exp_neg_mul_int_sq ha
  have heven_f : Function.Even (fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2)) := by
    intro k; simp
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven_f hsum_f]
  have h0 : Real.exp (-a * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  rw [h0, two_smul]
  have hpt : ∀ n : ℕ+, Real.exp (-a * ((n : ℤ) : ℝ) ^ 2) ≤ r ^ (n : ℕ) := by
    intro n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.property
    have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hpow : r ^ (n : ℕ) = Real.exp (-a * (n : ℝ)) := by
      rw [hr_def, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hpow]
    apply Real.exp_le_exp.mpr
    have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := by simp
    rw [hcast]
    nlinarith
  have hsum_pnat_f : Summable (fun n : ℕ+ => Real.exp (-a * ((n : ℤ) : ℝ) ^ 2)) := by
    have hcomp := (hsum_f.comp_injective Int.ofNat_injective)
    exact summable_pnat_iff_summable_nat.mpr hcomp
  have hsum_pnat_r : Summable (fun n : ℕ+ => r ^ (n : ℕ)) :=
    summable_pnat_iff_summable_nat.mpr (summable_geometric_of_lt_one hr0.le hr1)
  have htsum_le : (∑' n : ℕ+, Real.exp (-a * ((n : ℤ) : ℝ) ^ 2)) ≤ r / (1 - r) := by
    calc (∑' n : ℕ+, Real.exp (-a * ((n : ℤ) : ℝ) ^ 2))
        ≤ ∑' n : ℕ+, r ^ (n : ℕ) := hsum_pnat_f.tsum_le_tsum hpt hsum_pnat_r
      _ = r / (1 - r) := tsum_pnat_geom hr0.le hr1
  have hratio : r / (1 - r) = 1 / (Real.exp a - 1) := by
    rw [hr_def, Real.exp_neg]
    have hexp_gt : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
    have hne1 : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
    have hne2 : Real.exp a - 1 ≠ 0 := by linarith
    have hne3 : 1 - (Real.exp a)⁻¹ ≠ 0 := by
      intro h
      have : (Real.exp a)⁻¹ = 1 := by linarith
      have : Real.exp a = 1 := inv_eq_one.mp this
      linarith
    field_simp [hne1, hne2, hne3]
  rw [hratio] at htsum_le
  have h2div : 2 / (Real.exp a - 1) = 1 / (Real.exp a - 1) + 1 / (Real.exp a - 1) := by ring
  linarith

/-- **Unconditional Geometric Upper Envelope for `heatTrace24D`:**
    For every `ν, t, L > 0`, `Θ₂₄(ν, t, L) ≤ (1 + 2 / (exp(4π²νt / L²) - 1))²⁴`. -/
theorem heatTrace24D_le_geom_upper {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    heatTrace24D ν t L ≤ (1 + 2 / (Real.exp (spectralRate ν L * t) - 1)) ^ 24 := by
  unfold heatTrace24D
  have hpos : 0 ≤ heatTrace1D ν t L := by linarith [one_lt_heatTrace1D hν ht hL]
  exact pow_le_pow_left₀ hpos (heatTrace1D_le_geom_upper hν ht hL) 24

/-- **Strict 24D Weyl Short-Time & Long-Time Spectral Floor:**
    For all `ν, t, L > 0`, `max 1 (L²⁴ / (4πνt)¹²) < Θ₂₄(ν, t, L)`. -/
theorem max_one_weyl_lt_heatTrace24D {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    max 1 (L ^ 24 / (4 * Real.pi * ν * t) ^ 12) < heatTrace24D ν t L := by
  refine max_lt ?_ ?_
  · unfold heatTrace24D
    have h1 := one_lt_heatTrace1D hν ht hL
    have hpow : (1 : ℝ) ^ 24 < (heatTrace1D ν t L) ^ 24 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    simpa using hpow
  · have hdual := heatTrace24D_weight12_modular_S_duality hν ht hL
    have hsp := one_lt_spatialTheta1D hν ht hL
    have hsp24 : (1 : ℝ) < (∑' m : ℤ, Real.exp (-(L ^ 2 / (4 * ν * t)) * (m : ℝ) ^ 2)) ^ 24 := by
      have hpow : (1 : ℝ) ^ 24 < (∑' m : ℤ, Real.exp (-(L ^ 2 / (4 * ν * t)) * (m : ℝ) ^ 2)) ^ 24 :=
        pow_lt_pow_left₀ hsp (by norm_num) (by norm_num)
      simpa using hpow
    have h4 : 0 < ((4 * Real.pi * ν * t) ^ 12)⁻¹ := by positivity
    have hL24 : 0 < L ^ 24 := by positivity
    have hmul : ((4 * Real.pi * ν * t) ^ 12)⁻¹ < (L⁻¹) ^ 24 * heatTrace24D ν t L := by
      rw [hdual]
      nlinarith
    have hdiv : L ^ 24 / (4 * Real.pi * ν * t) ^ 12 = L ^ 24 * ((4 * Real.pi * ν * t) ^ 12)⁻¹ := by
      rw [div_eq_mul_inv]
    have hcancel : L ^ 24 * ((L⁻¹) ^ 24 * heatTrace24D ν t L) = heatTrace24D ν t L := by
      field_simp [hL.ne']
    rw [hdiv]
    have := mul_lt_mul_of_pos_left hmul hL24
    rwa [hcancel] at this

/-- **Two-sided certified rectangular 24D heat-trace envelope:**
    Combines the strict Weyl/spectral lower bound and the unconditional geometric upper envelope
    for all `ν, t, L > 0`. -/
theorem heatTrace24D_two_sided_envelope {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    max 1 (L ^ 24 / (4 * Real.pi * ν * t) ^ 12) < heatTrace24D ν t L ∧
    heatTrace24D ν t L ≤ (1 + 2 / (Real.exp (spectralRate ν L * t) - 1)) ^ 24 :=
  ⟨max_one_weyl_lt_heatTrace24D hν ht hL, heatTrace24D_le_geom_upper hν ht hL⟩

/-- **Sharp 24D Excess Decay Lower Bound (`48 = 24 · 2`):**
    For all `ν, t, L > 0`, `48 · exp(-(spectralRate ν L * t)) ≤ heatTrace24D ν t L - 1`. -/
theorem heatTrace24D_excess_lower {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    48 * Real.exp (-(spectralRate ν L * t)) ≤ heatTrace24D ν t L - 1 := by
  have h1 := heatTrace1D_excess_lower hν ht hL
  set x : ℝ := heatTrace1D ν t L - 1 with hx_def
  have hx : 0 ≤ x := by linarith [Real.exp_pos (-(spectralRate ν L * t))]
  have hbern : 1 + (24 : ℝ) * x ≤ (1 + x) ^ 24 := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) 24
    simpa using this
  have h1x : 1 + x = heatTrace1D ν t L := by rw [hx_def]; ring
  unfold heatTrace24D
  rw [← h1x]
  linarith

/-- **Rectangular 24D modular heat-kernel summary:**
    Packages frame factorizations (`Θ₂₄ = Θ₃⁸ = Θ₈³`), weight-12 modular S-duality,
    the `τ = i` self-dual diffusion fixed point, and the two-sided rectangular envelope into one
    consumer-ready theorem. -/
theorem navier_moonshine_24d_heat_bridge {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    heatTrace24D ν t L = (heatTrace3D ν t L) ^ 8 ∧
    heatTrace24D ν t L = (heatTrace8D ν t L) ^ 3 ∧
    (L⁻¹) ^ 24 * heatTrace24D ν t L = periodicHeatSpatial24D ν t L ∧
    max 1 (L ^ 24 / (4 * Real.pi * ν * t) ^ 12) < heatTrace24D ν t L ∧
    heatTrace24D ν t L ≤ (1 + 2 / (Real.exp (spectralRate ν L * t) - 1)) ^ 24 ∧
    48 * Real.exp (-(spectralRate ν L * t)) ≤ heatTrace24D ν t L - 1 :=
  ⟨heatTrace24D_eq_heatTrace3D_pow_eight ν t L,
   heatTrace24D_eq_heatTrace8D_pow_three ν t L,
   heatTrace24D_poisson_duality hν ht hL,
   max_one_weyl_lt_heatTrace24D hν ht hL,
   heatTrace24D_le_geom_upper hν ht hL,
   heatTrace24D_excess_lower hν ht hL⟩

end Navier.Analysis.MoonshineHeatModularPin
