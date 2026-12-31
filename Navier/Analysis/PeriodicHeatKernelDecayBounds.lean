import Navier.Analysis.PeriodicHeatKernelPoissonDuality
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Two-Sided Exponential Decay Bounds for the Periodic Heat Trace

For `heatTrace1D ν t L = ∑' k : ℤ, exp(-(4π²νt/L²) k²)` (the 1D Fourier heat
trace on `ℝ / Lℤ` from `PeriodicHeatKernelPoissonDuality`) the excess over the
zero mode,
`heatTrace1D ν t L - 1 = ∑_{k ≠ 0} exp(-a t k²)` with the pinned spectral rate

  `a = 4π²ν / L²`   (the `|k| = 1` Fourier eigenvalue),

decays exponentially in `t`.  Both sides are certified with exact pinned
constants (no existential `∃ C`):

* **Lower (direct finite estimate):** the `k = ±1` terms alone give
  `2 · exp(-a t) ≤ heatTrace1D ν t L - 1` for all `ν, t, L > 0`.
  Hence `c' = 2`, `C = a`.
* **Upper (direct pointwise majorant):** in the dual regime `a t ≥ 1`
  (i.e. `t ≥ L²/(4π²ν)`, past the self-dual time scale), every `k ≠ 0` term
  satisfies `exp(-a t k²) ≤ e · exp(-a t) · exp(-k²)`, and the resulting
  majorant sums to `1 + 2e · exp(-a t)` using the pinned bound
  `∑' n : ℕ+, exp(-n²) ≤ 1` (geometric majorisation `(1/2)ⁿ`, from `e ≥ 2`).
  Hence `heatTrace1D ν t L - 1 ≤ (2e) · exp(-a t)` with `C = 2e`, `c = a`.

Cubing (`heatTrace3D = (heatTrace1D)³`) gives the 3D form consumed by
`Navier.Analysis` periodic-kernel consumers and BKM stage consumers
(transport T2): with `x = heatTrace1D - 1 ∈ [2 exp(-a t), 2e exp(-a t)]`,

  `6 · exp(-a t) ≤ heatTrace3D ν t L - 1 ≤ 2e(3 + 6e + 4e²) · exp(-a t)`,

i.e. `c' = 6`, `C = 2e(3 + 6e + 4e²)`, both at the same pinned rate `a`.
The rate is sharp: it is attained by the `k = ±1` modes, which is also the
rate the Poisson duality of `PeriodicHeatKernelPoissonDuality` identifies
with the spatial lattice spacing `L` (`exp(-(L·1)²/(4νt))` in dual variables).
-/

set_option autoImplicit false

namespace Navier.Analysis.PeriodicHeatKernelDecayBounds

open Real Navier.Analysis.PeriodicHeatKernelPoissonDuality

/-- The pinned spectral rate `a = 4π²ν / L²`: the exponential decay rate of
the periodic heat-trace excess, attained by the `k = ±1` Fourier modes. -/
noncomputable def spectralRate (ν L : ℝ) : ℝ := 4 * Real.pi ^ 2 * ν / L ^ 2

theorem spectralRate_pos {ν L : ℝ} (hν : 0 < ν) (hL : 0 < L) :
    0 < spectralRate ν L := by
  unfold spectralRate
  positivity

theorem exp_one_ge_two : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp 1]

/-- The `ℕ+` geometric majorant sum: `∑' n : ℕ+, (1/2)ⁿ = 1`. -/
theorem tsum_pnat_half_pow : (∑' n : ℕ+, (1 / 2 : ℝ) ^ (n : ℕ)) = 1 := by
  have hnat : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hsplit := tsum_zero_pnat_eq_tsum_nat
    (f := fun n : ℕ => (1 / 2 : ℝ) ^ n)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [hnat] at hsplit
  linarith

theorem summable_pnat_half_pow :
    Summable (fun n : ℕ+ => (1 / 2 : ℝ) ^ (n : ℕ)) :=
  summable_pnat_iff_summable_nat.mpr
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- Pointwise geometric majorisation: for `n ≥ 1`,
`exp(-n²) ≤ (1/2)ⁿ`, since `n² ≥ n` and `exp(-1) = (exp 1)⁻¹ ≤ 1/2`. -/
theorem exp_neg_pnat_sq_le_half_pow (n : ℕ+) :
    Real.exp (-((n : ℝ)) ^ 2) ≤ (1 / 2 : ℝ) ^ (n : ℕ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.property
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h1 : Real.exp (-((n : ℝ)) ^ 2) ≤ Real.exp (-(n : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(n : ℝ)) = (Real.exp (-1)) ^ (n : ℕ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h3 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) exp_one_ge_two
  calc Real.exp (-((n : ℝ)) ^ 2)
      ≤ Real.exp (-(n : ℝ)) := h1
    _ = (Real.exp (-1)) ^ (n : ℕ) := h2
    _ ≤ (1 / 2 : ℝ) ^ (n : ℕ) := pow_le_pow_left₀ (Real.exp_nonneg _) h3 _

theorem summable_pnat_exp_neg_sq :
    Summable (fun n : ℕ+ => Real.exp (-((n : ℝ)) ^ 2)) :=
  Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    exp_neg_pnat_sq_le_half_pow summable_pnat_half_pow

/-- Pinned bound `∑' n : ℕ+, exp(-n²) ≤ 1`, via the `(1/2)ⁿ` majorant. -/
theorem tsum_pnat_exp_neg_sq_le_one :
    (∑' n : ℕ+, Real.exp (-((n : ℝ)) ^ 2)) ≤ 1 := by
  calc (∑' n : ℕ+, Real.exp (-((n : ℝ)) ^ 2))
      ≤ ∑' n : ℕ+, (1 / 2 : ℝ) ^ (n : ℕ) :=
        summable_pnat_exp_neg_sq.tsum_le_tsum exp_neg_pnat_sq_le_half_pow
          summable_pnat_half_pow
    _ = 1 := tsum_pnat_half_pow

/-- **Lower decay bound (direct, `k = ±1` modes):**
`2 · exp(-a t) ≤ heatTrace1D ν t L - 1` with `a = 4π²ν/L²`, for all
`ν, t, L > 0`.  Pinned: `c' = 2`, `C = a`. -/
theorem heatTrace1D_excess_lower {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    2 * Real.exp (-(spectralRate ν L * t)) ≤ heatTrace1D ν t L - 1 := by
  unfold heatTrace1D
  set c : ℝ := 4 * Real.pi ^ 2 * ν * t / L ^ 2 with hc_def
  have hc : 0 < c := by positivity
  have hsum := summable_exp_neg_mul_int_sq hc
  have hle := hsum.sum_le_tsum ({-1, 0, 1} : Finset ℤ)
    (fun _ _ => (Real.exp_pos _).le)
  have htriple : ∑ k ∈ ({-1, 0, 1} : Finset ℤ), Real.exp (-c * (k : ℝ) ^ 2)
      = 1 + 2 * Real.exp (-c) := by
    norm_num [Finset.sum_insert, Finset.sum_singleton]
    push_cast
    ring
  rw [htriple] at hle
  have hcrate : spectralRate ν L * t = c := by
    rw [hc_def]
    unfold spectralRate
    ring
  rw [hcrate]
  linarith

/-- **Upper decay bound (direct pointwise majorant):** in the regime
`a t ≥ 1`, i.e. `t ≥ L²/(4π²ν)` with `a = 4π²ν/L²`,
`heatTrace1D ν t L - 1 ≤ (2e) · exp(-a t)`.  Pinned: `C = 2e`, `c = a`. -/
theorem heatTrace1D_excess_upper {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L)
    (hreg : L ^ 2 / (4 * Real.pi ^ 2 * ν) ≤ t) :
    heatTrace1D ν t L - 1 ≤
      (2 * Real.exp 1) * Real.exp (-(spectralRate ν L * t)) := by
  set a : ℝ := spectralRate ν L with ha_def
  have ha : 0 < a := spectralRate_pos hν hL
  set c : ℝ := 4 * Real.pi ^ 2 * ν * t / L ^ 2 with hc_def
  have hc : 0 < c := by positivity
  have hcrate : c = a * t := by
    rw [hc_def, ha_def]
    unfold spectralRate
    ring
  have hat : (1 : ℝ) ≤ a * t := by
    have hL2 : (0 : ℝ) < L ^ 2 := by positivity
    have hνπ : (0 : ℝ) < 4 * Real.pi ^ 2 * ν := by positivity
    have hreg' : L ^ 2 ≤ (4 * Real.pi ^ 2 * ν) * t := by
      rw [div_le_iff₀ hνπ] at hreg
      linarith
    have hrate : a * t = (4 * Real.pi ^ 2 * ν * t) / L ^ 2 := by
      rw [ha_def]
      unfold spectralRate
      ring
    rw [hrate, le_div_iff₀ hL2]
    linarith
  set E : ℝ := Real.exp (-(a * t)) with hE_def
  have hEpos : 0 < E := Real.exp_pos _
  set e : ℝ := Real.exp 1 with he_def
  have hepos : 0 < e := Real.exp_pos _
  -- majorant
  set g : ℤ → ℝ := fun k => if k = 0 then 1 else e * E * Real.exp (-(k : ℝ) ^ 2)
    with hg_def
  have hf : Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) :=
    summable_exp_neg_mul_int_sq hc
  have hg_nonneg : ∀ k, (0 : ℝ) ≤ g k := by
    intro k
    by_cases hk : k = 0
    · simp only [hg_def, hk, if_true]
      norm_num
    · simp only [hg_def, hk, if_false]
      exact mul_nonneg (mul_nonneg hepos.le hEpos.le) (Real.exp_nonneg _)
  have hg_summable : Summable g := by
    have hmajor : Summable (fun k : ℤ => (1 + e * E) * Real.exp (-(1 : ℝ) * (k : ℝ) ^ 2)) :=
      (summable_exp_neg_mul_int_sq one_pos).mul_left _
    have hexp_eq : ∀ k : ℤ, Real.exp (-(1 : ℝ) * (k : ℝ) ^ 2) =
        Real.exp (-(k : ℝ) ^ 2) := by
      intro k
      congr 1
      ring
    refine Summable.of_nonneg_of_le hg_nonneg (fun k => ?_) hmajor
    by_cases hk : k = 0
    · subst hk
      have hg0 : g 0 = 1 := by simp only [hg_def, if_true]
      rw [hg0]
      show (1 : ℝ) ≤ (1 + e * E) * Real.exp (-(1 : ℝ) * ((0 : ℤ) : ℝ) ^ 2)
      have hrhs : (1 + e * E) * Real.exp (-(1 : ℝ) * ((0 : ℤ) : ℝ) ^ 2) = 1 + e * E := by simp
      rw [hrhs]
      have h1 : (0 : ℝ) ≤ e * E := mul_nonneg hepos.le hEpos.le
      linarith
    · have hgk : g k = e * E * Real.exp (-(k : ℝ) ^ 2) := by
        simp only [hg_def, hk, if_false]
      rw [hgk, hexp_eq]
      have hexp : (0:ℝ) ≤ Real.exp (-(k : ℝ) ^ 2) := (Real.exp_pos _).le
      have hle : e * E ≤ 1 + e * E := by linarith [mul_nonneg hepos.le hEpos.le]
      exact mul_le_mul_of_nonneg_right hle hexp
  have hpt : ∀ k : ℤ, Real.exp (-c * (k : ℝ) ^ 2) ≤ g k := by
    intro k
    by_cases hk : k = 0
    · simp [hg_def, hk]
    · have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have habs : (1 : ℝ) ≤ |(k : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hk
        nlinarith [sq_abs (k : ℝ), habs, abs_nonneg (k : ℝ)]
      have hkey : a * t + (k : ℝ) ^ 2 - 1 ≤ c * (k : ℝ) ^ 2 := by
        rw [hcrate]
        have hmul : (1 : ℝ) * ((k : ℝ) ^ 2 - 1) ≤ (a * t) * ((k : ℝ) ^ 2 - 1) :=
          mul_le_mul_of_nonneg_right hat (by linarith)
        nlinarith
      calc Real.exp (-c * (k : ℝ) ^ 2)
          ≤ Real.exp (-(a * t + (k : ℝ) ^ 2 - 1)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = E * (e * Real.exp (-(k : ℝ) ^ 2)) := by
            rw [hE_def, he_def,
              show -(a * t + (k : ℝ) ^ 2 - 1) = -(a * t) + (1 + -(k : ℝ) ^ 2) by ring,
              Real.exp_add, Real.exp_add]
        _ = g k := by simp only [hg_def, hk, if_false]; ring
  have htsum_le : heatTrace1D ν t L ≤ ∑' k : ℤ, g k := by
    unfold heatTrace1D
    exact hf.tsum_le_tsum hpt hg_summable
  have hg_even : Function.Even g := by
    intro k
    by_cases hk : k = 0
    · simp [hg_def, hk]
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      simp [hg_def, hk, hnk]
  have hg_tsum : (∑' k : ℤ, g k) = 1 + 2 * (e * E *
      (∑' n : ℕ+, Real.exp (-((n : ℝ)) ^ 2))) := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hg_even hg_summable]
    simp only [hg_def, if_pos rfl]
    congr 1
    have hpnat : (∑' n : ℕ+, g (n : ℤ)) =
        ∑' n : ℕ+, e * E * Real.exp (-((n : ℝ)) ^ 2) := by
      refine tsum_congr fun n => ?_
      have hn0 : (n : ℤ) ≠ 0 := ne_of_gt (by exact_mod_cast n.property)
      simp only [hg_def, hn0, if_false]
      congr 1
    rw [hpnat, tsum_mul_left, two_smul]
    ring
  have hbound : (∑' k : ℤ, g k) ≤ 1 + (2 * e) * E := by
    rw [hg_tsum]
    have hP := tsum_pnat_exp_neg_sq_le_one
    have heE : (0:ℝ) ≤ e * E := mul_nonneg hepos.le hEpos.le
    nlinarith [hP, heE]
  linarith [htsum_le, hbound]

/-- **Two-sided 1D decay:** `2·exp(-a t) ≤ heatTrace1D - 1 ≤ 2e·exp(-a t)`
with `a = 4π²ν/L²`, lower for all `t > 0`, upper for `t ≥ L²/(4π²ν)`. -/
theorem heatTrace1D_excess_two_sided {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L)
    (hreg : L ^ 2 / (4 * Real.pi ^ 2 * ν) ≤ t) :
    2 * Real.exp (-(spectralRate ν L * t)) ≤ heatTrace1D ν t L - 1 ∧
    heatTrace1D ν t L - 1 ≤
      (2 * Real.exp 1) * Real.exp (-(spectralRate ν L * t)) :=
  ⟨heatTrace1D_excess_lower hν ht hL, heatTrace1D_excess_upper hν ht hL hreg⟩

/-- **Two-sided 3D decay for the periodic heat trace:**
with `a = 4π²ν/L²`, in the regime `t ≥ L²/(4π²ν)`,

  `6 · exp(-a t) ≤ heatTrace3D ν t L - 1 ≤ 2e(3 + 6e + 4e²) · exp(-a t)`.

Pinned: `c' = 6`, `C = 2e(3 + 6e + 4e²)`, rate `c = a`. -/
theorem heatTrace3D_excess_two_sided {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L)
    (hreg : L ^ 2 / (4 * Real.pi ^ 2 * ν) ≤ t) :
    6 * Real.exp (-(spectralRate ν L * t)) ≤ heatTrace3D ν t L - 1 ∧
    heatTrace3D ν t L - 1 ≤
      (2 * Real.exp 1 * (3 + 6 * Real.exp 1 + 4 * (Real.exp 1) ^ 2)) *
        Real.exp (-(spectralRate ν L * t)) := by
  obtain ⟨hlo, hhi⟩ := heatTrace1D_excess_two_sided hν ht hL hreg
  set x : ℝ := heatTrace1D ν t L - 1 with hx_def
  set E : ℝ := Real.exp (-(spectralRate ν L * t)) with hE_def
  set e : ℝ := Real.exp 1 with he_def
  have hEpos : 0 < E := Real.exp_pos _
  have hEle : E ≤ 1 := by
    rw [hE_def, Real.exp_le_one_iff]
    have ha : 0 < spectralRate ν L * t :=
      mul_pos (spectralRate_pos hν hL) ht
    linarith
  have hepos : 0 < e := Real.exp_pos _
  have he2 : (2 : ℝ) ≤ e := exp_one_ge_two
  have hx_lo : 2 * E ≤ x := hlo
  have hx_hi : x ≤ (2 * e) * E := hhi
  have hx_nonneg : (0 : ℝ) ≤ x := by linarith [hEpos]
  have hx_le : x ≤ 2 * e := by nlinarith [hx_hi, hEpos, hEle, hepos]
  have hcube : heatTrace3D ν t L - 1 = x * (3 + 3 * x + x ^ 2) := by
    unfold heatTrace3D
    rw [hx_def]
    ring
  constructor
  · rw [hcube]
    have hfactor : (3 : ℝ) ≤ 3 + 3 * x + x ^ 2 := by nlinarith [hx_nonneg, sq_nonneg x]
    calc 6 * E = (2 * E) * 3 := by ring
      _ ≤ x * (3 + 3 * x + x ^ 2) :=
          mul_le_mul hx_lo hfactor (by norm_num) hx_nonneg
  · rw [hcube]
    have hx2 : x ^ 2 ≤ (2 * e) ^ 2 := by
      exact pow_le_pow_left₀ hx_nonneg hx_le 2
    have hfactor : 3 + 3 * x + x ^ 2 ≤ 3 + 6 * e + 4 * e ^ 2 := by nlinarith
    calc x * (3 + 3 * x + x ^ 2)
        ≤ x * (3 + 6 * e + 4 * e ^ 2) :=
          mul_le_mul_of_nonneg_left hfactor hx_nonneg
      _ ≤ ((2 * e) * E) * (3 + 6 * e + 4 * e ^ 2) :=
          mul_le_mul_of_nonneg_right hx_hi (by nlinarith [hepos])
      _ = (2 * e * (3 + 6 * e + 4 * e ^ 2)) * E := by ring

/-!
## Sharp All-Time Two-Sided Decay, Rational Dual-Regime Tightening, and Asymptotic Optimality

Using the exact quadratic-to-linear lower bound `n² ≥ 1 + 3 (n - 1)` for `n ≥ 1` (exact at
BOTH `n = 1` and `n = 2`, strict for `n ≥ 3`):
- **All-time strict two-sided 1D envelope (`heatTrace1D_excess_sharp_all_time`)**: for ALL
  `ν, t, L > 0` (no `a t ≥ 1` threshold required),
  `2 exp(-a t) + 2 exp(-4 a t) < heatTrace1D ν t L - 1 < (2 / (1 - exp(-3 a t))) exp(-a t)`.
- **Dual-regime rational sharpening (`a t ≥ 1`)**:
  - 1D: `2 exp(-a t) < heatTrace1D - 1 < (16 / 7) exp(-a t)` (`2.286` vs `2e ≈ 5.437`, `2.38×` tighter);
  - 3D: `6 exp(-a t) < heatTrace3D - 1 < (6064 / 343) exp(-a t)` (`17.68` vs `265.72`, `15.03×` tighter).
- **Exact asymptotic optimality (`heatTrace1D_excess_asymptotic_sharp`,
  `heatTrace3D_excess_asymptotic_sharp`)**:
  `(heatTrace1D - 1) / exp(-a t) → 2` and `(heatTrace3D - 1) / exp(-a t) → 6` as `t → ∞`,
  certifying `2` and `6` as the exact sharp infimum constants (strictly unattained at every
  finite `t > 0`, approached in the limit `t → ∞`).
-/

/-- Exact `ℕ+` representation of the 1D periodic heat-trace excess:
`heatTrace1D ν t L - 1 = 2 * ∑' n : ℕ+, exp(-(spectralRate ν L * t) * n²)`. -/
theorem heatTrace1D_sub_one_eq_two_tsum_pnat {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    heatTrace1D ν t L - 1 =
      2 * ∑' n : ℕ+, Real.exp (-(spectralRate ν L * t) * ((n : ℝ)) ^ 2) := by
  set c : ℝ := 4 * Real.pi ^ 2 * ν * t / L ^ 2 with hc_def
  have hc : 0 < c := by positivity
  have hcrate : c = spectralRate ν L * t := by
    rw [hc_def]; unfold spectralRate; ring
  have hf : Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) :=
    summable_exp_neg_mul_int_sq hc
  have heven : Function.Even (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := by
    intro k; simp
  have htsum := tsum_int_eq_zero_add_two_mul_tsum_pnat heven hf
  have h0 : Real.exp (-c * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  have hht : heatTrace1D ν t L = ∑' k : ℤ, Real.exp (-c * (k : ℝ) ^ 2) := rfl
  rw [hht, htsum, h0, two_smul]
  have hcongr : (∑' n : ℕ+, Real.exp (-c * (((n : ℤ) : ℝ)) ^ 2)) =
      ∑' n : ℕ+, Real.exp (-(spectralRate ν L * t) * ((n : ℝ)) ^ 2) := by
    refine tsum_congr fun n => ?_
    rw [hcrate]; simp
  rw [hcongr]
  ring

/-- **Sharp all-time strict two-sided 1D periodic heat-trace excess bound**:
for ALL `ν, t, L > 0`, letting `u = spectralRate ν L * t`,
`2 exp(-u) + 2 exp(-4 u) < heatTrace1D ν t L - 1 < (2 / (1 - exp(-3 u))) exp(-u)`.
Strict on BOTH sides at every finite `t > 0`, sharpening both the `2 e` dual-regime bound
and the `n² ≥ n` geometric bound `2 / (1 - exp(-u))`. -/
theorem heatTrace1D_excess_sharp_all_time {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) :
    2 * Real.exp (-(spectralRate ν L * t)) + 2 * Real.exp (-(4 * (spectralRate ν L * t))) <
        heatTrace1D ν t L - 1 ∧
      heatTrace1D ν t L - 1 <
        (2 / (1 - Real.exp (-(3 * (spectralRate ν L * t))))) *
          Real.exp (-(spectralRate ν L * t)) := by
  set u : ℝ := spectralRate ν L * t with hu_def
  have hu : 0 < u := mul_pos (spectralRate_pos hν hL) ht
  rw [heatTrace1D_sub_one_eq_two_tsum_pnat hν ht hL]
  have hfsumm : Summable (fun n : ℕ+ => Real.exp (-u * ((n : ℝ)) ^ 2)) := by
    have hz : Summable (fun k : ℤ => Real.exp (-u * (k : ℝ) ^ 2)) :=
      summable_exp_neg_mul_int_sq hu
    exact hz.comp_injective (show Function.Injective (fun n : ℕ+ => (n : ℤ)) from
      fun a b h => PNat.coe_injective (Int.ofNat.inj h))
  constructor
  · -- Strict lower bound from the n = 1, 2, 3 modes.
    let s3 : Finset ℕ+ := {(1 : ℕ+), (2 : ℕ+), (3 : ℕ+)}
    have hle : ∑ n ∈ s3, Real.exp (-u * ((n : ℝ)) ^ 2) ≤
        ∑' n : ℕ+, Real.exp (-u * ((n : ℝ)) ^ 2) :=
      hfsumm.sum_le_tsum s3 (fun n _ => (Real.exp_pos _).le)
    have hsum3 : ∑ n ∈ s3, Real.exp (-u * ((n : ℝ)) ^ 2) =
        Real.exp (-u) + Real.exp (-(4 * u)) + Real.exp (-(9 * u)) := by
      dsimp only [s3]
      have h12 : (1 : ℕ+) ∉ ({(2 : ℕ+), (3 : ℕ+)} : Finset ℕ+) := by decide
      have h23 : (2 : ℕ+) ∉ ({(3 : ℕ+)} : Finset ℕ+) := by decide
      rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
      have h1 : Real.exp (-u * (((1 : ℕ+) : ℝ)) ^ 2) = Real.exp (-u) := by
        congr 1; simp [show ((1 : ℕ+) : ℕ) = 1 from rfl]
      have h2 : Real.exp (-u * (((2 : ℕ+) : ℝ)) ^ 2) = Real.exp (-(4 * u)) := by
        congr 1; simp [show ((2 : ℕ+) : ℕ) = 2 from rfl]; ring
      have h3 : Real.exp (-u * (((3 : ℕ+) : ℝ)) ^ 2) = Real.exp (-(9 * u)) := by
        congr 1; simp [show ((3 : ℕ+) : ℕ) = 3 from rfl]; ring
      rw [h1, h2, h3]
      ring
    have h3pos : 0 < Real.exp (-(9 * u)) := Real.exp_pos _
    linarith
  · -- Strict upper bound via n² ≥ 1 + 3(n - 1) (exact at n = 1, 2; strict at n = 3).
    set r : ℝ := Real.exp (-(3 * u)) with hr_def
    have hr_nn : 0 ≤ r := (Real.exp_pos _).le
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    let g : ℕ+ → ℝ := fun n => Real.exp (-u) * r ^ ((n : ℕ) - 1)
    have hg_summ : Summable g := by
      have hgeom : Summable (fun k : ℕ => Real.exp (-u) * r ^ k) :=
        (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
      have hinj : Function.Injective (fun n : ℕ+ => (n : ℕ) - 1) := by
        intro a b hab
        dsimp only at hab
        have ha : 1 ≤ (a : ℕ) := a.property
        have hb : 1 ≤ (b : ℕ) := b.property
        exact PNat.coe_injective (by omega)
      exact hgeom.comp_injective hinj
    have hg_tsum : ∑' n : ℕ+, g n = Real.exp (-u) / (1 - r) := by
      let e : ℕ+ ≃ ℕ :=
        { toFun := fun n => (n : ℕ) - 1
          invFun := fun k => ⟨k + 1, Nat.succ_pos k⟩
          left_inv := fun n => by
            apply PNat.eq
            have hn : 1 ≤ (n : ℕ) := n.property
            dsimp; omega
          right_inv := fun k => Nat.add_sub_cancel k 1 }
      have hcomp : ∑' n : ℕ+, g n = ∑' k : ℕ, Real.exp (-u) * r ^ k := by
        rw [← Equiv.tsum_eq e (fun k => Real.exp (-u) * r ^ k)]
        rfl
      rw [hcomp, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1]
      ring
    have hpt_le : ∀ n : ℕ+, Real.exp (-u * ((n : ℝ)) ^ 2) ≤ g n := by
      intro n
      have hquad : 1 + 3 * (((n : ℕ) - 1 : ℕ) : ℝ) ≤ ((n : ℝ)) ^ 2 := by
        have hsub : (((n : ℕ) - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub n.property
        rw [hsub]
        have hpos : 1 ≤ (n : ℕ) := n.property
        have hnat : (n : ℕ) = 1 ∨ 2 ≤ (n : ℕ) := by omega
        rcases hnat with h1 | h2
        · have : (n : ℝ) = 1 := by exact_mod_cast h1
          rw [this]; norm_num
        · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
          nlinarith
      have hpow : g n = Real.exp (-u * (1 + 3 * (((n : ℕ) - 1 : ℕ) : ℝ))) := by
        simp only [g, hr_def, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      rw [hpow]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hpt_lt3 : Real.exp (-u * (((⟨3, by omega⟩ : ℕ+) : ℝ)) ^ 2) < g ⟨3, by omega⟩ := by
      have hpow : g ⟨3, by omega⟩ = Real.exp (-u * 7) := by
        simp only [g, hr_def, PNat.mk_coe, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; norm_num; ring
      rw [hpow]
      apply Real.exp_lt_exp.mpr
      simp only [Nat.cast_ofNat]
      nlinarith
    have hstrict : ∑' n : ℕ+, Real.exp (-u * ((n : ℝ)) ^ 2) < ∑' n : ℕ+, g n :=
      Summable.tsum_lt_tsum (i := ⟨3, by omega⟩) hpt_le hpt_lt3 hfsumm hg_summ
    rw [hg_tsum] at hstrict
    have hrewrite : (2 / (1 - r)) * Real.exp (-u) = 2 * (Real.exp (-u) / (1 - r)) := by ring
    linarith

/-- **Sharpened dual-regime rational 1D bound (`a t ≥ 1`)**:
`2 exp(-a t) < heatTrace1D ν t L - 1 < (16 / 7) exp(-a t)`
(`16 / 7 ≈ 2.286`, sharpening `2 e ≈ 5.437` by `2.38×`). -/
theorem heatTrace1D_excess_sharp_dual_regime {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L)
    (hreg : L ^ 2 / (4 * Real.pi ^ 2 * ν) ≤ t) :
    2 * Real.exp (-(spectralRate ν L * t)) < heatTrace1D ν t L - 1 ∧
      heatTrace1D ν t L - 1 < (16 / 7 : ℝ) * Real.exp (-(spectralRate ν L * t)) := by
  obtain ⟨hlo, hhi⟩ := heatTrace1D_excess_sharp_all_time hν ht hL
  set u : ℝ := spectralRate ν L * t with hu_def
  have hu1 : 1 ≤ u := by
    have hL2 : (0 : ℝ) < L ^ 2 := by positivity
    have hνπ : (0 : ℝ) < 4 * Real.pi ^ 2 * ν := by positivity
    have hreg' : L ^ 2 ≤ t * (4 * Real.pi ^ 2 * ν) := (div_le_iff₀ hνπ).mp hreg
    have hrate : u = (4 * Real.pi ^ 2 * ν * t) / L ^ 2 := by
      rw [hu_def]; unfold spectralRate; ring
    rw [hrate, one_le_div hL2]
    linarith
  have hexp3 : Real.exp (-(3 * u)) ≤ 1 / 8 := by
    have h1 : Real.exp (-(3 * u)) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (8 : ℝ) ≤ Real.exp 3 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := exp_one_ge_two
      have hpow : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he2 3
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      exact hpow
    have h3 : Real.exp (-3) ≤ 1 / 8 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2
    exact h1.trans h3
  have hden_ge : (7 / 8 : ℝ) ≤ 1 - Real.exp (-(3 * u)) := by linarith
  have hcoeff : 2 / (1 - Real.exp (-(3 * u))) ≤ 16 / 7 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - Real.exp (-(3 * u)))]
    linarith
  refine ⟨by linarith [Real.exp_pos (-(4 * u))], ?_⟩
  have hEpos : 0 < Real.exp (-u) := Real.exp_pos _
  have hmul : (2 / (1 - Real.exp (-(3 * u)))) * Real.exp (-u) ≤ (16 / 7 : ℝ) * Real.exp (-u) :=
    mul_le_mul_of_nonneg_right hcoeff hEpos.le
  linarith

/-- **Sharpened dual-regime rational 3D bound (`a t ≥ 1`)**:
`6 exp(-a t) < heatTrace3D ν t L - 1 < (6064 / 343) exp(-a t)`
(`6064 / 343 ≈ 17.68`, sharpening `2e(3 + 6e + 4e²) ≈ 265.72` by `15.03×`). -/
theorem heatTrace3D_excess_sharp_dual_regime {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L)
    (hreg : L ^ 2 / (4 * Real.pi ^ 2 * ν) ≤ t) :
    6 * Real.exp (-(spectralRate ν L * t)) < heatTrace3D ν t L - 1 ∧
      heatTrace3D ν t L - 1 < (6064 / 343 : ℝ) * Real.exp (-(spectralRate ν L * t)) := by
  obtain ⟨hlo, hhi⟩ := heatTrace1D_excess_sharp_dual_regime hν ht hL hreg
  set x : ℝ := heatTrace1D ν t L - 1 with hx_def
  set E : ℝ := Real.exp (-(spectralRate ν L * t)) with hE_def
  have hEpos : 0 < E := Real.exp_pos _
  have hu1 : 1 ≤ spectralRate ν L * t := by
    have hL2 : (0 : ℝ) < L ^ 2 := by positivity
    have hνπ : (0 : ℝ) < 4 * Real.pi ^ 2 * ν := by positivity
    have hreg' : L ^ 2 ≤ t * (4 * Real.pi ^ 2 * ν) := (div_le_iff₀ hνπ).mp hreg
    have hrate : spectralRate ν L * t = (4 * Real.pi ^ 2 * ν * t) / L ^ 2 := by
      unfold spectralRate; ring
    rw [hrate, one_le_div hL2]
    linarith
  have hE_le_half : E ≤ 1 / 2 := by
    have h1 : E ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) exp_one_ge_two
    exact h1.trans h2
  have hx_pos : 0 < x := by linarith
  have hx_le : x < 8 / 7 := by nlinarith
  have hcube : heatTrace3D ν t L - 1 = x * (3 + 3 * x + x ^ 2) := by
    unfold heatTrace3D; rw [hx_def]; ring
  rw [hcube]
  constructor
  · have hfac : (3 : ℝ) < 3 + 3 * x + x ^ 2 := by nlinarith
    nlinarith
  · have hfac : 3 + 3 * x + x ^ 2 < 379 / 49 := by nlinarith
    have h1 : x * (3 + 3 * x + x ^ 2) < x * (379 / 49) :=
      mul_lt_mul_of_pos_left hfac hx_pos
    have h2 : x * (379 / 49) < ((16 / 7 : ℝ) * E) * (379 / 49) :=
      mul_lt_mul_of_pos_right hhi (by norm_num)
    linarith

/-- **Exact asymptotic optimality of the 1D leading constant `2`**:
`(heatTrace1D ν t L - 1) / exp(-(spectralRate ν L * t)) → 2` as `t → ∞`. -/
theorem heatTrace1D_excess_asymptotic_sharp {ν L : ℝ} (hν : 0 < ν) (hL : 0 < L) :
    Filter.Tendsto
      (fun t => (heatTrace1D ν t L - 1) / Real.exp (-(spectralRate ν L * t)))
      Filter.atTop (nhds 2) := by
  have ha : 0 < spectralRate ν L := spectralRate_pos hν hL
  have hlo : ∀ᶠ t : ℝ in Filter.atTop,
      (2 : ℝ) ≤ (heatTrace1D ν t L - 1) / Real.exp (-(spectralRate ν L * t)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [le_div_iff₀ (Real.exp_pos _)]
    exact heatTrace1D_excess_lower hν ht hL
  have hhi : ∀ᶠ t : ℝ in Filter.atTop,
      (heatTrace1D ν t L - 1) / Real.exp (-(spectralRate ν L * t)) ≤
        2 / (1 - Real.exp (-(3 * (spectralRate ν L * t)))) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [div_le_iff₀ (Real.exp_pos _)]
    exact (heatTrace1D_excess_sharp_all_time hν ht hL).2.le
  have hexp0 : Filter.Tendsto (fun t : ℝ => Real.exp (-(3 * (spectralRate ν L * t))))
      Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun t : ℝ => -(3 * (spectralRate ν L * t)))
        Filter.atTop Filter.atBot := by
      have hmul : Filter.Tendsto (fun t : ℝ => (3 * spectralRate ν L) * t)
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id
      have hneg' := Filter.tendsto_neg_atTop_atBot.comp hmul
      refine hneg'.congr fun t => ?_
      simp [Function.comp]; ring
    exact Real.tendsto_exp_atBot.comp hneg
  have hlim_hi : Filter.Tendsto
      (fun t : ℝ => 2 / (1 - Real.exp (-(3 * (spectralRate ν L * t)))))
      Filter.atTop (nhds 2) := by
    have hden : Filter.Tendsto (fun t : ℝ => 1 - Real.exp (-(3 * (spectralRate ν L * t))))
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hexp0
    have hdiv := (tendsto_const_nhds (x := (2 : ℝ))).div hden (by norm_num)
    rw [sub_zero, div_one] at hdiv
    exact hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlo hhi

/-- **Exact asymptotic optimality of the 3D leading constant `6`**:
`(heatTrace3D ν t L - 1) / exp(-(spectralRate ν L * t)) → 6` as `t → ∞`. -/
theorem heatTrace3D_excess_asymptotic_sharp {ν L : ℝ} (hν : 0 < ν) (hL : 0 < L) :
    Filter.Tendsto
      (fun t => (heatTrace3D ν t L - 1) / Real.exp (-(spectralRate ν L * t)))
      Filter.atTop (nhds 6) := by
  have ha : 0 < spectralRate ν L := spectralRate_pos hν hL
  have h1d := heatTrace1D_excess_asymptotic_sharp hν hL
  have hE0 : Filter.Tendsto (fun t : ℝ => Real.exp (-(spectralRate ν L * t)))
      Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun t : ℝ => -(spectralRate ν L * t))
        Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id)
    exact Real.tendsto_exp_atBot.comp hneg
  have hx0 : Filter.Tendsto (fun t : ℝ => heatTrace1D ν t L - 1) Filter.atTop (nhds 0) := by
    have hprod := h1d.mul hE0
    rw [mul_zero] at hprod
    refine hprod.congr fun t => ?_
    exact div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have hpoly : Filter.Tendsto
      (fun t : ℝ => 3 + 3 * (heatTrace1D ν t L - 1) + (heatTrace1D ν t L - 1) ^ 2)
      Filter.atTop (nhds 3) := by
    have h1 := (tendsto_const_nhds (x := (3 : ℝ))).add
      ((tendsto_const_nhds (x := (3 : ℝ))).mul hx0)
    have h2 := h1.add (hx0.pow 2)
    simpa using h2
  have hprod := h1d.mul hpoly
  have h6 : (2 : ℝ) * 3 = 6 := by norm_num
  rw [h6] at hprod
  refine hprod.congr fun t => ?_
  unfold heatTrace3D
  field_simp [(Real.exp_pos _).ne']
  ring

end Navier.Analysis.PeriodicHeatKernelDecayBounds
