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

end Navier.Analysis.PeriodicHeatKernelDecayBounds
