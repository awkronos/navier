import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact algebraic consumer of the damped-window estimate in
`Navier.Analysis.PhysicalPeriodicHighEnergyWindow`. A spatially periodic
carrier need not return in time. The return (or subsolution endpoint
inequality) is a separate hypothesis, with explicit dependence on the
same window's coefficient and source bounds. -/
namespace Navier.Analysis.PeriodicWindowPin

/-- Return and a strict affine contraction force exactly this ceiling.
The converse witnesses sharpness of the certificate as a scalar bound. -/
theorem return_ceiling_iff {q x E : ℝ} (hq : q < 1) :
    x ≤ q*x + (1-q)*E ↔ x ≤ E := by
  have hpos : 0 < 1-q := sub_pos.mpr hq
  constructor
  · intro h
    by_contra! h'
    have ht := mul_pos hpos (sub_pos.mpr h')
    nlinarith only [h, ht]
  · intro h
    have ht := mul_nonneg hpos.le (sub_nonneg.mpr h)
    nlinarith only [ht]

/-- Any strict upper affine period map with a return has the exact
noise/forcing ceiling Δ/(1-q). It need not be an equality trajectory. -/
theorem forced_return_bound {q x y Δ : ℝ} (hq : q < 1)
    (hreturn : x ≤ y) (hstep : y ≤ q*x + Δ) :
    x ≤ Δ/(1-q) := by
  have hp : 0 < 1-q := sub_pos.mpr hq
  apply (le_div_iff₀ hp).2
  have h := hreturn.trans hstep
  nlinarith only [h]

/-- An endpoint return gives an envelope over the *whole* interval only
when the same damped comparison is available over the whole interval. -/
theorem damped_window_return_ceiling {Y : ℝ → ℝ} {a b c E : ℝ}
    (hab : a < b) (hc : 0 < c) (hreturn : Y a ≤ Y b)
    (hcompare : ∀ t ∈ Set.Icc a b,
      Y t ≤ Real.exp (-c*(t-a))*Y a + (1-Real.exp (-c*(t-a)))*E) :
    ∀ t ∈ Set.Icc a b, Y t ≤ E := by
  have hq : Real.exp (-c*(b-a)) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (sub_pos.mpr hab)
  have hstart : Y a ≤ E :=
    (return_ceiling_iff hq).1 (hreturn.trans (hcompare b ⟨hab.le, le_rfl⟩))
  intro t ht
  have ht0 := (Real.exp_pos (-c*(t-a))).le
  calc
    Y t ≤ _ := hcompare t ht
    _ ≤ Real.exp (-c*(t-a))*E + (1-Real.exp (-c*(t-a)))*E :=
      add_le_add_left (mul_le_mul_of_nonneg_left hstart ht0) _
    _ = E := by ring

/-- Even a single damped Fourier amplitude already obstructs inferring a
temporal return just from spatial periodicity. -/
theorem damped_nonzero_mode_no_return {c T a : ℝ} (hc : 0 < c)
    (hT : 0 < T) (ha : a ≠ 0) :
    Real.exp (-c*T)*a ≠ a := by
  have hq : Real.exp (-c*T) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hT)
  intro h
  have hprod : (Real.exp (-c*T)-1)*a = 0 := by linarith
  exact (ne_of_lt (sub_neg.mpr hq)) ((mul_eq_zero.mp hprod).resolve_right ha)

/-- Specialize to the sharper two-source cutoff comparison on the actual
positive-time Navier window. The analytic window premises are not inferred
from a repeat observation. -/
theorem spectral_window_return_ceiling {Y : ℝ → ℝ} {a b mu N R H : ℝ}
    (hab : a < b) (hmu : 0 < mu) (hN : 0 < N) (hreturn : Y a ≤ Y b)
    (hcompare : ∀ t ∈ Set.Icc a b,
      Y t ≤ Real.exp (-(2*mu*N^2)*(t-a))*Y a +
        (min ((8/N)*R^2*H) ((8/(N^2*(1+N)))*R*H^2)/(2*mu*N^2)) *
          (1-Real.exp (-(2*mu*N^2)*(t-a)))) :
    ∀ t ∈ Set.Icc a b,
      Y t ≤ min ((8/N)*R^2*H) ((8/(N^2*(1+N)))*R*H^2)/(2*mu*N^2) := by
  apply damped_window_return_ceiling hab (show 0 < 2*mu*N^2 by positivity) hreturn
  intro t ht
  simpa only [mul_comm (1-Real.exp (-(2*mu*N^2)*(t-a)))] using hcompare t ht

end Navier.Analysis.PeriodicWindowPin

#print axioms Navier.Analysis.PeriodicWindowPin.return_ceiling_iff
#print axioms Navier.Analysis.PeriodicWindowPin.forced_return_bound
#print axioms Navier.Analysis.PeriodicWindowPin.damped_window_return_ceiling
#print axioms Navier.Analysis.PeriodicWindowPin.damped_nonzero_mode_no_return

#print axioms Navier.Analysis.PeriodicWindowPin.spectral_window_return_ceiling
