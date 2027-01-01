import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # The impulse caused by a temporal trace jump

On each side, pair the state against a fixed scalar observer. The piecewise
regular derivative is not the whole weak derivative: integration by parts
adds the difference of the two traces times the test value. This file does
not construct a Navier solution or prove the pressure annihilation premise
for any particular spatial boundary conditions.
-/

open MeasureTheory Set

namespace Navier.Analysis.TemporalSeamImpulse

/-- Two actual interval integrals surrounding the seam. For endpoint-vanishing
tests, a piecewise derivative must be supplemented by a signed seam impulse. -/
theorem integration_by_parts {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (uL uR duL duR φ dφ : ℝ → ℝ)
    (hcL : ContinuousOn uL (Icc a c)) (hcR : ContinuousOn uR (Icc c b))
    (hL : ∀ t ∈ Ioo a c, HasDerivAt uL (duL t) t)
    (hR : ∀ t ∈ Ioo c b, HasDerivAt uR (duR t) t)
    (hφ : ∀ t, HasDerivAt φ (dφ t) t)
    (ha : φ a = 0) (hb : φ b = 0)
    (hLA : IntervalIntegrable (fun t => duL t * φ t) volume a c)
    (hLB : IntervalIntegrable (fun t => uL t * dφ t) volume a c)
    (hRA : IntervalIntegrable (fun t => duR t * φ t) volume c b)
    (hRB : IntervalIntegrable (fun t => uR t * dφ t) volume c b) :
    -(∫ t in a..c, uL t * dφ t) - (∫ t in c..b, uR t * dφ t) =
      (∫ t in a..c, duL t * φ t) + (∫ t in c..b, duR t * φ t) +
        (uR c - uL c) * φ c := by
  have l := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac
    (f := fun t => uL t * φ t) (hcL.mul (fun t _ => (hφ t).continuousAt.continuousWithinAt))
    (fun t ht => (hL t ht).mul (hφ t)) (hLA.add hLB)
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcb
    (f := fun t => uR t * φ t) (hcR.mul (fun t _ => (hφ t).continuousAt.continuousWithinAt))
    (fun t ht => (hR t ht).mul (hφ t)) (hRA.add hRB)
  rw [intervalIntegral.integral_add hLA hLB, ha, mul_zero, sub_zero] at l
  rw [intervalIntegral.integral_add hRA hRB, hb, mul_zero, zero_sub] at r
  linarith

/-- The normalized polynomial is zero at the outer endpoints and one at the
interior seam: this can detect a jump without observing either endpoint. -/
theorem separating_test {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    ∃ φ dφ : ℝ → ℝ,
      (∀ t, HasDerivAt φ (dφ t) t) ∧ φ a = 0 ∧ φ b = 0 ∧ φ c = 1 := by
  let D : ℝ := (c - a) * (b - c)
  refine ⟨fun t => (t-a)*(b-t) / D, fun t => (1*(b-t)+(t-a)*(-1)) / D,
    ?_, by simp, by simp, ?_⟩
  · intro t
    convert (((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_const t b).sub
      (hasDerivAt_id t))).div_const D using 1 <;> simp [id, Pi.sub_apply]
  · exact div_self (ne_of_gt (mul_pos (sub_pos.mpr hac) (sub_pos.mpr hcb)))

/-- A probe that annihilates every admissible pressure-gradient contribution
cannot hide a nonzero jump in this reading as pressure. The premise is what
a divergence-free spatial test supplies after spatial integration by parts,
assuming boundary terms vanish. -/
theorem pressure_blind_obstruction {jump value measuredPressure : ℝ}
    (hvalue : value = 1) (hpressure : measuredPressure = 0)
    (hmatch : jump * value = measuredPressure) : jump = 0 := by
  simpa [hvalue, hpressure] using hmatch

end Navier.Analysis.TemporalSeamImpulse
