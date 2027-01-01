import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Navier.Analysis.CutGap

open scoped BigOperators
variable {V E : Type*} [Fintype V] [Fintype E]

def mass (m : V → ℝ) (S : V → Bool) : ℝ :=
  ∑ v, if S v then m v else 0

def cut (w : E → ℝ) (u v : E → V) (S : V → Bool) : ℝ :=
  ∑ e, if S (u e) ≠ S (v e) then w e else 0

def field (S : V → Bool) (a b : ℝ) (v : V) : ℝ :=
  if S v then b else -a

theorem weighted_mean (m : V → ℝ) (S : V → Bool) (a b : ℝ) :
    (∑ v, m v * field S a b v) = b * mass m S - a * mass m (fun v => !(S v)) := by
  classical
  simp only [mass, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold field
  by_cases h : S i = true
  · simp [h] <;> ring
  · have hh : S i = false := Bool.eq_false_of_not_eq_true h
    simp [hh] <;> ring

theorem weighted_square (m : V → ℝ) (S : V → Bool) (a b : ℝ) :
    (∑ v, m v * field S a b v ^ 2) =
      b ^ 2 * mass m S + a ^ 2 * mass m (fun v => !(S v)) := by
  classical
  simp only [mass, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold field
  by_cases h : S i = true
  · simp [h] <;> ring
  · have hh : S i = false := Bool.eq_false_of_not_eq_true h
    simp [hh] <;> ring

theorem cut_energy (w : E → ℝ) (u v : E → V) (S : V → Bool) (a b : ℝ) :
    (∑ e, w e * (field S a b (u e) - field S a b (v e)) ^ 2) =
      (a+b)^2 * cut w u v S := by
  classical
  simp only [cut, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  cases hu : S (u i) <;> cases hv : S (v i) <;> simp [field,hu,hv] <;> ring

/-- Every mean-zero Poincaré rate is at most the cut Rayleigh quotient.
This bounds the discrete rate, not a nonlinear Navier continuation time. -/
theorem rate_le_cut (m : V → ℝ) (w : E → ℝ) (u v : E → V) (S : V → Bool)
    (g : ℝ) (ha : 0 < mass m S) (hb : 0 < mass m (fun v => !(S v)))
    (hgap : ∀ f : V → ℝ, (∑ v, m v * f v) = 0 →
      g * (∑ v, m v * f v ^ 2) ≤ ∑ e, w e * (f (u e)-f (v e))^2) :
    g ≤ cut w u v S * (mass m S + mass m (fun v => !(S v))) /
      (mass m S * mass m (fun v => !(S v))) := by
  let a := mass m S
  let b := mass m (fun v => !(S v))
  have hm : (∑ v, m v * field S a b v) = 0 := by
    rw [weighted_mean]; change b*a-a*b=0; ring
  have h := hgap (field S a b) hm
  rw [weighted_square, cut_energy] at h
  change g*(b^2*a+a^2*b) ≤ (a+b)^2*cut w u v S at h
  have hp : 0 < a*b := mul_pos ha hb
  have hs : 0 < a+b := add_pos ha hb
  apply (le_div_iff₀ hp).2
  apply (mul_le_mul_iff_right₀ hs).1
  calc
    _ = g*(b^2*a+a^2*b) := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- A cluster contributes its internal variance plus the mass times the
square of its mean offset. Summing over disjoint clusters gives total variance. -/
theorem cluster_variance (m f : V → ℝ) (a b : ℝ)
    (hmean : (∑ i, m i * (f i-a)) = 0) :
    (∑ i, m i*(f i-b)^2) =
      (∑ i, m i*(f i-a)^2) + (a-b)^2 * (∑ i, m i) := by
  calc
    _ = ∑ i, (m i*(f i-a)^2 + (2*(a-b))*(m i*(f i-a)) + (a-b)^2*m i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hmean, mul_zero, add_zero, ← Finset.mul_sum]

/-- A quantitative within/between cluster gap transfer. The cross-energy
certificate may lose ε times the unresolved within-cluster variance. -/
theorem two_scale_gap {W B Di Dc gi gc ε : ℝ}
    (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hIntra : gi*W ≤ Di) (hCross : gc*B-ε*W ≤ Dc) :
    min (gi-ε) gc * (W+B) ≤ Di+Dc := by
  have hl := mul_le_mul_of_nonneg_right (min_le_left (gi-ε) gc) hW
  have hr := mul_le_mul_of_nonneg_right (min_le_right (gi-ε) gc) hB
  nlinarith only [hl,hr,hIntra,hCross]

#print axioms Navier.Analysis.CutGap.weighted_mean
#print axioms Navier.Analysis.CutGap.weighted_square
#print axioms Navier.Analysis.CutGap.cut_energy

#print axioms Navier.Analysis.CutGap.two_scale_gap
#print axioms Navier.Analysis.CutGap.cluster_variance

#print axioms Navier.Analysis.CutGap.rate_le_cut
end Navier.Analysis.CutGap
