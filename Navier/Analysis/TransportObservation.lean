import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Finite tracer observability and diffusion-limited spectral selection

For calibrated local gradients, the linear observation map identifies transport
only under an injectivity condition. Two-tracer inversion has a determinant
condition and explicit stability bound. Separately, under the scalar uniform
amplitude/noise diffusion model, the information shape has a unique optimal
radial scale. These contracts do not infer missing observations or prove
physical wind from RGB frames. -/

open scoped BigOperators

namespace Navier.Analysis.TransportObservation

def observe {m d : ℕ} (G : Fin m → Fin d → ℝ) (u : Fin d → ℝ) : Fin m → ℝ :=
  fun i => ∑ j, G i j * u j

theorem observe_sub {m d : ℕ} (G : Fin m → Fin d → ℝ) (u v : Fin d → ℝ) :
    observe G (u-v) = observe G u - observe G v := by
  funext i
  simp only [observe, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem observe_injective_of_trivial_null {m d : ℕ} (G : Fin m → Fin d → ℝ)
    (h : ∀ z : Fin d → ℝ, observe G z = 0 → z = 0) : Function.Injective (observe G) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply h
  rw [observe_sub, huv, sub_self]

theorem observe_not_injective_of_null {m d : ℕ} (G : Fin m → Fin d → ℝ)
    (z : Fin d → ℝ) (hz : z ≠ 0) (hG : observe G z = 0) :
    ¬ Function.Injective (observe G) := by
  intro h
  apply hz
  apply h
  rw [hG]
  funext i
  simp [observe]

theorem observe_injective_of_independent_columns {m d : ℕ} (G : Fin m → Fin d → ℝ)
    (h : LinearIndependent ℝ (fun j : Fin d => fun i : Fin m => G i j)) :
    Function.Injective (observe G) := by
  apply observe_injective_of_trivial_null
  intro z hz
  have hsum : (∑ j : Fin d, z j • (fun i : Fin m => G i j)) = 0 := by
    funext i
    simpa [observe, smul_eq_mul, mul_comm] using congrFun hz i
  funext j
  exact (Fintype.linearIndependent_iff.mp h z hsum) j

theorem two_tracer_unique {a b c d x y x' y' : ℝ}
    (hdet : a*d-b*c ≠ 0)
    (h₁ : a*x+b*y = a*x'+b*y') (h₂ : c*x+d*y = c*x'+d*y') :
    x=x' ∧ y=y' := by
  have hx : (a*d-b*c)*(x-x') = 0 := by linear_combination d*h₁-b*h₂
  have hy : (a*d-b*c)*(y-y') = 0 := by linear_combination a*h₂-c*h₁
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet),
         sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdet)⟩

theorem two_tracer_error_exact {a b c d x y x' y' e₁ e₂ : ℝ}
    (hdet : a*d-b*c ≠ 0)
    (h₁ : a*x+b*y-(a*x'+b*y') = e₁)
    (h₂ : c*x+d*y-(c*x'+d*y') = e₂) :
    x-x' = (d*e₁-b*e₂)/(a*d-b*c) ∧
    y-y' = (a*e₂-c*e₁)/(a*d-b*c) := by
  constructor
  · apply (eq_div_iff hdet).2
    linear_combination d*h₁-b*h₂
  · apply (eq_div_iff hdet).2
    linear_combination a*h₂-c*h₁

theorem two_tracer_error_bound {a b c d x y x' y' e₁ e₂ : ℝ}
    (hdet : a*d-b*c ≠ 0)
    (h₁ : a*x+b*y-(a*x'+b*y') = e₁)
    (h₂ : c*x+d*y-(c*x'+d*y') = e₂) :
    |x-x'| ≤ (|d| * |e₁| + |b| * |e₂|) / |a*d-b*c| ∧
    |y-y'| ≤ (|a| * |e₂| + |c| * |e₁|) / |a*d-b*c| := by
  obtain ⟨hx,hy⟩ := two_tracer_error_exact hdet h₁ h₂
  constructor
  · rw [hx, abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    simpa [abs_mul, abs_neg] using abs_sub_le (d*e₁) 0 (b*e₂)
  · rw [hy, abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    simpa [abs_mul, abs_neg] using abs_sub_le (a*e₂) 0 (c*e₁)

theorem information_shape_le (x : ℝ) :
    x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h : x ≤ Real.exp (x - 1) := by
    linarith [Real.add_one_le_exp (x - 1)]
  calc
    _ ≤ Real.exp (x - 1) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
      ring

theorem information_shape_lt (x : ℝ) (hx : x ≠ 1) :
    x * Real.exp (-x) < Real.exp (-1) := by
  have h : x < Real.exp (x - 1) := by
    linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hx)]
  calc
    _ < Real.exp (x - 1) * Real.exp (-x) :=
      mul_lt_mul_of_pos_right h (Real.exp_pos _)
    _ = Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- For a = 2κΔt > 0 and s = |k|², s*exp(-a*s)
is maximized at s = 1/a. The directional information tensor additionally
depends on k/|k|; this is the scalar radial weight only. -/
theorem diffusion_limited_scale_max (a s : ℝ) (ha : 0 < a) :
    s * Real.exp (-(a * s)) ≤ (1 / a) * Real.exp (-1) := by
  apply le_of_mul_le_mul_left _ ha
  calc
    a * (s * Real.exp (-(a * s))) =
        (a * s) * Real.exp (-(a * s)) := by ring
    _ ≤ Real.exp (-1) := information_shape_le (a * s)
    _ = a * ((1 / a) * Real.exp (-1)) := by
      field_simp

theorem diffusion_limited_scale_strict (a s : ℝ) (ha : 0 < a)
    (hs : s ≠ 1 / a) :
    s * Real.exp (-(a * s)) < (1 / a) * Real.exp (-1) := by
  have h : a * s ≠ 1 := by
    intro heq
    apply hs
    apply (eq_div_iff ha.ne').mpr
    linarith
  apply lt_of_mul_lt_mul_left _ ha.le
  calc
    a * (s * Real.exp (-(a * s))) =
        (a * s) * Real.exp (-(a * s)) := by ring
    _ < Real.exp (-1) := information_shape_lt (a * s) h
    _ = a * ((1 / a) * Real.exp (-1)) := by
      field_simp

theorem diffusion_limited_scale_eq_iff (a s : ℝ) (ha : 0 < a) :
    s * Real.exp (-(a * s)) = (1 / a) * Real.exp (-1) ↔ s = 1 / a := by
  constructor
  · intro h
    by_contra hs
    exact (ne_of_lt (diffusion_limited_scale_strict a s ha hs)) h
  · intro hs
    subst s
    have h : a * (1 / a) = 1 := by field_simp
    rw [h]

end Navier.Analysis.TransportObservation
