import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# X¹-weight heat-kernel smoothing (leaf toward a weaker `SourceL1X1` replacement)

`SourceL1X1` (X¹-weighted source in `L¹_{ξ,t}`) is false for the linked box
(`not_forall_actualLinkedBox_sourceL1X1`). Pointwise,
`‖ξ‖ e^{-ν‖ξ‖²τ} ≤ (e^{-1}/(2ντ))^{1/2}`, so the X¹ Duhamel bound is controlled by
the X⁰-weighted source convolved with `τ^{-1/2}`; a source in `L^p_t(X⁰)`, `p > 2`,
is the natural weaker norm. This file proves the kernel inequality and, in
unconditional bounded-source form, the convolution step:
`integrableOn_heatMajorantKernel` (the `τ^{-1/2}` majorant is integrable on
`[0,T]`), `integral_heatMajorantKernel` (its mass is `2·C·√T`), and
`duhamel_X1_majorant_le_of_bounded_source` (an `X⁰` source bounded by `M` gives
the `X¹` Duhamel majorant `≤ M·2·C·√t`).  What remains outside this file is
supplying the boundedness of the actual continuous Navier source in the
consumers, not the kernel step.
-/

set_option autoImplicit false

open intervalIntegral

namespace Navier.Analysis.SourceX1HeatKernelBound

/-- `y e^{-y} ≤ e^{-1}` for real `y`. -/
theorem mul_exp_neg_le (y : ℝ) : y * Real.exp (-y) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (y - 1)
  have h2 : y ≤ Real.exp (y - 1) := by linarith
  have e1 : Real.exp (y - 1) = Real.exp y * Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-y) * Real.exp y = 1 := by
    rw [← Real.exp_add]; simp
  calc y * Real.exp (-y) ≤ Real.exp (y - 1) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (-1) := by
        rw [e1]; calc Real.exp y * Real.exp (-1) * Real.exp (-y)
            = (Real.exp (-y) * Real.exp y) * Real.exp (-1) := by ring
          _ = Real.exp (-1) := by rw [e2, one_mul]

/-- Heat-kernel smoothing at the `X¹` weight, squared form:
`(‖ξ‖ e^{-c‖ξ‖²})² ≤ e^{-1} / (2c)` for `c > 0`. -/
theorem sq_weight_heat_le (c x : ℝ) (hc : 0 < c) :
    (x * Real.exp (-(c * x ^ 2))) ^ 2 ≤ Real.exp (-1) / (2 * c) := by
  have h := mul_exp_neg_le (2 * c * x ^ 2)
  have e : (x * Real.exp (-(c * x ^ 2))) ^ 2 = x ^ 2 * Real.exp (-(2 * c * x ^ 2)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [h]

/-- Sqrt form: `|x| e^{-c x²} ≤ (e^{-1}/(2c))^{1/2}`. -/
theorem abs_weight_heat_le (c x : ℝ) (hc : 0 < c) :
    |x| * Real.exp (-(c * x ^ 2)) ≤ Real.sqrt (Real.exp (-1) / (2 * c)) := by
  apply Real.le_sqrt_of_sq_le
  have := sq_weight_heat_le c x hc
  rw [mul_pow, sq_abs, ← mul_pow]; exact this

/-- The `X¹` Duhamel majorant kernel at lag `τ`: `√(e⁻¹/(2cτ))`.  At `τ = 0`
the quotient is Mathlib's junk `0`, so the kernel value there is `0`; the
singularity is integrable (below), so the junk value does not affect any
integral over `[0,T]`. -/
noncomputable def heatMajorantKernel (c τ : ℝ) : ℝ :=
  Real.sqrt (Real.exp (-1) / (2 * c * τ))

theorem heatMajorantKernel_nonneg (c τ : ℝ) : 0 ≤ heatMajorantKernel c τ :=
  Real.sqrt_nonneg _

/-- The kernel at positive lag is the constant `√(e⁻¹/(2c))` times the
integrable power `τ^{-1/2}`. -/
theorem heatMajorantKernel_eq (c τ : ℝ) (hc : 0 < c) (hτ : 0 < τ) :
    heatMajorantKernel c τ =
      Real.sqrt (Real.exp (-1) / (2 * c)) * τ ^ ((-1 / 2 : ℝ)) := by
  have hA : (0 : ℝ) < Real.exp (-1) / (2 * c) := by positivity
  have hsqrt : Real.sqrt τ⁻¹ = τ ^ ((-1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le]
    congr 1
    norm_num
  unfold heatMajorantKernel
  have hsplit : Real.exp (-1) / (2 * c * τ) = (Real.exp (-1) / (2 * c)) * τ⁻¹ := by
    calc Real.exp (-1) / (2 * c * τ) = Real.exp (-1) * (2 * c * τ)⁻¹ :=
          div_eq_mul_inv _ _
      _ = (Real.exp (-1) * (2 * c)⁻¹) * τ⁻¹ := by rw [mul_inv, ← mul_assoc]
      _ = (Real.exp (-1) / (2 * c)) * τ⁻¹ := by rw [div_eq_mul_inv]
  rw [hsplit, Real.sqrt_mul hA.le, hsqrt]

/-- **The `τ^{-1/2}` majorant is integrable on `[0,T]`.**  The exponent
`-1/2 > -1` is exactly the integrable range, so no small-time hypothesis on
`T` is needed. -/
theorem integrableOn_heatMajorantKernel (c T : ℝ) (hc : 0 < c) (hT : 0 < T) :
    MeasureTheory.IntegrableOn (heatMajorantKernel c) (Set.Icc 0 T) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr
    (by norm_num : (-1 : ℝ) < -1 / 2)
  have h2 := h.const_mul (Real.sqrt (Real.exp (-1) / (2 * c)))
  refine MeasureTheory.IntegrableOn.congr_fun h2 (fun x hx => ?_) measurableSet_Ioo
  exact (heatMajorantKernel_eq c x hc hx.1).symm

/-- **The mass of the majorant kernel is `2·C·√T`.**  This is the exact
`∫₀ᵀ τ^{-1/2} dτ = 2√T` computation, with `C = √(e⁻¹/(2c))`. -/
theorem integral_heatMajorantKernel (c T : ℝ) (hc : 0 < c) (hT : 0 ≤ T) :
    ∫ τ in (0 : ℝ)..T, heatMajorantKernel c τ =
      2 * Real.sqrt (Real.exp (-1) / (2 * c)) * Real.sqrt T := by
  rw [intervalIntegral.integral_congr
    (g := fun x => Real.sqrt (Real.exp (-1) / (2 * c)) * x ^ ((-1 / 2 : ℝ))) ?_]
  · rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
    have he : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [he, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero,
      ← Real.sqrt_eq_rpow]
    field_simp
  · intro x hx
    rw [Set.uIcc_of_le hT, Set.mem_Icc] at hx
    rcases hx.1.eq_or_lt with h | h
    · subst h
      simp [heatMajorantKernel, Real.zero_rpow (show (-1 / 2 : ℝ) ≠ 0 by norm_num)]
    · exact heatMajorantKernel_eq c x hc h

/-- **The `X¹` Duhamel majorant for a bounded `X⁰` source (unconditional).**
If the `X⁰`-weighted source `f` is bounded above by `M` on `[0,t]` (only the
upper bound is used, against the nonnegative kernel), then the convolved `X¹`
majorant is at most `M·2·C·√t`.  No
`SourceL1X1` hypothesis is assumed: the `τ^{-1/2}` kernel step is exactly
the `integrableOn_heatMajorantKernel` / `integral_heatMajorantKernel`
computation above, via the lag substitution `u = t - s`. -/
theorem duhamel_X1_majorant_le_of_bounded_source
    (c t M : ℝ) (hc : 0 < c) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (f : ℝ → ℝ) (hf : ∀ s ∈ Set.Icc 0 t, f s ≤ M)
    (hf0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ f s)
    (hfint : IntervalIntegrable f MeasureTheory.volume 0 t) :
    ∫ s in (0 : ℝ)..t, heatMajorantKernel c (t - s) * f s ≤
      M * (2 * Real.sqrt (Real.exp (-1) / (2 * c)) * Real.sqrt t) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hk0 : IntervalIntegrable (heatMajorantKernel c) MeasureTheory.volume 0 t := by
      have h := integrableOn_heatMajorantKernel c t hc htp
      rw [← Set.uIcc_of_le ht] at h
      exact h.intervalIntegrable
    have hk : IntervalIntegrable (fun s => heatMajorantKernel c (t - s))
        MeasureTheory.volume 0 t := by
      simpa using (hk0.comp_sub_left t).symm
    have hbd : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) t)), ‖f s‖ ≤ M := by
      refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono (fun s hs => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 s (Set.Ioc_subset_Icc_self hs))]
      exact hf s (Set.Ioc_subset_Icc_self hs)
    have hprod : IntervalIntegrable (fun s => heatMajorantKernel c (t - s) * f s)
        MeasureTheory.volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
        (MeasureTheory.Integrable.mul_bdd hk.1 hfint.1.aestronglyMeasurable hbd)
    have hbound : (∫ s in (0 : ℝ)..t, heatMajorantKernel c (t - s) * f s) ≤
        ∫ s in (0 : ℝ)..t, M * heatMajorantKernel c (t - s) :=
      intervalIntegral.integral_mono_on ht hprod (hk.const_mul M) (fun s hs => by
        calc heatMajorantKernel c (t - s) * f s
            ≤ heatMajorantKernel c (t - s) * M :=
              mul_le_mul_of_nonneg_left (hf s hs) (heatMajorantKernel_nonneg c _)
          _ = M * heatMajorantKernel c (t - s) := mul_comm _ _)
    refine le_trans hbound (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
      integral_heatMajorantKernel c t hc ht]
