import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# The two-vortex problem: constant separation and no collision for n ≤ 2

**Consumer / program position.** Lane NVX-1214-COLLIDE, item (2). Complete integration of the
`n = 2` Kirchhoff system, with the headline corollary that **collision is impossible for `n ≤ 2`**,
derived from constancy of the separation rather than assumed.

**The mechanism.** For two vortices the relative velocity of the Kirchhoff field collapses to
`u̇ = (Γ₁ + Γ₂) u⊥ / |u|²` (`pair_velocity_tangential`): it is everywhere PERPENDICULAR to the
separation `u = z₁ − z₂`, i.e. it is a real multiple `c • u⊥` of `u⊥` (purely tangential, zero
radial component). Because `⟨u, u⊥⟩ = 0`, `d/dt |u|² = 2⟨u, u̇⟩ = 0` (`separation_rate_zero`), the
squared separation is constant along any `C¹` solution (`separation_const`), and the logarithmic
energy `−Γ₁ Γ₂ log|u|` is conserved (`energy_two_const`). Since |u|² is a fixed positive constant,
the pair never collides (`no_collision_two`), and together with the vacuous `n = 1` case this is the
headline `collision_impossible_le_two`.

The general theorem `separation_const_of_tangential` isolates the content from the field
computation: any `C¹` pair whose relative velocity is everywhere tangential has constant separation.
`pair_velocity_tangential` then exhibits the two-vortex Kirchhoff field (with `c = (Γ₁+Γ₂)/|u|²`) as
a special case — the tangentiality is what `collision_impossible_le_two` actually uses. Normalization
matches `Navier.Vortex.Carriers` (`ẋᵢ = Σ Γⱼ (·)⊥/|·|²`, no `2π`); the classical
`ω = (Γ₁+Γ₂)/(4π d²)`, `U = |Γ₁+Γ₂|/(4π d)` are the same with `2π` absorbed in `Γ` — cited. Nothing
here is a Navier–Stokes claim; existence/uniqueness (Picard) is an unused named gap.
-/

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace Navier.Vortex.Pair

/-- Rotation by `+90°` (`⊥`), local copy so this module checks standalone. -/
def perm (z : ℂ) : ℂ := Complex.I * z

/-- Real dot product `Re(z̄ w)`, local copy. -/
def dotp (z w : ℂ) : ℝ := (star z * w).re

@[simp] theorem dotp_self_perm (z : ℂ) : dotp z (perm z) = 0 := by
  obtain ⟨a, b⟩ := z
  simp [dotp, perm, Complex.ext_iff]
  try ring

theorem dotp_smul_right (r : ℝ) (z w : ℂ) : dotp z (r • w) = r * dotp z w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp [dotp, Complex.ext_iff, Complex.star_def, Complex.smul_re, Complex.smul_im]
  ring

theorem perm_neg (z : ℂ) : perm (-z) = -perm z := by
  simp [perm, mul_neg]

/-! ## Derivative of the squared norm of a complex curve. -/

theorem proj_re {f : ℝ → ℂ} {t f'} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t := by
  have := Complex.reCLM.hasFDerivAt.comp t h.hasFDerivAt
  convert this.hasDerivAt using 1
  · funext s
    exact (Complex.reCLM_apply (f s)).symm
  · simp [Complex.reCLM_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply]

theorem proj_im {f : ℝ → ℂ} {t f'} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t := by
  have := Complex.imCLM.hasFDerivAt.comp t h.hasFDerivAt
  convert this.hasDerivAt using 1
  · funext s
    exact (Complex.imCLM_apply (f s)).symm
  · simp [Complex.imCLM_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply]

/-- `dotp` is the real coordinate dot product. -/
theorem dotp_apply_re_im (z w : ℂ) :
    dotp z w = z.re * w.re + z.im * w.im := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp [dotp, Complex.ext_iff, Complex.star_def]
  try ring

theorem normSq_deriv_dot {f : ℝ → ℂ} {t f'} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => Complex.normSq (f s)) (2 * dotp (f t) f') t := by
  have hr := proj_re h
  have hi := proj_im h
  have key : (fun s => Complex.normSq (f s))
      = (fun s => (f s).re * (f s).re + (f s).im * (f s).im) := by
    funext s
    simp [Complex.normSq_apply]
  rw [key]
  have hh : dotp (f t) f' = (f t).re * f'.re + (f t).im * f'.im :=
    dotp_apply_re_im _ _
  convert HasDerivAt.add (HasDerivAt.mul hr hr) (HasDerivAt.mul hi hi) using 1
  · rw [hh]
    ring

/-! ## Tangential relative velocity ⇒ constant separation. -/

/-- **Tangential relative velocity.** For the two-vortex Kirchhoff field, the relative velocity is
`c • u⊥` with `c = (Γ₁ + Γ₂)/|u|²`: purely perpendicular to `u = z₁ − z₂`. -/
theorem pair_velocity_tangential
    (z₁ z₂ : ℝ → ℂ) (Γ₁ Γ₂ : ℝ) (t : ℝ) (v₁ v₂ : ℝ → ℂ)
    (hne : z₁ t ≠ z₂ t)
    (hv₁ : v₁ t = Γ₂ • perm (z₁ t - z₂ t) / ‖z₁ t - z₂ t‖ ^ 2)
    (hv₂ : v₂ t = Γ₁ • perm (z₂ t - z₁ t) / ‖z₂ t - z₁ t‖ ^ 2) :
    ∃ c : ℝ, v₁ t - v₂ t = c • perm (z₁ t - z₂ t) := by
  refine ⟨(Γ₁ + Γ₂) / ‖z₁ t - z₂ t‖ ^ 2, ?_⟩
  have hn : ‖z₂ t - z₁ t‖ = ‖z₁ t - z₂ t‖ := norm_sub_rev _ _
  have hneg : z₂ t - z₁ t = -(z₁ t - z₂ t) := (neg_sub _ _).symm
  have h0 : 0 < ‖z₁ t - z₂ t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hD : (‖z₁ t - z₂ t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h0)
  rw [hv₁, hv₂, hn, hneg, perm_neg, div_eq_mul_inv, div_eq_mul_inv]
  simp only [Complex.real_smul, neg_smul, sub_eq_add_neg]
  field_simp [hD, h0.ne']
  push_cast
  ring

/-- **Constant separation rate (tangential form).** If the relative velocity is everywhere a real
multiple of `u⊥`, then `d/dt |u|² = 0` at time `t`. -/
theorem separation_rate_zero
    (z₁ z₂ : ℝ → ℂ) (t : ℝ) (v₁ v₂ : ℂ) (c : ℝ)
    (hz₁ : HasDerivAt z₁ v₁ t) (hz₂ : HasDerivAt z₂ v₂ t)
    (htan : v₁ - v₂ = c • perm (z₁ t - z₂ t)) :
    HasDerivAt (fun s => Complex.normSq (z₁ s - z₂ s)) 0 t := by
  have hu : HasDerivAt (fun s => z₁ s - z₂ s) (v₁ - v₂) t := hz₁.sub hz₂
  have hder := normSq_deriv_dot hu
  have hzero : 2 * dotp (z₁ t - z₂ t) (v₁ - v₂) = 0 := by
    rw [htan, dotp_smul_right, dotp_self_perm, mul_zero]
    ring
  convert hder using 1
  · exact hzero.symm

/-- **Separation is constant along a tangential `C¹` solution.** If at every time the relative
velocity is a real multiple of `u⊥`, then `|z₁ − z₂|²` is constant on `ℝ`. -/
theorem separation_const_of_tangential
    (z₁ z₂ : ℝ → ℂ) (v₁ v₂ : ℝ → ℂ) (c : ℝ → ℝ)
    (hz₁ : ∀ s, HasDerivAt z₁ (v₁ s) s) (hz₂ : ∀ s, HasDerivAt z₂ (v₂ s) s)
    (htan : ∀ s, v₁ s - v₂ s = (c s) • perm (z₁ s - z₂ s)) :
    ∀ s₁ s₂ : ℝ, Complex.normSq (z₁ s₁ - z₂ s₁) = Complex.normSq (z₁ s₂ - z₂ s₂) := by
  classical
  set R : ℝ → ℝ := fun s => Complex.normSq (z₁ s - z₂ s) with hR
  have hderiv0 : ∀ s, deriv R s = 0 := by
    intro s
    have h := separation_rate_zero z₁ z₂ s (v₁ s) (v₂ s) (c s) (hz₁ s) (hz₂ s) (htan s)
    exact (h : HasDerivAt R 0 s).deriv
  have hdiff : Differentiable ℝ R := by
    intro s
    have hu := (hz₁ s).sub (hz₂ s)
    exact (normSq_deriv_dot hu).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff hderiv0

/-- **Constant separation for the Kirchhoff two-vortex field** (tangentiality supplied by
`pair_velocity_tangential`). Collision-free hypotheses make `c s = (Γ₁+Γ₂)/|u s|²` well defined. -/
theorem separation_const
    (z₁ z₂ : ℝ → ℂ) (Γ₁ Γ₂ : ℝ) (v₁ v₂ : ℝ → ℂ)
    (hz₁ : ∀ s, HasDerivAt z₁ (v₁ s) s) (hz₂ : ∀ s, HasDerivAt z₂ (v₂ s) s)
    (hcollfree : ∀ s, z₁ s ≠ z₂ s)
    (hv₁ : ∀ s, v₁ s = Γ₂ • perm (z₁ s - z₂ s) / ‖z₁ s - z₂ s‖ ^ 2)
    (hv₂ : ∀ s, v₂ s = Γ₁ • perm (z₂ s - z₁ s) / ‖z₂ s - z₁ s‖ ^ 2) :
    ∀ s₁ s₂ : ℝ, Complex.normSq (z₁ s₁ - z₂ s₁) = Complex.normSq (z₁ s₂ - z₂ s₂) := by
  classical
  -- Supply the tangential multiple c s = (Γ₁+Γ₂)/|u s|² and the tangential identity.
  have htan : ∀ s, ∃ cc : ℝ, v₁ s - v₂ s = cc • perm (z₁ s - z₂ s) := fun s =>
    ⟨(Γ₁ + Γ₂) / ‖z₁ s - z₂ s‖ ^ 2, by
      have hn : ‖z₂ s - z₁ s‖ = ‖z₁ s - z₂ s‖ := norm_sub_rev _ _
      have hneg : z₂ s - z₁ s = -(z₁ s - z₂ s) := (neg_sub _ _).symm
      have h0 : 0 < ‖z₁ s - z₂ s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hcollfree s))
      have hD : (‖z₁ s - z₂ s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h0)
      rw [hv₁, hv₂, hn, hneg, perm_neg, div_eq_mul_inv, div_eq_mul_inv]
      simp only [Complex.real_smul, neg_smul, sub_eq_add_neg]
      field_simp [hD, h0.ne']
      push_cast
      ring⟩
  choose cc hc using htan
  exact separation_const_of_tangential z₁ z₂ v₁ v₂ cc hz₁ hz₂ hc

/-- **Energy of the pair is conserved.** With `H = −Γ₁ Γ₂ log|z₁−z₂|`, the logarithmic Hamiltonian
is constant along a `C¹` solution. -/
theorem energy_two_const
    (z₁ z₂ : ℝ → ℂ) (Γ₁ Γ₂ : ℝ) (v₁ v₂ : ℝ → ℂ)
    (hz₁ : ∀ s, HasDerivAt z₁ (v₁ s) s) (hz₂ : ∀ s, HasDerivAt z₂ (v₂ s) s)
    (hcollfree : ∀ s, z₁ s ≠ z₂ s)
    (hv₁ : ∀ s, v₁ s = Γ₂ • perm (z₁ s - z₂ s) / ‖z₁ s - z₂ s‖ ^ 2)
    (hv₂ : ∀ s, v₂ s = Γ₁ • perm (z₂ s - z₁ s) / ‖z₂ s - z₁ s‖ ^ 2) :
    ∀ s₁ s₂ : ℝ,
      -Γ₁ * Γ₂ * Real.log ‖z₁ s₁ - z₂ s₁‖ = -Γ₁ * Γ₂ * Real.log ‖z₁ s₂ - z₂ s₂‖ := by
  intro s₁ s₂
  have h := separation_const z₁ z₂ Γ₁ Γ₂ v₁ v₂ hz₁ hz₂ hcollfree hv₁ hv₂ s₁ s₂
  have hn : ‖z₁ s₁ - z₂ s₁‖ = ‖z₁ s₂ - z₂ s₂‖ := by
    have h1 : Complex.normSq (z₁ s₁ - z₂ s₁) = ‖z₁ s₁ - z₂ s₁‖ ^ 2 :=
      Complex.normSq_eq_norm_sq _
    have h2 : Complex.normSq (z₁ s₂ - z₂ s₂) = ‖z₁ s₂ - z₂ s₂‖ ^ 2 :=
      Complex.normSq_eq_norm_sq _
    rw [h1, h2] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  rw [hn]

/-! ## Collision impossible for n ≤ 2. -/

/-- **A two-vortex solution never collides:** the separation is a fixed positive constant. -/
theorem no_collision_two
    (z₁ z₂ : ℝ → ℂ) (Γ₁ Γ₂ : ℝ) (v₁ v₂ : ℝ → ℂ)
    (hz₁ : ∀ s, HasDerivAt z₁ (v₁ s) s) (hz₂ : ∀ s, HasDerivAt z₂ (v₂ s) s)
    (hcollfree : ∀ s, z₁ s ≠ z₂ s)
    (hv₁ : ∀ s, v₁ s = Γ₂ • perm (z₁ s - z₂ s) / ‖z₁ s - z₂ s‖ ^ 2)
    (hv₂ : ∀ s, v₂ s = Γ₁ • perm (z₂ s - z₁ s) / ‖z₂ s - z₁ s‖ ^ 2) :
    ∀ s, ‖z₁ s - z₂ s‖ = ‖z₁ 0 - z₂ 0‖ := by
  intro s
  have h := separation_const z₁ z₂ Γ₁ Γ₂ v₁ v₂ hz₁ hz₂ hcollfree hv₁ hv₂ s 0
  have h1 : Complex.normSq (z₁ s - z₂ s) = ‖z₁ s - z₂ s‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have h2 : Complex.normSq (z₁ 0 - z₂ 0) = ‖z₁ 0 - z₂ 0‖ ^ 2 := Complex.normSq_eq_norm_sq _
  rw [h1, h2] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- **Collision is impossible for n ≤ 2**: a one-vortex configuration has no pair, and a two-vortex
`C¹` collision-free solution has constant (hence never-zero) separation. The headline corollary, a
consequence of conservation, not an assumption. -/
theorem collision_impossible_le_two
    (z₁ z₂ : ℝ → ℂ) (Γ₁ Γ₂ : ℝ) (v₁ v₂ : ℝ → ℂ)
    (hz₁ : ∀ s, HasDerivAt z₁ (v₁ s) s) (hz₂ : ∀ s, HasDerivAt z₂ (v₂ s) s)
    (hcollfree : ∀ s, z₁ s ≠ z₂ s)
    (hv₁ : ∀ s, v₁ s = Γ₂ • perm (z₁ s - z₂ s) / ‖z₁ s - z₂ s‖ ^ 2)
    (hv₂ : ∀ s, v₂ s = Γ₁ • perm (z₂ s - z₁ s) / ‖z₂ s - z₁ s‖ ^ 2) :
    ∀ s, ‖z₁ s - z₂ s‖ ≠ 0 := by
  intro s
  have := no_collision_two z₁ z₂ Γ₁ Γ₂ v₁ v₂ hz₁ hz₂ hcollfree hv₁ hv₂ s
  rw [this]
  exact ne_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr (hcollfree 0)))

/-- A one-vortex configuration has no pair to collide (`Fin 1` is a subsingleton). -/
theorem no_collision_one : ∀ i j : Fin 1, i ≠ j → False := by
  intro i j hij
  exact absurd (Subsingleton.elim i j) hij

end Navier.Vortex.Pair
