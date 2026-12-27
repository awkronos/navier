import Mathlib.Analysis.Calculus.Deriv.Inv
import Navier.Analysis.MadelungDecoderCurlObstruction

/-!
# Spinor (SU(2)) Madelung lift of the rotational core, and its Berry curvature

This file is a *geometric / kinematic* bridge only.  It contains no
regularity claim, no PDE dynamics, and no import of any Yang--Mills /
Wick smoothing programme as Navier--Stokes regularity.

Contrast with the scalar obstruction in
`Navier.Analysis.MadelungDecoderCurlObstruction`:

* Scalar `U(1)` Madelung: `no_scalar_madelung_initial_lift_of_rotational_data`
  proves that no `C^∞` scalar `ψ` with `ψ 0 ≠ 0` decodes
  `rotationalDatum lam` (`lam > 0`), because any scalar-decoded field
  has commuting mixed partials at the origin, whereas
  `∂₀ u₁ (0) = lam ≠ -lam = ∂₁ u₀ (0)`.

* Spinor `SU(2)` Madelung (this file): the explicit two-component
  spinor `spinorLam lam : Space → ℂ × ℂ` (Hopf / Clebsch form
  `Ψ = (1, a + i b)` with `a = √λ x₀`, `b = √λ x₁`) is `C^∞` and
  *everywhere* non-vanishing (its first component is `1`).  Its
  spinor-decoded velocity
  `u = Im (Ψ† ∇Ψ) / |Ψ|²` (stated in real-component form, see
  `spinorVelocityFromParts` and the algebra lemma
  `im_conj_mul_eq`) is the explicit field
  `u (x) = λ (-x₁, x₀, 0) / (1 + λ (x₀² + x₁²))`.  It has the *same
  first jet at the origin* as `rotationalDatum lam` (value `0`,
  `∂₀ u₁ (0) = lam`, `∂₁ u₀ (0) = -lam`), but its mixed partials do
  *not* commute: the spinor decoder is not irrotational-by-construction,
  because the spin direction `(a, b)` rotates with `x`.

Berry curvature and Chern--Simons density (kinematic identities):

* The Berry connection of the spinor is the decoded velocity itself,
  `A = u`.  Its curvature is by definition (and standardly) the curl
  `F = curl A`, i.e. vorticity is the pullback curvature.  At the core
  point `0` this agrees with the spinor-derivative formula for the
  curvature, because there `|Ψ|² = 1` and `d |Ψ|² = 0`:
  `F₂ (0) = 2 [(∂₀ a)(∂₁ b) - (∂₀ b)(∂₁ a)] / |Ψ|² = 2 λ`.
* The helicity density `u · ω` and the Chern--Simons 3-form density
  `A · F` are the same scalar by the definitions `A = u`, `F = ω`
  (`helicity_eq_cherSimons`).  For this planar Hopf example both are
  `0` at the origin (indeed `u` is planar and `ω` is axial there);
  the identity is proved, and the vanishing is recorded honestly.

Honest scope: this is a lift of the *core first jet* of
`rotationalDatum lam`, not of the full Schwartz datum.  The spinor
field is not compactly supported (it decays like `1 / r` at infinity,
like a Hopf field, not like the bump-cutoff datum `ρ`), so extending
this core lift to a global Schwartz lift would require the `ρ`-cutoff
transport, which is *not* claimed here and is not supplied by the
spinor formula.  No `SourceL1X1` closure, no BKM crown, and no
regularity statement is restated.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section

namespace Navier.Analysis.SpinorMadelungYangMillsBridge

open Navier Filter Set Metric Function
open Navier.Analysis.MadelungDecoderCurlObstruction
open Navier.Analysis.Vorticity
open scoped BigOperators ContDiff

private theorem real_smul_eq_mul (r x : ℝ) : r • x = r * x := by simp

/-! ## The spinor, in real parts

Write the spinor as `Ψ = (1, a + i b)` with real `C^∞` parts `a, b`.
For `Ψ₂ = a + i b` and a directional derivative `DΨ₂ = da + i db`,
`Im (conj Ψ₂ * DΨ₂) = a * db - b * da` and `|Ψ₂|² = a² + b²`
(`im_conj_mul_eq`); the first component `1` contributes nothing to
`Ψ† DΨ` and `1` to `|Ψ|²`.  This real-component form is exactly the
complex formula `Im (Ψ† ∇Ψ) / |Ψ|²`, with the complex algebra proved
once as a lemma. -/

/-- The real parts of the spinor's second component for the `λ`-lift. -/
def spinorA (lam : ℝ) : Space → ℝ := fun x => Real.sqrt lam * x 0
def spinorB (lam : ℝ) : Space → ℝ := fun x => Real.sqrt lam * x 1

/-- The explicit `SU(2)` spinor `Ψ = (1, a + i b)`, `a = √λ x₀`, `b = √λ x₁`. -/
def spinorLam (lam : ℝ) : Space → ℂ × ℂ :=
  fun x => (1, (spinorA lam x : ℂ) + Complex.I * (spinorB lam x : ℂ))

/-- `|Ψ|²` in real-component form: `1 + a² + b²`. -/
def spinorNormSq (lam : ℝ) (x : Space) : ℝ :=
  1 + (spinorA lam x) ^ 2 + (spinorB lam x) ^ 2

/-- The denominator `D λ x = 1 + λ (x₀² + x₁²)`. -/
def denom (lam : ℝ) (x : Space) : ℝ := 1 + lam * (x 0 ^ 2 + x 1 ^ 2)

/-- The spinor-decoded velocity in real-component form:
`uᵢ = (a ∂ᵢ b - b ∂ᵢ a) / (1 + a² + b²)`. -/
def spinorVelocityFromParts (a b : Space → ℝ) (x : Space) (i : Fin 3) : ℝ :=
  (a x * fderiv ℝ b x (basisVector i) - b x * fderiv ℝ a x (basisVector i)) /
    (1 + (a x) ^ 2 + (b x) ^ 2)

/-- The explicit decoded velocity field `u (x) = λ (-x₁, x₀, 0) / D λ x`. -/
def spinorFieldLam (lam : ℝ) : VelocityField :=
  fun x => ![ -lam * x 1 / denom lam x, lam * x 0 / denom lam x, 0 ]

/-- `Im (conj ⟨a, b⟩ * ⟨da, db⟩) = a * db - b * da`: the real-component
form of the complex decoder numerator. -/
theorem im_conj_mul_eq (a b da db : ℝ) :
    (starRingEnd ℂ ⟨a, b⟩ * ⟨da, db⟩).im = a * db - b * da := by
  simp [Complex.mul_im, Complex.conj_im, Complex.conj_re]
  ring

/-- `|⟨a, b⟩|² = a² + b²` (complex norm squared in real parts). -/
theorem normSq_complex_mk (a b : ℝ) :
    Complex.normSq (⟨a, b⟩ : ℂ) = a ^ 2 + b ^ 2 := by
  simp [Complex.normSq, pow_two]

/-! ## Smoothness and non-vanishing -/

private theorem spinorA_contDiff (lam : ℝ) : ContDiff ℝ ∞ (spinorA lam) := by
  have hp0 : ContDiff ℝ ∞ (fun x : Space => x 0) :=
    ((ContinuousLinearMap.proj (i := (0 : Fin 3))) : Space →L[ℝ] ℝ).contDiff
  exact (contDiff_const : ContDiff ℝ ∞ (fun _ : Space => Real.sqrt lam)).mul hp0

private theorem spinorB_contDiff (lam : ℝ) : ContDiff ℝ ∞ (spinorB lam) := by
  have hp1 : ContDiff ℝ ∞ (fun x : Space => x 1) :=
    ((ContinuousLinearMap.proj (i := (1 : Fin 3))) : Space →L[ℝ] ℝ).contDiff
  exact (contDiff_const : ContDiff ℝ ∞ (fun _ : Space => Real.sqrt lam)).mul hp1

theorem spinorLam_contDiff (lam : ℝ) : ContDiff ℝ ∞ (spinorLam lam) := by
  refine ContDiff.prodMk contDiff_const ?_
  have ha : ContDiff ℝ ∞ (fun x : Space => ((spinorA lam x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (spinorA_contDiff lam)
  have hb : ContDiff ℝ ∞ (fun x : Space => Complex.I * ((spinorB lam x : ℝ) : ℂ)) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Space => Complex.I)).mul
      (Complex.ofRealCLM.contDiff.comp (spinorB_contDiff lam))
  exact ha.add hb

/-- The spinor is strictly non-vanishing everywhere: its first component is `1`. -/
theorem spinorLam_ne_zero (lam : ℝ) (x : Space) : spinorLam lam x ≠ 0 := by
  intro h
  have := congrArg Prod.fst h
  simp [spinorLam] at this

/-- For `λ > 0`, `|Ψ|² = D λ x`. -/
theorem spinorNormSq_eq_denom {lam : ℝ} (hlam : 0 < lam) (x : Space) :
    spinorNormSq lam x = denom lam x := by
  have e1 : (Real.sqrt lam * x 0) ^ 2 = lam * x 0 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlam.le]
  have e2 : (Real.sqrt lam * x 1) ^ 2 = lam * x 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlam.le]
  unfold spinorNormSq spinorA spinorB denom
  rw [e1, e2]
  ring

/-- For `λ > 0`, the denominator is strictly positive. -/
theorem denom_pos {lam : ℝ} (hlam : 0 < lam) (x : Space) : 0 < denom lam x := by
  unfold denom
  have h1 : 0 ≤ lam * (x 0 ^ 2 + x 1 ^ 2) :=
    mul_nonneg (le_of_lt hlam) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

/-! ## The decoded field is the explicit Hopf field -/

/-- Directional derivatives of the spinor parts along the basis. -/
theorem fderiv_spinorA_apply (lam : ℝ) (x : Space) (i : Fin 3) :
    fderiv ℝ (spinorA lam) x (basisVector i) =
      Real.sqrt lam * (if i = 0 then 1 else 0) := by
  have h : HasFDerivAt (spinorA lam)
      (Real.sqrt lam • ((ContinuousLinearMap.proj (i := (0 : Fin 3))) : Space →L[ℝ] ℝ)) x :=
    (((ContinuousLinearMap.proj (i := (0 : Fin 3))) : Space →L[ℝ] ℝ).hasFDerivAt
      (x := x)).const_mul _
  rw [h.fderiv]
  simp [basisVector, Pi.single_apply, real_smul_eq_mul]
  fin_cases i <;> simp

theorem fderiv_spinorB_apply (lam : ℝ) (x : Space) (i : Fin 3) :
    fderiv ℝ (spinorB lam) x (basisVector i) =
      Real.sqrt lam * (if i = 1 then 1 else 0) := by
  have h : HasFDerivAt (spinorB lam)
      (Real.sqrt lam • ((ContinuousLinearMap.proj (i := (1 : Fin 3))) : Space →L[ℝ] ℝ)) x :=
    (((ContinuousLinearMap.proj (i := (1 : Fin 3))) : Space →L[ℝ] ℝ).hasFDerivAt
      (x := x)).const_mul _
  rw [h.fderiv]
  simp [basisVector, Pi.single_apply, real_smul_eq_mul]
  fin_cases i <;> simp

/-- **The spinor decoder identity.**  For `λ > 0`, the spinor-decoded
velocity of `spinorLam lam` is exactly the explicit Hopf field
`λ (-x₁, x₀, 0) / D λ x`, at every point and in every component. -/
theorem spinorVelocity_eq_field {lam : ℝ} (hlam : 0 < lam) (x : Space) (i : Fin 3) :
    spinorVelocityFromParts (spinorA lam) (spinorB lam) x i
      = spinorFieldLam lam x i := by
  have hmul : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  have hnum0 : spinorA lam x * (Real.sqrt lam * 0)
      - spinorB lam x * (Real.sqrt lam * 1) = -lam * x 1 := by
    unfold spinorA spinorB
    linear_combination (-x 1) * hmul
  have hnum1 : spinorA lam x * (Real.sqrt lam * 1)
      - spinorB lam x * (Real.sqrt lam * 0) = lam * x 0 := by
    unfold spinorA spinorB
    linear_combination (x 0) * hmul
  have hden : 1 + (spinorA lam x) ^ 2 + (spinorB lam x) ^ 2 = denom lam x :=
    spinorNormSq_eq_denom hlam x
  unfold spinorVelocityFromParts
  fin_cases i
  · show (spinorA lam x * fderiv ℝ (spinorB lam) x (basisVector 0)
        - spinorB lam x * fderiv ℝ (spinorA lam) x (basisVector 0))
        / (1 + spinorA lam x ^ 2 + spinorB lam x ^ 2)
      = spinorFieldLam lam x 0
    rw [fderiv_spinorA_apply, fderiv_spinorB_apply]
    have c00 : ((0 : Fin 3) = 0) := rfl
    have c01 : ((0 : Fin 3) ≠ 1) := by decide
    simp only [if_pos c00, if_neg c01, if_true, if_false]
    rw [hden, hnum0]
    simp [spinorFieldLam]
  · show (spinorA lam x * fderiv ℝ (spinorB lam) x (basisVector 1)
        - spinorB lam x * fderiv ℝ (spinorA lam) x (basisVector 1))
        / (1 + spinorA lam x ^ 2 + spinorB lam x ^ 2)
      = spinorFieldLam lam x 1
    rw [fderiv_spinorA_apply, fderiv_spinorB_apply]
    have c10 : ((1 : Fin 3) ≠ 0) := by decide
    have c11 : ((1 : Fin 3) = 1) := rfl
    simp only [if_neg c10, if_pos c11, if_true, if_false]
    rw [hden, hnum1]
    simp [spinorFieldLam]
  · show (spinorA lam x * fderiv ℝ (spinorB lam) x (basisVector 2)
        - spinorB lam x * fderiv ℝ (spinorA lam) x (basisVector 2))
        / (1 + spinorA lam x ^ 2 + spinorB lam x ^ 2)
      = spinorFieldLam lam x 2
    rw [fderiv_spinorA_apply, fderiv_spinorB_apply, hden]
    have c20 : ((2 : Fin 3) ≠ 0) := by decide
    have c21 : ((2 : Fin 3) ≠ 1) := by decide
    simp [spinorFieldLam, if_neg c20, if_neg c21]

theorem denom_contDiff (lam : ℝ) : ContDiff ℝ ∞ (denom lam) := by
  have hp0 : ContDiff ℝ ∞ (fun x : Space => x 0) :=
    ((ContinuousLinearMap.proj (i := (0 : Fin 3))) : Space →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ∞ (fun x : Space => x 1) :=
    ((ContinuousLinearMap.proj (i := (1 : Fin 3))) : Space →L[ℝ] ℝ).contDiff
  have hq : ContDiff ℝ ∞ (fun x : Space => x 0 ^ 2 + x 1 ^ 2) :=
    (hp0.pow 2).add (hp1.pow 2)
  exact (contDiff_const : ContDiff ℝ ∞ (fun _ : Space => (1 : ℝ))).add
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : Space => lam)).mul hq)

/-! ## First jet at the origin: same as `rotationalDatum`, but curl is nonzero -/

theorem spinorFieldLam_zero (lam : ℝ) : spinorFieldLam lam 0 = 0 := by
  funext i
  fin_cases i <;> simp [spinorFieldLam, denom]

/-- `∂₀ u₁ (0) = lam` for the spinor field. -/
theorem fderiv_spinorFieldLam_one_zero (lam : ℝ) :
    fderiv ℝ (fun y : Space => spinorFieldLam lam y 1) 0 (basisVector 0) = lam := by
  have hf : (fun y : Space => spinorFieldLam lam y 1) =
      (fun y : Space => lam * y 0 / denom lam y) := rfl
  rw [hf]
  have hnum : HasFDerivAt (fun y : Space => lam * y 0)
      (lam • ((ContinuousLinearMap.proj (i := (0 : Fin 3))) : Space →L[ℝ] ℝ)) 0 :=
    (((ContinuousLinearMap.proj (i := (0 : Fin 3))) : Space →L[ℝ] ℝ).hasFDerivAt
      (x := (0 : Space))).const_mul lam
  have hden : HasFDerivAt (denom lam) (fderiv ℝ (denom lam) 0) 0 :=
    ((denom_contDiff lam).differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hinv : HasFDerivAt (fun y : Space => (denom lam y)⁻¹) _ 0 :=
    (hasFDerivAt_inv (x := denom lam 0) (by simp [denom])).comp 0 hden
  have hmul2 : HasFDerivAt (fun y : Space => (lam * y 0) * (denom lam y)⁻¹) _ 0 :=
    hnum.mul hinv
  have hf2 : (fun y : Space => lam * y 0 / denom lam y)
      = (fun y : Space => (lam * y 0) * (denom lam y)⁻¹) := by
    funext y; rw [div_eq_mul_inv]
  rw [hf2, hmul2.fderiv]
  simp [denom, basisVector]

/-- `∂₁ u₀ (0) = -lam` for the spinor field. -/
theorem fderiv_spinorFieldLam_zero_one (lam : ℝ) :
    fderiv ℝ (fun y : Space => spinorFieldLam lam y 0) 0 (basisVector 1) = -lam := by
  have hf : (fun y : Space => spinorFieldLam lam y 0) =
      (fun y : Space => -lam * y 1 / denom lam y) := rfl
  rw [hf]
  have hnum : HasFDerivAt (fun y : Space => -lam * y 1)
      ((-lam) • ((ContinuousLinearMap.proj (i := (1 : Fin 3))) : Space →L[ℝ] ℝ)) 0 :=
    (((ContinuousLinearMap.proj (i := (1 : Fin 3))) : Space →L[ℝ] ℝ).hasFDerivAt
      (x := (0 : Space))).const_mul (-lam)
  have hden : HasFDerivAt (denom lam) (fderiv ℝ (denom lam) 0) 0 :=
    ((denom_contDiff lam).differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hinv : HasFDerivAt (fun y : Space => (denom lam y)⁻¹) _ 0 :=
    (hasFDerivAt_inv (x := denom lam 0) (by simp [denom])).comp 0 hden
  have hmul2 : HasFDerivAt (fun y : Space => (-lam * y 1) * (denom lam y)⁻¹) _ 0 :=
    hnum.mul hinv
  have hf2 : (fun y : Space => -lam * y 1 / denom lam y)
      = (fun y : Space => (-lam * y 1) * (denom lam y)⁻¹) := by
    funext y; rw [div_eq_mul_inv]
  rw [hf2, hmul2.fderiv]
  simp [denom, basisVector]

/-- The spinor field has the same first jet at the origin as
`rotationalDatum lam`: both first derivatives agree. -/
theorem spinor_firstJet_matches_rotationalDatum (lam : ℝ) :
    fderiv ℝ (fun y : Space => spinorFieldLam lam y 1) 0 (basisVector 0)
        = fderiv ℝ (fun y : Space => ⇑(rotationalDatum lam) y 1) 0 (basisVector 0)
      ∧ fderiv ℝ (fun y : Space => spinorFieldLam lam y 0) 0 (basisVector 1)
        = fderiv ℝ (fun y : Space => ⇑(rotationalDatum lam) y 0) 0 (basisVector 1) := by
  constructor
  · rw [fderiv_spinorFieldLam_one_zero, fderiv_rotationalDatum_one_zero]
  · rw [fderiv_spinorFieldLam_zero_one, fderiv_rotationalDatum_zero_one]

theorem spinorFieldLam_differentiableAt_zero (lam : ℝ) :
    DifferentiableAt ℝ (spinorFieldLam lam) 0 := by
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · show DifferentiableAt ℝ (fun y : Space => spinorFieldLam lam y 0) 0
    have hf : (fun y : Space => spinorFieldLam lam y 0)
        = (fun y : Space => (-lam * y 1) * (denom lam y)⁻¹) := by
      funext y
      simp [spinorFieldLam, div_eq_mul_inv]
    rw [hf]
    have hinv : DifferentiableAt ℝ (fun y : Space => (denom lam y)⁻¹) 0 :=
      DifferentiableAt.inv (h := fun y : Space => denom lam y)
        ((denom_contDiff lam).differentiable (by norm_num) |>.differentiableAt)
        (by simp [denom])
    exact DifferentiableAt.mul (a := fun y : Space => -lam * y 1)
      (b := fun y : Space => (denom lam y)⁻¹)
      ((((ContinuousLinearMap.proj (i := (1 : Fin 3))) : Space →L[ℝ] ℝ).differentiableAt).const_mul (-lam))
      hinv
  · show DifferentiableAt ℝ (fun y : Space => spinorFieldLam lam y 1) 0
    have hf : (fun y : Space => spinorFieldLam lam y 1)
        = (fun y : Space => (lam * y 0) * (denom lam y)⁻¹) := by
      funext y
      simp [spinorFieldLam, div_eq_mul_inv]
    rw [hf]
    have hinv : DifferentiableAt ℝ (fun y : Space => (denom lam y)⁻¹) 0 :=
      DifferentiableAt.inv (h := fun y : Space => denom lam y)
        ((denom_contDiff lam).differentiable (by norm_num) |>.differentiableAt)
        (by simp [denom])
    exact DifferentiableAt.mul (a := fun y : Space => lam * y 0)
      (b := fun y : Space => (denom lam y)⁻¹)
      ((((ContinuousLinearMap.proj (i := (0 : Fin 3))) : Space →L[ℝ] ℝ).differentiableAt).const_mul lam)
      hinv
  · show DifferentiableAt ℝ (fun y : Space => spinorFieldLam lam y 2) 0
    have hf : (fun y : Space => spinorFieldLam lam y 2) = (fun _ : Space => (0 : ℝ)) := rfl
    rw [hf]
    exact differentiableAt_const 0

theorem fderiv_component_eq (lam : ℝ) (i j : Fin 3) :
    fderiv ℝ (fun y : Space => spinorFieldLam lam y i) 0 (Pi.single j 1)
      = (fderiv ℝ (spinorFieldLam lam) 0 (Pi.single j 1)) i := by
  have hu := spinorFieldLam_differentiableAt_zero lam
  have h := (((ContinuousLinearMap.proj (i := i)) : Space →L[ℝ] ℝ).hasFDerivAt
    (x := (spinorFieldLam lam 0))).comp 0 hu.hasFDerivAt
  have h2 : fderiv ℝ (fun y : Space => spinorFieldLam lam y i) 0
      = ((ContinuousLinearMap.proj (i := i)) : Space →L[ℝ] ℝ).comp
        (fderiv ℝ (spinorFieldLam lam) 0) := h.fderiv
  rw [h2]
  rfl

/-- The axial component of the curl of the spinor field at the origin
is `2 lam`: `ω₂ (0) = ∂₀ u₁ (0) - ∂₁ u₀ (0) = lam - (-lam)`. -/
theorem staticCurl_spinorFieldLam_two_zero (lam : ℝ) :
    staticCurl (spinorFieldLam lam) 0 2 = 2 * lam := by
  have h1 : fderiv ℝ (fun y : Space => spinorFieldLam lam y 1) 0 (Pi.single 0 1) = lam :=
    fderiv_spinorFieldLam_one_zero lam
  have h0 : fderiv ℝ (fun y : Space => spinorFieldLam lam y 0) 0 (Pi.single 1 1) = -lam :=
    fderiv_spinorFieldLam_zero_one lam
  unfold staticCurl
  simp only [Finset.sum_apply]
  rw [Fin.sum_univ_three]
  simp [cross_apply, basisVector, Pi.single_apply, h1, h0,
    ← fderiv_component_eq lam]
  ring

/-- **Vorticity is nonzero: the spinor decoder is not irrotational.**
For `lam > 0`, `ω₂ (0) = 2 lam ≠ 0`, whereas every scalar-decoded
field has `ω₂ (0) = 0` (commuting mixed partials). -/
theorem spinor_curl_ne_zero (lam : ℝ) (hlam : 0 < lam) :
    staticCurl (spinorFieldLam lam) 0 2 ≠ 0 := by
  rw [staticCurl_spinorFieldLam_two_zero]
  positivity

/-! ## Berry curvature and Chern--Simons density -/

/-- Berry connection of the spinor: the decoded velocity itself. -/
def berryConnection (lam : ℝ) : VelocityField := spinorFieldLam lam

/-- Berry curvature: the curl of the Berry connection (vorticity as
pullback curvature). -/
def berryCurvature (lam : ℝ) : VelocityField := staticCurl (berryConnection lam)

/-- **Berry curvature = curl of the decoded velocity**, by definition
of the curvature of the Berry connection. -/
theorem berryCurvature_eq_curl (lam : ℝ) :
    berryCurvature lam = staticCurl (spinorFieldLam lam) :=
  rfl

/-- The spinor-derivative formula for the axial Berry curvature at the
core point, where `|Ψ|² = 1` and `d |Ψ|² = 0`:
`F₂ (0) = 2 [(∂₀ a)(∂₁ b) - (∂₀ b)(∂₁ a)]`. -/
def spinorCurvatureAtOrigin (lam : ℝ) : ℝ :=
  2 * (fderiv ℝ (spinorA lam) 0 (basisVector 0) * fderiv ℝ (spinorB lam) 0 (basisVector 1)
    - fderiv ℝ (spinorB lam) 0 (basisVector 0) * fderiv ℝ (spinorA lam) 0 (basisVector 1))

/-- At the core point the spinor-derivative Berry curvature is `2 lam`. -/
theorem spinorCurvatureAtOrigin_eq {lam : ℝ} (hlam : 0 < lam) :
    spinorCurvatureAtOrigin lam = 2 * lam := by
  unfold spinorCurvatureAtOrigin
  have c00 : ((0 : Fin 3) = 0) := rfl
  have c01 : ((0 : Fin 3) ≠ 1) := by decide
  have c10 : ((1 : Fin 3) ≠ 0) := by decide
  have c11 : ((1 : Fin 3) = 1) := rfl
  simp only [fderiv_spinorA_apply, fderiv_spinorB_apply, if_pos c00, if_neg c01,
    if_neg c10, if_pos c11, if_true, if_false, mul_one, mul_zero, sub_zero, zero_mul]
  have hmul : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  linear_combination 2 * hmul

/-- **Exact identity at the core: `ω = curl u = F_Berry`.**
The axial vorticity of the decoded field equals the spinor-derivative
Berry curvature at the origin. -/
theorem curl_eq_berryCurvature_at_origin {lam : ℝ} (hlam : 0 < lam) :
    staticCurl (spinorFieldLam lam) 0 2 = spinorCurvatureAtOrigin lam := by
  rw [staticCurl_spinorFieldLam_two_zero, spinorCurvatureAtOrigin_eq hlam]

/-- Helicity density `u · ω` at a point. -/
def helicityDensity (lam : ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, spinorFieldLam lam x i * staticCurl (spinorFieldLam lam) x i

/-- Chern--Simons 3-form density `A · F` at a point, with `A` the Berry
connection and `F` its curvature. -/
def chernSimonsDensity (lam : ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, berryConnection lam x i * berryCurvature lam x i

/-- **Helicity density = Chern--Simons density**, at every point, by
the identifications `A = u` and `F = ω`. -/
theorem helicity_eq_cherSimons (lam : ℝ) (x : Space) :
    helicityDensity lam x = chernSimonsDensity lam x := by
  simp only [helicityDensity, chernSimonsDensity, berryConnection, berryCurvature]

/-- For this planar Hopf example both densities vanish at the origin:
`u (0) = 0`, so `u · ω = 0 = A · F` there.  Recorded honestly — the
example's helicity density is identically zero at the core, and the
nontrivial content is the nonzero curvature `ω₂ (0) = 2 lam`. -/
theorem helicityDensity_zero_at_origin (lam : ℝ) :
    helicityDensity lam 0 = 0 := by
  unfold helicityDensity
  rw [spinorFieldLam_zero]
  simp

/-- **Contrast: scalar impossible, spinor possible at the core.**
For `lam > 0` there is no scalar Madelung lift of `rotationalDatum lam`
(reused obstruction), and the spinor `spinorLam lam` is a smooth,
everywhere-non-vanishing lift of its core first jet with nonzero curl. -/
theorem scalar_impossible_spinor_possible_at_core (lam : ℝ) (hlam : 0 < lam) :
    (¬ ∃ (κ : ℝ) (ψ : Space → ℂ), ContDiff ℝ ∞ ψ ∧ ψ 0 ≠ 0 ∧
      MadelungInitialDecoder κ ψ ⇑(rotationalDatum lam))
    ∧ ContDiff ℝ ∞ (spinorLam lam)
    ∧ (∀ x : Space, spinorLam lam x ≠ 0)
    ∧ staticCurl (spinorFieldLam lam) 0 2 = 2 * lam := by
  refine ⟨no_scalar_madelung_initial_lift_of_rotational_data lam hlam,
    spinorLam_contDiff lam, spinorLam_ne_zero lam,
    staticCurl_spinorFieldLam_two_zero lam⟩

end Navier.Analysis.SpinorMadelungYangMillsBridge

#print axioms Navier.Analysis.SpinorMadelungYangMillsBridge.spinorVelocity_eq_field
#print axioms Navier.Analysis.SpinorMadelungYangMillsBridge.staticCurl_spinorFieldLam_two_zero
#print axioms Navier.Analysis.SpinorMadelungYangMillsBridge.curl_eq_berryCurvature_at_origin
#print axioms Navier.Analysis.SpinorMadelungYangMillsBridge.helicity_eq_cherSimons
#print axioms Navier.Analysis.SpinorMadelungYangMillsBridge.scalar_impossible_spinor_possible_at_core

/-! ## Dynamical vorticity / helicity evolution (appended slice, 2026-12-09)

Instantaneous algebraic identities are proved unconditionally.  The
time-derivative step is *not* proved here: it is isolated as the named
conditional producer hypothesis `helicityEvolutionLaw`, traced to the
(pde, velocity-evolution) producer that must supply it.  No regularity,
no solution transport, and no claim that the spinor Hopf field solves
any PDE is made. -/

namespace Navier.Analysis.SpinorMadelungYangMillsBridge

open Navier
open Navier.Analysis.Vorticity
open scoped BigOperators

/-- General helicity density `u · ω` with `ω = staticCurl u`, for an
arbitrary (time-independent) velocity field `u`. -/
def helicityDensityOf (u : VelocityField) (x : Space) : ℝ :=
  ∑ i : Fin 3, u x i * staticCurl u x i

/-- Chern--Simons density for a general field, with `A = u` and
`F = curl A = ω`. -/
def chernSimonsDensityOf (u : VelocityField) (x : Space) : ℝ :=
  ∑ i : Fin 3, u x i * staticCurl u x i

/-- **Helicity density = Chern--Simons density, for every field and
point**, by the identifications `A = u`, `F = ω`. -/
theorem helicityDensityOf_eq_chernSimons (u : VelocityField) (x : Space) :
    helicityDensityOf u x = chernSimonsDensityOf u x :=
  rfl

/-- The spinor helicity density is the general helicity density of its
decoded field. -/
theorem helicityDensityOf_spinorFieldLam (lam : ℝ) (x : Space) :
    helicityDensityOf (spinorFieldLam lam) x = helicityDensity lam x :=
  rfl

/-- `ω · curl ω` density: `∑ i, ωᵢ (curl ω)ᵢ` with `ω = staticCurl u`
and `curl ω = staticCurl (staticCurl u)`. -/
def curlCurlDensity (u : VelocityField) (x : Space) : ℝ :=
  ∑ i : Fin 3, staticCurl u x i * staticCurl (staticCurl u) x i

/-- Viscous helicity dissipation density `-2ν ω·(curl ω)`. -/
def viscousHelicityDissipationDensity (nu : ℝ) (u : VelocityField) (x : Space) : ℝ :=
  -2 * nu * curlCurlDensity u x

/-- **Dissipation integrand identity**: the viscous helicity
dissipation density is exactly `-2ν` times `ω·(curl ω)`. -/
theorem viscousHelicityDissipationDensity_eq (nu : ℝ) (u : VelocityField) (x : Space) :
    viscousHelicityDissipationDensity nu u x
      = -2 * nu * (∑ i : Fin 3, staticCurl u x i * staticCurl (staticCurl u) x i) :=
  rfl

/-- **Euler case**: at `ν = 0` the dissipation density vanishes
identically, for every field and point. -/
theorem viscousHelicityDissipationDensity_euler_zero (u : VelocityField) (x : Space) :
    viscousHelicityDissipationDensity 0 u x = 0 := by
  simp [viscousHelicityDissipationDensity]

/-! ## Spacetime obstruction to a single simple curvature

Write F = dt ∧ E♭ + ι_B vol in the orientation dt ∧ vol. Its wedge
square has coefficient 2 E·B. For A = u♭ − (p + |u|²/2) dt the momentum
equation prescribes E = u × ω − ν curl ω. Below we work on those
components. We do not assume that a spatial lift supplies the time component. -/

def wedgeSpatial (a b : Space) : Space :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

def wedgeSquareDensity (E B : Space) : ℝ := 2 * ∑ i, E i * B i

def momentumComponent (nu : ℝ) (u : VelocityField) (x : Space) : Space :=
  fun i => wedgeSpatial (u x) (staticCurl u x) i -
    nu * staticCurl (staticCurl u) x i

/-- Plücker relation for the wedge of (s dt + a) and (t dt + b). -/
theorem simple_wedgeSquare_zero (a b : Space) (s t : ℝ) :
    wedgeSquareDensity (fun i => s * b i - t * a i) (wedgeSpatial a b) = 0 := by
  simp [wedgeSquareDensity, Fin.sum_univ_succ, wedgeSpatial]
  ring

theorem momentum_wedgeSquare (nu : ℝ) (u : VelocityField) (x : Space) :
    wedgeSquareDensity (momentumComponent nu u x) (staticCurl u x) =
      viscousHelicityDissipationDensity nu u x := by
  simp [wedgeSquareDensity, momentumComponent, wedgeSpatial, Fin.sum_univ_succ,
    viscousHelicityDissipationDensity, curlCurlDensity]
  ring

/-- Matching the spatial vorticity by a single simple two-form forces a
temporal mismatch in the vorticity direction whenever viscous helicity
production is nonzero. The estimate is division-free at a vorticity zero. -/
theorem simple_temporal_error (nu : ℝ) (u : VelocityField) (x : Space)
    (a b : Space) (s t : ℝ) (h : wedgeSpatial a b = staticCurl u x) :
    let d : Space := fun i => momentumComponent nu u x i - (s * b i - t * a i)
    (nu * curlCurlDensity u x)^2 ≤
      (∑ i, d i ^ 2) * (∑ i, staticCurl u x i ^ 2) := by
  intro d
  have hz := simple_wedgeSquare_zero a b s t
  rw [h] at hz
  have hm := momentum_wedgeSquare nu u x
  unfold wedgeSquareDensity at hz hm
  unfold viscousHelicityDissipationDensity at hm
  have he : ∑ i, d i * staticCurl u x i = -(nu * curlCurlDensity u x) := by
    simp only [d, sub_mul, Finset.sum_sub_distrib]
    simp only [sub_mul, Finset.sum_sub_distrib] at hz
    linarith
  rw [← neg_sq (nu * curlCurlDensity u x), ← he]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d (staticCurl u x)

/-- Named conditional producer hypothesis (NOT proved in this slice):
for a velocity evolution `u`, the time derivative of total helicity
equals the integrated viscous dissipation density.  The producer is
the PDE time-evolution / integration-by-parts argument for `u`; this
file supplies only the instantaneous integrand identities above and
the conditional consequences below.  Smoothness / decay hypotheses
needed for the producer's integration by parts are part of this
named hypothesis, not discharged here. -/
def helicityEvolutionLaw (u : VelocityEvolution) (nu : ℝ) (t : ℝ) : Prop :=
  deriv (fun s => ∫ x : Space, helicityDensityOf (u s) x) t
    = ∫ x : Space, viscousHelicityDissipationDensity nu (u t) x

/-- **Euler helicity conservation (conditional)**: under the producer
hypothesis at `ν = 0`, `dH/dt = 0`, since the dissipation integrand
vanishes identically. -/
theorem euler_helicity_time_derivative_zero_of_law (u : VelocityEvolution) (t : ℝ)
    (h : helicityEvolutionLaw u 0 t) :
    deriv (fun s => ∫ x : Space, helicityDensityOf (u s) x) t = 0 := by
  have h' : deriv (fun s => ∫ x : Space, helicityDensityOf (u s) x) t
      = ∫ x : Space, viscousHelicityDissipationDensity 0 (u t) x := h
  rw [h']
  have hzero : (fun x : Space => viscousHelicityDissipationDensity 0 (u t) x)
      = fun _ => (0 : ℝ) :=
    funext fun x => viscousHelicityDissipationDensity_euler_zero (u t) x
  rw [hzero]
  exact MeasureTheory.integral_zero _ _

/-- **Navier--Stokes viscous helicity dissipation (conditional)**:
under the producer hypothesis, `dH/dt = -2ν ∫ ω·(curl ω)`. -/
theorem viscous_helicity_time_derivative_of_law (u : VelocityEvolution) (nu : ℝ) (t : ℝ)
    (h : helicityEvolutionLaw u nu t) :
    deriv (fun s => ∫ x : Space, helicityDensityOf (u s) x) t
      = -2 * nu * ∫ x : Space, curlCurlDensity (u t) x := by
  have h' : deriv (fun s => ∫ x : Space, helicityDensityOf (u s) x) t
      = ∫ x : Space, viscousHelicityDissipationDensity nu (u t) x := h
  rw [h']
  unfold viscousHelicityDissipationDensity
  rw [MeasureTheory.integral_const_mul]

/-- **The contrast is the theorem (conditional)**: Euler (`ν = 0`)
conserves helicity, Navier--Stokes (`ν ≠ 0`) dissipates it at rate
`-2ν ∫ ω·(curl ω)` — both from the same producer hypothesis, with
the unconditional integrand identity
`dissipation = -2ν ω·(curl ω)` and its `ν = 0` vanishing. -/
theorem helicity_euler_vs_viscous_contrast (u : VelocityEvolution) (nu : ℝ) (t : ℝ)
    (h0 : helicityEvolutionLaw u 0 t) (hnu : helicityEvolutionLaw u nu t) :
    deriv (fun s => ∫ x : Space, helicityDensityOf (u s) x) t = 0
      ∧ deriv (fun s => ∫ x : Space, helicityDensityOf (u s) x) t
        = -2 * nu * ∫ x : Space, curlCurlDensity (u t) x :=
  ⟨euler_helicity_time_derivative_zero_of_law u t h0,
   viscous_helicity_time_derivative_of_law u nu t hnu⟩

end Navier.Analysis.SpinorMadelungYangMillsBridge

#print axioms Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf_eq_chernSimons
#print axioms Navier.Analysis.SpinorMadelungYangMillsBridge.viscousHelicityDissipationDensity_eq
#print axioms Navier.Analysis.SpinorMadelungYangMillsBridge.viscousHelicityDissipationDensity_euler_zero
#print axioms Navier.Analysis.SpinorMadelungYangMillsBridge.euler_helicity_time_derivative_zero_of_law
#print axioms Navier.Analysis.SpinorMadelungYangMillsBridge.viscous_helicity_time_derivative_of_law
#print axioms Navier.Analysis.SpinorMadelungYangMillsBridge.helicity_euler_vs_viscous_contrast
#print axioms Navier.Analysis.SpinorMadelungYangMillsBridge.simple_wedgeSquare_zero
#print axioms Navier.Analysis.SpinorMadelungYangMillsBridge.momentum_wedgeSquare
#print axioms Navier.Analysis.SpinorMadelungYangMillsBridge.simple_temporal_error
