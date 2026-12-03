import Navier.Analysis.WholeSpaceHeatThirdDerivative

/-!
# Viscous pairing for the whole-space solenoidal heat test

This file consumes the square-integrable third heat-kernel derivatives to
justify the cutoff-free viscous integrand attached to the actual field
`curl (G a)`.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal NNReal Topology ContDiff Matrix
open MeasureTheory Filter

namespace Navier.Analysis.WholeSpaceSolenoidalHeatViscousIntegrability

open Navier
open Navier.Analysis
open Navier.Analysis.Vorticity
open Navier.Analysis.HeatSemigroupSmoothing
open Navier.Analysis.CriticalControlDecomposition
open Navier.Analysis.WholeSpaceSolenoidalHeatApproximation
open Navier.Analysis.WholeSpaceSolenoidalHeatMixedDomination
open Navier.Analysis.WholeSpaceHeatThirdDerivative

private theorem firstDirectional_constLinearCombination
    {F H : Space → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (c d : ℝ) (direction : Fin 3) (x : Space) :
    fderiv ℝ (fun y : Space => F y * c - H y * d) x (basisVector direction) =
      fderiv ℝ F x (basisVector direction) * c -
        fderiv ℝ H x (basisVector direction) * d := by
  rw [fderiv_fun_sub]
  · change (fderiv ℝ (F * fun _ : Space => c) x -
        fderiv ℝ (H * fun _ : Space => d) x) (basisVector direction) = _
    rw [fderiv_mul
        ((hF.differentiable (by norm_num)).differentiableAt)
        (differentiableAt_const c),
      fderiv_mul
        ((hH.differentiable (by norm_num)).differentiableAt)
        (differentiableAt_const d)]
    simp only [sub_apply, add_apply, smul_apply, fderiv_const_apply,
      zero_apply, mul_zero, smul_eq_mul]
    ring
  · exact ((hF.mul contDiff_const).differentiable (by norm_num)).differentiableAt
  · exact ((hH.mul contDiff_const).differentiable (by norm_num)).differentiableAt

/-- Two directional derivatives commute with a fixed scalar linear
combination.  This is the exact product-free algebra left after expanding the
curl of the constant-polarized Gaussian potential. -/
private theorem secondDirectional_constLinearCombination
    {F H : Space → ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (c d : ℝ) (direction : Fin 3) (x : Space) :
    fderiv ℝ
        (fun z : Space =>
          fderiv ℝ (fun y : Space => F y * c - H y * d) z
            (basisVector direction))
        x (basisVector direction) =
      fderiv ℝ
          (fun z : Space => fderiv ℝ F z (basisVector direction))
          x (basisVector direction) * c -
        fderiv ℝ
          (fun z : Space => fderiv ℝ H z (basisVector direction))
          x (basisVector direction) * d := by
  have hfirst :
      (fun z : Space =>
          fderiv ℝ (fun y : Space => F y * c - H y * d) z
            (basisVector direction)) =
        fun z : Space =>
          fderiv ℝ F z (basisVector direction) * c -
            fderiv ℝ H z (basisVector direction) * d :=
    funext fun z => firstDirectional_constLinearCombination hF hH c d direction z
  rw [hfirst]
  exact firstDirectional_constLinearCombination
    (Navier.Analysis.CutoffIntegrationByParts.contDiff_fderiv_apply hF (basisVector direction))
    (Navier.Analysis.CutoffIntegrationByParts.contDiff_fderiv_apply hH (basisVector direction))
    c d direction x

/-- **Actual cutoff-free viscous summand.**  Every diagonal second derivative
of every component of `curl (G_t(x₀-·) a)`, paired with any component of a
preterminal finite-energy velocity slice, is integrable.  Summing this theorem
over `direction` is precisely the spatial integrability required by the
viscous part of `lerayWeakRhs` after the cutoff is removed. -/
theorem SolvesBefore.integrable_secondDirectional_backwardHeatCurlField_mul_velocity
    {μ T : ℝ} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : SolvesBefore μ T u p) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s < T)
    {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) (x₀ a : Space)
    (direction fieldComponent velocityComponent : Fin 3) :
    Integrable (fun y : Space =>
      fderiv ℝ
          (fun z : Space =>
            fderiv ℝ
              (fun w : Space => backwardHeatCurlField κ τ x₀ a w fieldComponent)
              z (basisVector direction))
          y (basisVector direction) * u s y velocityComponent) := by
  let K : Space → ℝ := fun y => heatKernel κ τ (x₀ - y)
  have hK : ContDiff ℝ ∞ K :=
    Navier.Analysis.WholeSpaceCutoffLimit.heatKernel_translate_contDiff κ τ x₀
  have hDK : ∀ q : Fin 3, ContDiff ℝ ∞
      (fun y : Space => fderiv ℝ K y (basisVector q)) := fun q =>
    Navier.Analysis.CutoffIntegrationByParts.contDiff_fderiv_apply
      hK (basisVector q)
  have hpair : ∀ q : Fin 3, Integrable (fun y : Space =>
      fderiv ℝ
          (fun y' : Space =>
            fderiv ℝ (fun z : Space => fderiv ℝ K z (basisVector q))
              y' (basisVector direction))
          y (basisVector direction) * u s y velocityComponent) := fun q =>
    Navier.Analysis.WholeSpaceHeatThirdDerivative.SolvesBefore.integrable_thirdHeatKernel_translate_mul_velocity
      hsol hs0 hsT hκ hτ x₀ q direction direction velocityComponent
  have hcase : ∀ (f : Space → ℝ) (q₁ q₂ : Fin 3) (c₁ c₂ : ℝ),
      f = (fun w => fderiv ℝ K w (basisVector q₁) * c₁ - fderiv ℝ K w (basisVector q₂) * c₂) →
      Integrable (fun y : Space =>
        fderiv ℝ
            (fun z : Space => fderiv ℝ f z (basisVector direction))
            y (basisVector direction) * u s y velocityComponent) := by
    intro f q₁ q₂ c₁ c₂ hf
    have hcomb := secondDirectional_constLinearCombination (hDK q₁) (hDK q₂) c₁ c₂ direction
    apply (((hpair q₁).const_mul c₁).sub ((hpair q₂).const_mul c₂)).congr
    filter_upwards with y
    rw [hf, hcomb]
    simp only [Pi.sub_apply]
    ring
  fin_cases fieldComponent
  · exact hcase _ 1 2 (a 2) (a 1) (backwardHeatCurlField_component_zero κ τ x₀ a)
  · exact hcase _ 2 0 (a 0) (a 2) (backwardHeatCurlField_component_one κ τ x₀ a)
  · exact hcase _ 0 1 (a 1) (a 0) (backwardHeatCurlField_component_two κ τ x₀ a)

end Navier.Analysis.WholeSpaceSolenoidalHeatViscousIntegrability

-- Single public home of `SolvesBefore.integrable_secondDirectional_backwardHeatCurlField_mul_velocity`.
-- `WholeSpaceSolenoidalHeatViscousLimit.lean` (salvage copy `9860d00`, 2026-09-10) dot-extended the same
-- row onto the same parent owned by `CriticalControlDecomposition`, which makes the bare dotted term
-- ambiguous for any consumer that opens both namespaces; that file was byte-identical here except for its
-- `maxHeartbeats` option, so it is deleted and its `#print axioms` trace moved onto the surviving row.
#print axioms Navier.Analysis.WholeSpaceSolenoidalHeatViscousIntegrability.SolvesBefore.integrable_secondDirectional_backwardHeatCurlField_mul_velocity
