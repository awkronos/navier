import Navier.Analysis.CompactSupportHelicity
import Navier.Analysis.EnergyConvectionCancellation
import Navier.Analysis.EnergyPressureCancellation
import Navier.Analysis.EnergyViscousIntegral
import Navier.Analysis.VorticityTransport
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The steady viscous obstruction for the compact-support helicity carrier

This file kernel-falsifies the natural steady attempt at a nonzero witness
for `CompactSupportHelicity.CompactSupportClassicalSolution`: a
time-independent (steady) compact-support classical solution at positive
viscosity is necessarily zero.

The obstruction is the exact energy identity, discharged with the
compact-support integration-by-parts machinery of
`CompactSupportHelicity` (so no flux decay hypothesis is needed beyond
compact support itself):

* the convection work `∫ (u·∇)u · u` is the integral of the divergence of
  the kinetic-energy flux (`convection_work_eq_staticDivergence_of_incompressible`),
  hence `0`;
* the pressure work `∫ ∇p · u` is the integral of the divergence of the
  pressure flux `p • u` (`pressure_work_eq_staticDivergence`), hence `0`;
* the viscous work is `∫ Δu · u = - ∫ |∇u|²`
  (`laplacian_work_eq_divergence_sub_derivativeEnergy` with the viscous
  flux), the right side being minus a nonnegative density.

Dotting the steady momentum equation `0 + (u·∇)u = νΔu - ∇p` with `u` and
integrating gives `0 = -ν ∫ |∇u|²`.  For `ν > 0` this forces `∇u ≡ 0`, so
`u` is constant, and a constant compact-support (equivalently, finite-energy)
field on `ℝ³` is `0`.

Consequences for the carrier: the steady route cannot produce the nonzero
witness the helicity consumer wants at `ν > 0`.  What this file does *not*
falsify — and does not claim to — is a genuinely time-dependent solution or
the inviscid `ν = 0` steady (Euler) route, for which the energy identity
above is vacuous (`0 = 0`) and the obstruction would have to come from
unique continuation, which is not in the repository.  The file is
append-only; no existing theorem is modified.
-/

set_option autoImplicit false

noncomputable section

open Navier
open Navier.Analysis.CompactSupportHelicity
open Navier.Analysis.EnergyViscousDissipation
open MeasureTheory
open scoped BigOperators Matrix ContDiff Topology

namespace Navier.Analysis.CompactSupportSteadyObstruction

/-- Integrability of the static divergence of a `C^∞` compactly supported
flux field, by the per-component directional integration-by-parts pattern of
`CompactSupportHelicity.integral_staticDivergence_eq_zero`.  This is the
boundary-removal step that compact support supplies for free. -/
theorem integrable_staticDivergence_of_compactFlux {G : VelocityField}
    (hG : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => G x i))
    (hGsupp : HasCompactSupport G) :
    Integrable (fun x => staticDivergence G x) volume := by
  have hsupp_i : ∀ i : Fin 3, HasCompactSupport (fun x => G x i) :=
    fun i => hasCompactSupport_apply hGsupp i
  have hintD : ∀ i : Fin 3,
      Integrable (fun x => fderiv ℝ (fun y => G y i) x (basisVector i)) volume := by
    intro i
    apply Continuous.integrable_of_hasCompactSupport _
      (CutoffIntegrationByParts.hasCompactSupport_fderiv_apply (hsupp_i i) _)
    exact ((hG i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hfun : (fun x => staticDivergence G x) =
      fun x => ∑ i : Fin 3, fderiv ℝ (fun y => G y i) x (basisVector i) := by
    funext x
    rw [staticDivergence]
    apply Finset.sum_congr rfl
    intro i _
    exact fderiv_apply_component G x
      (fun k => ((hG k).differentiable (by norm_num)).differentiableAt) _ _
  rw [hfun]
  exact integrable_finsetSum Finset.univ (fun i _ => hintD i)

/-- **Steady viscous obstruction.**  A time-independent
`CompactSupportClassicalSolution` at positive viscosity is identically
zero: the steady attempt at a nonzero compact-support witness is
kernel-false, with the energy identity `0 = -ν∫|∇u|²` as the exact
obstruction. -/
theorem steady_compactSupportClassicalSolution_eq_zero
    {ν : ℝ} (hν : 0 < ν) {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p)
    (hsteady : ∀ t, u t = u 0) :
    ∀ t x, u t x = 0 := by
  set w : VelocityField := u 0 with hw_def
  have hw_supp : HasCompactSupport w := hasCompactSupport_slice u hsol.uniformSupport 0
  have hw : ContDiff ℝ ∞ w := by
    rw [hw_def]
    exact contDiff_iff_contDiffAt.mpr fun y =>
      VorticityTransport.contDiffAt_spatial_slice hsol.sol.velocity_smooth le_rfl y
  have hp : ContDiff ℝ ∞ (p 0) := by
    exact contDiff_iff_contDiffAt.mpr fun y =>
      VorticityTransport.contDiffAt_spatial_slice hsol.sol.pressure_smooth le_rfl y
  have hdiff : ∀ x, DifferentiableAt ℝ w x :=
    fun x => hw.differentiable (by norm_num) x
  have hpdiff : ∀ x, DifferentiableAt ℝ (p 0) x :=
    fun x => hp.differentiable (by norm_num) x
  -- Coordinate-derivative fields are `C^∞`.
  have hcoordCont : ∀ j : Fin 3,
      ContDiff ℝ ∞ (fun x => fderiv ℝ w x (basisVector j)) :=
    fun j => (hw.fderiv_right (by simp)).clm_apply contDiff_const
  have hcoordDiff : ∀ (j : Fin 3) (x : Space),
      DifferentiableAt ℝ (coordinateDerivativeField w j) x :=
    fun j x => (hcoordCont j).differentiable (by norm_num) x
  -- Kinetic-energy density is `C^∞`.
  have hdensCont : ContDiff ℝ ∞ (kineticEnergyDensity w) := by
    have hsum : ContDiff ℝ ∞ (fun x => ∑ i : Fin 3, w x i * w x i) :=
      ContDiff.sum fun i _ => ((contDiff_pi.mp hw) i).mul ((contDiff_pi.mp hw) i)
    exact contDiff_const.mul hsum
  -- Flux 1: kinetic-energy flux.
  have hfluxK : ∀ i : Fin 3,
      ContDiff ℝ ∞ (fun x => kineticEnergyFlux w x i) := by
    intro i
    have heq : (fun x => kineticEnergyFlux w x i) =
        fun x => kineticEnergyDensity w x * w x i := by
      funext x
      simp [kineticEnergyFlux]
    rw [heq]
    exact hdensCont.mul ((contDiff_pi.mp hw) i)
  have hfluxKsupp : HasCompactSupport (kineticEnergyFlux w) := by
    apply HasCompactSupport.of_support_subset_isCompact hw_supp
    intro x hx
    rw [Function.mem_support] at hx
    exact subset_closure (Function.mem_support.mpr
      (fun h => hx (by simp [kineticEnergyFlux, h])))
  -- Flux 2: pressure flux `p • w`.
  have hfluxP : ∀ i : Fin 3,
      ContDiff ℝ ∞ (fun x => (p 0 x • w x) i) := by
    intro i
    have heq : (fun x => (p 0 x • w x) i) = fun x => p 0 x * w x i := by
      funext x
      simp
    rw [heq]
    exact hp.mul ((contDiff_pi.mp hw) i)
  have hfluxPsupp : HasCompactSupport (fun x => p 0 x • w x) := by
    apply HasCompactSupport.of_support_subset_isCompact hw_supp
    intro x hx
    rw [Function.mem_support] at hx
    exact subset_closure (Function.mem_support.mpr
      (fun h => hx (by rw [h]; simp)))
  -- Flux 3: viscous flux.
  have hfluxV : ∀ j : Fin 3,
      ContDiff ℝ ∞ (fun x => viscousEnergyFlux w x j) := by
    intro j
    have heq : (fun x => viscousEnergyFlux w x j) =
        fun x => ∑ i : Fin 3, coordinateDerivativeField w j x i * w x i := by
      funext x
      rfl
    rw [heq]
    apply ContDiff.sum
    intro i _
    exact ((contDiff_pi.mp (hcoordCont j)) i).mul ((contDiff_pi.mp hw) i)
  have hfluxVsupp : HasCompactSupport (viscousEnergyFlux w) := by
    apply HasCompactSupport.of_support_subset_isCompact hw_supp
    intro x hx
    rw [Function.mem_support] at hx
    exact subset_closure (Function.mem_support.mpr
      (fun h => hx (by
        have : viscousEnergyFlux w x = 0 := by
          funext j
          simp [viscousEnergyFlux, h]
        exact this)))
  -- Integrability of each work integrand, via its flux divergence.
  have hint_conv_div : Integrable
      (fun x => staticDivergence (kineticEnergyFlux w) x) volume :=
    integrable_staticDivergence_of_compactFlux hfluxK hfluxKsupp
  have hint_press_div : Integrable
      (fun x => staticDivergence (fun y => p 0 y • w y) x) volume :=
    integrable_staticDivergence_of_compactFlux hfluxP hfluxPsupp
  have hint_visc_div : Integrable
      (fun x => staticDivergence (viscousEnergyFlux w) x) volume :=
    integrable_staticDivergence_of_compactFlux hfluxV hfluxVsupp
  have hint_lapwork : Integrable
      (fun x => ∑ i : Fin 3, laplacian u 0 x i * w x i) volume :=
    integrable_dotSum
      (CompactSupportHelicity.contDiff_laplacian_slice hsol.sol le_rfl).continuous
      hw.continuous hw_supp
  have hint_presswork : Integrable
      (fun x => ∑ i : Fin 3, pressureGradient p 0 x i * w x i) volume := by
    apply hint_press_div.congr
    exact Filter.Eventually.of_forall fun x =>
      (pressure_work_eq_staticDivergence u p 0 le_rfl x hsol.sol.incompressible
        (hdiff x) (hpdiff x)).symm
  have hint_density : Integrable (fun x => derivativeEnergyDensity w x) volume := by
    have hpoint : ∀ x, (∑ i : Fin 3, laplacian u 0 x i * w x i) =
        staticDivergence (viscousEnergyFlux w) x - derivativeEnergyDensity w x :=
      fun x => laplacian_work_eq_divergence_sub_derivativeEnergy u 0 x
        (hdiff x) (fun j => hcoordDiff j x)
    apply (hint_visc_div.sub hint_lapwork).congr
    exact Filter.Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]
      linarith [hpoint x]
  -- The three integrated identities.
  have hconv_int : (∫ x : Space,
      ∑ i : Fin 3, convection u 0 x i * w x i) = 0 := by
    have hfun : (fun x : Space => ∑ i : Fin 3, convection u 0 x i * w x i) =
        fun x => staticDivergence (kineticEnergyFlux w) x :=
      funext fun x => convection_work_eq_staticDivergence_of_incompressible
        u 0 le_rfl x (hdiff x) hsol.sol.incompressible
    rw [hfun]
    exact integral_staticDivergence_eq_zero hfluxK hfluxKsupp
  have hpress_int : (∫ x : Space,
      ∑ i : Fin 3, pressureGradient p 0 x i * w x i) = 0 := by
    have hfun : (fun x : Space => ∑ i : Fin 3, pressureGradient p 0 x i * w x i) =
        fun x => staticDivergence (fun y => p 0 y • w y) x :=
      funext fun x => pressure_work_eq_staticDivergence u p 0 le_rfl x
        hsol.sol.incompressible (hdiff x) (hpdiff x)
    rw [hfun]
    exact integral_staticDivergence_eq_zero hfluxP hfluxPsupp
  have hlap_int : (∫ x : Space, ∑ i : Fin 3, laplacian u 0 x i * w x i) =
      -∫ x : Space, derivativeEnergyDensity w x := by
    have hpoint : ∀ x, (∑ i : Fin 3, laplacian u 0 x i * w x i) =
        staticDivergence (viscousEnergyFlux w) x - derivativeEnergyDensity w x :=
      fun x => laplacian_work_eq_divergence_sub_derivativeEnergy u 0 x
        (hdiff x) (fun j => hcoordDiff j x)
    calc (∫ x : Space, ∑ i : Fin 3, laplacian u 0 x i * w x i)
        = ∫ x : Space, (staticDivergence (viscousEnergyFlux w) x -
            derivativeEnergyDensity w x) :=
          integral_congr_ae (Filter.Eventually.of_forall hpoint)
      _ = (∫ x : Space, staticDivergence (viscousEnergyFlux w) x) -
            ∫ x : Space, derivativeEnergyDensity w x :=
          integral_sub hint_visc_div hint_density
      _ = -∫ x : Space, derivativeEnergyDensity w x := by
          rw [integral_staticDivergence_eq_zero hfluxV hfluxVsupp]
          ring
  -- Dot the steady equation with `w` and integrate.
  have htd : ∀ x, timeDerivative u 0 x = 0 := by
    intro x
    have hconst : (fun s : ℝ => u s x) = fun _ => u 0 x :=
      funext fun s => by rw [hsteady s]
    unfold timeDerivative
    rw [hconst]
    simp
  have hdot : ∀ x, (∑ i : Fin 3, convection u 0 x i * w x i) =
      ν * (∑ i : Fin 3, laplacian u 0 x i * w x i) -
        (∑ i : Fin 3, pressureGradient p 0 x i * w x i) := by
    intro x
    have heq := hsol.sol.equation 0 le_rfl x
    simp only [zeroForce, add_zero] at heq
    rw [htd x, zero_add] at heq
    have hcomp : ∀ i : Fin 3, convection u 0 x i =
        ν * laplacian u 0 x i - pressureGradient p 0 x i := by
      intro i
      have hi := congrFun heq i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      linarith [hi]
    calc (∑ i : Fin 3, convection u 0 x i * w x i)
        = ∑ i : Fin 3, (ν * laplacian u 0 x i - pressureGradient p 0 x i) * w x i :=
          Finset.sum_congr rfl fun i _ => congrArg (· * w x i) (hcomp i)
      _ = ∑ i : Fin 3, (ν * (laplacian u 0 x i * w x i) -
            pressureGradient p 0 x i * w x i) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ν * (∑ i : Fin 3, laplacian u 0 x i * w x i) -
            (∑ i : Fin 3, pressureGradient p 0 x i * w x i) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hInt : (∫ x : Space, ∑ i : Fin 3, convection u 0 x i * w x i) =
      ν * (∫ x : Space, ∑ i : Fin 3, laplacian u 0 x i * w x i) -
        (∫ x : Space, ∑ i : Fin 3, pressureGradient p 0 x i * w x i) := by
    rw [show (fun x : Space => ∑ i : Fin 3, convection u 0 x i * w x i) =
        fun x => ν * (∑ i : Fin 3, laplacian u 0 x i * w x i) -
          (∑ i : Fin 3, pressureGradient p 0 x i * w x i) from funext hdot]
    rw [integral_sub (hint_lapwork.const_mul ν) hint_presswork, integral_const_mul]
  have hdens_int_zero : (∫ x : Space, derivativeEnergyDensity w x) = 0 := by
    rw [hconv_int, hpress_int, hlap_int] at hInt
    have hνD : ν * (∫ x : Space, derivativeEnergyDensity w x) = 0 := by
      linear_combination hInt
    exact (mul_eq_zero.mp hνD).resolve_left (ne_of_gt hν)
  -- The nonnegative density vanishes pointwise.
  have hdensCont : Continuous (fun x => derivativeEnergyDensity w x) := by
    unfold derivativeEnergyDensity
    apply continuous_finsetSum
    intro j _
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp (hcoordCont j).continuous).pow 2
  have hdens_zero : ∀ x, derivativeEnergyDensity w x = 0 := by
    have hae : (fun x => derivativeEnergyDensity w x) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun x => derivativeEnergyDensity_nonneg w x) hint_density).mp hdens_int_zero
    have hall : (fun x => derivativeEnergyDensity w x) = 0 :=
      (Continuous.ae_eq_iff_eq volume hdensCont continuous_const).mp hae
    intro x
    exact congrFun hall x
  have hderiv_zero : ∀ x j k, coordinateDerivativeField w j x k = 0 := by
    intro x j k
    have hx := hdens_zero x
    unfold derivativeEnergyDensity at hx
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _)).mp hx j (Finset.mem_univ j)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg _)).mp hj k (Finset.mem_univ k)
    exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp hk
  -- Hence `w` is constant, and finite energy forces the constant to be `0`.
  have hfderiv_zero : ∀ x, fderiv ℝ w x = 0 := by
    intro x
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = ∑ i : Fin 3, (v i) • basisVector i := by
      rw [show (∑ i : Fin 3, (v i) • basisVector i) =
          ∑ i : Fin 3, Pi.single i (v i) from
        Finset.sum_congr rfl (fun i _ => by
          simp only [basisVector]
          rw [← Pi.single_smul, smul_eq_mul, mul_one])]
      funext j
      exact (Fintype.sum_pi_single j v).symm
    rw [hv, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul]
    have hzero : fderiv ℝ w x (basisVector i) = 0 := by
      funext k
      exact hderiv_zero x i k
    rw [hzero]
    simp
  have hconst : ∀ x, w x = w 0 :=
    fun x => is_const_of_fderiv_eq_zero (hw.differentiable (by norm_num)) hfderiv_zero x 0
  have hfin := hsol.sol.finite_energy 0 le_rfl
  have hfun : (fun x : Space => ‖w x‖ ^ 2) = fun _ => ‖w 0‖ ^ 2 :=
    funext fun x => by rw [hconst x]
  rw [hfun] at hfin
  have hw0 : w 0 = 0 := by
    rcases integrable_const_iff.mp hfin with h0 | hfinmeas
    · have hnorm : ‖w 0‖ = 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
        simpa using this
      exact norm_eq_zero.mp hnorm
    · exfalso
      exact (not_isFiniteMeasure_iff).mpr (by simp) hfinmeas
  intro t x
  rw [hsteady t, hconst x, hw0]

end Navier.Analysis.CompactSupportSteadyObstruction

#print axioms Navier.Analysis.CompactSupportSteadyObstruction.integrable_staticDivergence_of_compactFlux
#print axioms Navier.Analysis.CompactSupportSteadyObstruction.steady_compactSupportClassicalSolution_eq_zero
