import Navier.Analysis.CompactSupportSteadyObstruction
import Navier.Analysis.EnergyInstantaneousIntegralBalance
import Navier.Analysis.EnergyTimeDerivative
import Navier.Analysis.EnergyViscousDissipation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# The time-dependent route for the compact-support helicity carrier

This file takes the route left open by
`CompactSupportSteadyObstruction.steady_compactSupportClassicalSolution_eq_zero`:
a genuinely time-dependent nonzero `CompactSupportClassicalSolution` witness
at positive viscosity.  The verdict is that the energy identity does **not**
kernel-falsify that route; it yields instead the exact obstruction in the form

`∫ ∂ₜu · u = -ν ∫ |∇u|²`     at every `t ≥ 0`,

with the left side free (the steady proof used `∂ₜu = 0` to kill it).  In
particular:

* **Instantaneous rest forces zero** (`instantaneous_rest_eq_zero`): if the
  time-derivative slice vanishes at one instant `t ≥ 0`, that slice is `0`.
  So a nonzero witness must satisfy `∂ₜu(t) ≠ 0` at every instant it is
  nonzero (`timeDerivative_ne_zero_of_ne_zero`).  The steady theorem is the
  special case in which rest holds at every instant.

* **Strict dissipation** (`timeDerivative_work_neg_of_ne_zero`): at any
  instant the slice is nonzero, `∫ ∂ₜu·u < 0` for `ν > 0`.  The energy
  identity is thus a one-way budget, not a contradiction: it rules out
  energy-nonincreasing slices, but a decaying nonzero slice is exactly what
  the identity permits.  No theorem in this file excludes it.

That is as far as the energy identity goes, and in a precise sense it is the
whole exact obstruction available from the repository's machinery: a full
falsification of the time-dependent route would need a unique-continuation
principle for the parabolic Navier–Stokes system (vanishing outside the
uniform support on a time interval forces vanishing everywhere), and no such
principle — nor spatial analyticity of classical solutions from which it
would follow — is in this repository.  This file therefore does not claim
that a nonzero time-dependent witness exists, and does not claim that none
does; it records the exact necessary condition any such witness must meet,
kernel-verified, and the point at which the steady falsification breaks.

The new content over the guarded
`EnergyInstantaneousIntegralBalance.integral_kineticEnergyDensity_timeDerivative_eq_neg_viscousDissipation`
is that all of its flux integrability guards are **discharged** on the
compact-support carrier: compact support plus `C^∞` slices give integrability
of every flux component and of its coordinate derivative, and of the
derivative-energy density, with no extra decay hypothesis.  The file is
append-only; no existing theorem is modified.
-/

set_option autoImplicit false

noncomputable section

open Navier
open Navier.Analysis.CompactSupportHelicity
open Navier.Analysis.EnergyViscousDissipation
open MeasureTheory
open scoped BigOperators Matrix ContDiff Topology

namespace Navier.Analysis.CompactSupportTimeDependentObstruction

/-!
## Slice regularity and support
-/

/-- The velocity slice of a compact-support classical solution is `C^∞`. -/
theorem contDiff_velocity_slice {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (u t) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    VorticityTransport.contDiffAt_spatial_slice hsol.sol.velocity_smooth ht y

/-- The pressure slice of a compact-support classical solution is `C^∞`. -/
theorem contDiff_pressure_slice {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (p t) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    VorticityTransport.contDiffAt_spatial_slice hsol.sol.pressure_smooth ht y

/-- Every coordinate-derivative field of a velocity slice is `C^∞`. -/
theorem contDiff_coordinateDerivativeField_slice {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p) {t : ℝ} (ht : 0 ≤ t)
    (j : Fin 3) :
    ContDiff ℝ ∞ (coordinateDerivativeField (u t) j) :=
  ((contDiff_velocity_slice hsol ht).fderiv_right (by simp)).clm_apply contDiff_const

/-!
## The three energy fluxes on a slice
-/

/-- The kinetic-energy flux of a slice is `C^∞` in every component. -/
theorem contDiff_kineticEnergyFlux_slice {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => kineticEnergyFlux (u t) x i) := by
  have hw : ContDiff ℝ ∞ (u t) := contDiff_velocity_slice hsol ht
  have hdensCont : ContDiff ℝ ∞ (kineticEnergyDensity (u t)) := by
    have hsum : ContDiff ℝ ∞ (fun x => ∑ i : Fin 3, u t x i * u t x i) :=
      ContDiff.sum fun i _ => ((contDiff_pi.mp hw) i).mul ((contDiff_pi.mp hw) i)
    exact contDiff_const.mul hsum
  intro i
  have heq : (fun x => kineticEnergyFlux (u t) x i) =
      fun x => kineticEnergyDensity (u t) x * u t x i := by
    funext x
    simp [kineticEnergyFlux]
  rw [heq]
  exact hdensCont.mul ((contDiff_pi.mp hw) i)

/-- The pressure flux `p • u` of a slice is `C^∞` in every component. -/
theorem contDiff_pressureFlux_slice {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => (p t x • u t x) i) := by
  have hw : ContDiff ℝ ∞ (u t) := contDiff_velocity_slice hsol ht
  have hp : ContDiff ℝ ∞ (p t) := contDiff_pressure_slice hsol ht
  intro i
  have heq : (fun x => (p t x • u t x) i) = fun x => p t x * u t x i := by
    funext x
    simp
  rw [heq]
  exact hp.mul ((contDiff_pi.mp hw) i)

/-- The viscous flux of a slice is `C^∞` in every component. -/
theorem contDiff_viscousFlux_slice {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    ∀ j : Fin 3, ContDiff ℝ ∞ (fun x => viscousEnergyFlux (u t) x j) := by
  have hw : ContDiff ℝ ∞ (u t) := contDiff_velocity_slice hsol ht
  intro j
  have heq : (fun x => viscousEnergyFlux (u t) x j) =
      fun x => ∑ i : Fin 3, coordinateDerivativeField (u t) j x i * u t x i := by
    funext x
    rfl
  rw [heq]
  apply ContDiff.sum
  intro i _
  exact ((contDiff_pi.mp (contDiff_coordinateDerivativeField_slice hsol ht j)) i).mul
    ((contDiff_pi.mp hw) i)

/-- The kinetic-energy flux is compactly supported (in the velocity support). -/
theorem hasCompactSupport_kineticEnergyFlux_slice {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p) {t : ℝ} :
    HasCompactSupport (kineticEnergyFlux (u t)) := by
  have hw_supp : HasCompactSupport (u t) := hasCompactSupport_slice u hsol.uniformSupport t
  apply HasCompactSupport.of_support_subset_isCompact hw_supp
  intro x hx
  rw [Function.mem_support] at hx
  exact subset_closure (Function.mem_support.mpr
    (fun h => hx (by simp [kineticEnergyFlux, h])))

/-- The pressure flux is compactly supported (in the velocity support). -/
theorem hasCompactSupport_pressureFlux_slice {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p) {t : ℝ} :
    HasCompactSupport (fun x => p t x • u t x) := by
  have hw_supp : HasCompactSupport (u t) := hasCompactSupport_slice u hsol.uniformSupport t
  apply HasCompactSupport.of_support_subset_isCompact hw_supp
  intro x hx
  rw [Function.mem_support] at hx
  exact subset_closure (Function.mem_support.mpr
    (fun h => hx (by rw [h]; simp)))

/-- The viscous flux is compactly supported (in the velocity support). -/
theorem hasCompactSupport_viscousFlux_slice {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p) {t : ℝ} :
    HasCompactSupport (viscousEnergyFlux (u t)) := by
  have hw_supp : HasCompactSupport (u t) := hasCompactSupport_slice u hsol.uniformSupport t
  apply HasCompactSupport.of_support_subset_isCompact hw_supp
  intro x hx
  rw [Function.mem_support] at hx
  exact subset_closure (Function.mem_support.mpr
    (fun h => hx (by
      have hz : viscousEnergyFlux (u t) x = 0 := by
        funext j
        simp [viscousEnergyFlux, h]
      exact hz)))

/-!
## Discharge of the flux-integrability guards
-/

/-- A component of a compactly supported `C^∞` field is integrable. -/
theorem integrable_component_of_contDiff_compact {F : VelocityField}
    (hF : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => F x i))
    (hFsupp : HasCompactSupport F) (i : Fin 3) :
    Integrable (fun x => F x i) volume :=
  ((hF i).continuous).integrable_of_hasCompactSupport (hasCompactSupport_apply hFsupp i)

/-- The matching coordinate derivative of a component of a compactly
supported `C^∞` field is integrable: the derivative field is continuous and
compactly supported. -/
theorem integrable_fderiv_component_of_contDiff_compact {F : VelocityField}
    (hF : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => F x i))
    (hFsupp : HasCompactSupport F) (i : Fin 3) :
    Integrable (fun x => fderiv ℝ (fun y => F y i) x (basisVector i)) volume :=
  Continuous.integrable_of_hasCompactSupport
    (((hF i).continuous_fderiv (by norm_num)).clm_apply continuous_const)
    (CutoffIntegrationByParts.hasCompactSupport_fderiv_apply
      (hasCompactSupport_apply hFsupp i) _)

/-- The derivative-energy density of a slice is integrable: it is the viscous
flux divergence minus Laplacian work, both integrable on the carrier. -/
theorem integrable_derivativeEnergyDensity_slice {ν : ℝ} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (derivativeEnergyDensity (u t)) volume := by
  have hw : ContDiff ℝ ∞ (u t) := contDiff_velocity_slice hsol ht
  have hw_supp : HasCompactSupport (u t) := hasCompactSupport_slice u hsol.uniformSupport t
  have hcoordDiff : ∀ (j : Fin 3) (x : Space),
      DifferentiableAt ℝ (coordinateDerivativeField (u t) j) x :=
    fun j x => (contDiff_coordinateDerivativeField_slice hsol ht j).differentiable
      (by norm_num) x
  have hint_visc_div : Integrable
      (fun x => staticDivergence (viscousEnergyFlux (u t)) x) volume :=
    Navier.Analysis.CompactSupportSteadyObstruction.integrable_staticDivergence_of_compactFlux
      (contDiff_viscousFlux_slice hsol ht) (hasCompactSupport_viscousFlux_slice hsol)
  have hint_lapwork : Integrable
      (fun x => ∑ i : Fin 3, laplacian u t x i * u t x i) volume :=
    integrable_dotSum
      (CompactSupportHelicity.contDiff_laplacian_slice hsol.sol ht).continuous
      hw.continuous hw_supp
  have hpoint : ∀ x, (∑ i : Fin 3, laplacian u t x i * u t x i) =
      staticDivergence (viscousEnergyFlux (u t)) x - derivativeEnergyDensity (u t) x :=
    fun x => laplacian_work_eq_divergence_sub_derivativeEnergy u t x
      (hw.differentiable (by norm_num) x) (fun j => hcoordDiff j x)
  apply (hint_visc_div.sub hint_lapwork).congr
  exact Filter.Eventually.of_forall fun x => by
    simp only [Pi.sub_apply]
    linarith [hpoint x]

/-!
## The time-dependent energy balance on the carrier
-/

/-- **Time-dependent energy balance on the compact-support carrier.**  At
every `t ≥ 0`, `∫ ∂ₜu · u = -ν ∫ |∇u|²` (the derivative-energy density), with
all flux guards discharged by compact support.  This is the exact
generalization of the steady obstruction's `0 = -ν∫|∇u|²`: the left side is
now free, so the identity constrains a time-dependent witness to strict
energy decrease but does not falsify it. -/
theorem timeDependent_energy_balance
    {ν : ℝ} {u₀ : SchwartzVelocity} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x : Space, ∑ i : Fin 3, timeDerivative u t x i * u t x i) =
      -ν * ∫ x : Space, derivativeEnergyDensity (u t) x := by
  have hw : ContDiff ℝ ∞ (u t) := contDiff_velocity_slice hsol ht
  have hp : ContDiff ℝ ∞ (p t) := contDiff_pressure_slice hsol ht
  have hdu : Differentiable ℝ (u t) := hw.differentiable (by norm_num)
  have hdp : Differentiable ℝ (p t) := hp.differentiable (by norm_num)
  have hddu : ∀ j : Fin 3, Differentiable ℝ (coordinateDerivativeField (u t) j) :=
    fun j => (contDiff_coordinateDerivativeField_slice hsol ht j).differentiable (by norm_num)
  have hK := contDiff_kineticEnergyFlux_slice hsol ht
  have hP := contDiff_pressureFlux_slice hsol ht
  have hV := contDiff_viscousFlux_slice hsol ht
  have hKsupp : HasCompactSupport (kineticEnergyFlux (u t)) :=
    hasCompactSupport_kineticEnergyFlux_slice hsol
  have hPsupp : HasCompactSupport (fun x => p t x • u t x) :=
    hasCompactSupport_pressureFlux_slice hsol
  have hVsupp : HasCompactSupport (viscousEnergyFlux (u t)) :=
    hasCompactSupport_viscousFlux_slice hsol
  have hbal :=
    EnergyInstantaneousIntegralBalance.integral_kineticEnergyDensity_timeDerivative_eq_neg_viscousDissipation
      hsol.sol t ht hdu hdp hddu
      (fun i => integrable_component_of_contDiff_compact hP hPsupp i)
      (fun i => integrable_fderiv_component_of_contDiff_compact hP hPsupp i)
      (fun i => integrable_component_of_contDiff_compact hK hKsupp i)
      (fun i => integrable_fderiv_component_of_contDiff_compact hK hKsupp i)
      (fun i => integrable_component_of_contDiff_compact hV hVsupp i)
      (fun i => integrable_fderiv_component_of_contDiff_compact hV hVsupp i)
      (integrable_derivativeEnergyDensity_slice hsol ht)
  have hfun : (fun x : Space => ∑ i : Fin 3, timeDerivative u t x i * u t x i) =
      fun x => fderivWithin ℝ (fun s : ℝ => kineticEnergyDensity (u s) x)
        (Set.Ici 0) t 1 :=
    funext fun x => (kineticEnergyDensity_timeDerivative_of_smoothVelocity
      u hsol.sol.velocity_smooth t ht x).symm
  rw [hfun]
  exact hbal

/-- The integrated energy rate is nonpositive at every instant: the exact
sign obstruction the energy identity imposes on any time-dependent witness. -/
theorem timeDerivative_work_nonpos
    {ν : ℝ} (hν : 0 ≤ ν) {u₀ : SchwartzVelocity} {u : VelocityEvolution}
    {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x : Space, ∑ i : Fin 3, timeDerivative u t x i * u t x i) ≤ 0 := by
  rw [timeDependent_energy_balance hsol ht]
  have hnn : 0 ≤ ∫ x : Space, derivativeEnergyDensity (u t) x :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun x =>
      derivativeEnergyDensity_nonneg (u t) x)
  have : 0 ≤ ν * ∫ x : Space, derivativeEnergyDensity (u t) x := mul_nonneg hν hnn
  linarith

/-!
## From vanishing dissipation integral to a vanishing slice
-/

/-- If the derivative-energy integral of a slice vanishes, the slice is
zero: the density is nonnegative and continuous, so it vanishes pointwise,
all coordinate derivatives vanish, the slice is constant, and finite energy
forces the constant to be `0`.  (The tail of the steady proof, at an
arbitrary instant.) -/
theorem eq_zero_of_densityIntegral_eq_zero
    {ν : ℝ} {u₀ : SchwartzVelocity} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p)
    {t : ℝ} (ht : 0 ≤ t)
    (hdensity_int : Integrable (derivativeEnergyDensity (u t)) volume)
    (hD : (∫ x : Space, derivativeEnergyDensity (u t) x) = 0) :
    ∀ x, u t x = 0 := by
  have hw : ContDiff ℝ ∞ (u t) := contDiff_velocity_slice hsol ht
  have hcoordCont : ∀ j : Fin 3,
      ContDiff ℝ ∞ (fun x => fderiv ℝ (u t) x (basisVector j)) :=
    fun j => (hw.fderiv_right (by simp)).clm_apply contDiff_const
  have hdensCont : Continuous (fun x => derivativeEnergyDensity (u t) x) := by
    unfold derivativeEnergyDensity
    apply continuous_finsetSum
    intro j _
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp (hcoordCont j).continuous).pow 2
  have hdens_zero : ∀ x, derivativeEnergyDensity (u t) x = 0 := by
    have hae : (fun x => derivativeEnergyDensity (u t) x) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun x => derivativeEnergyDensity_nonneg (u t) x) hdensity_int).mp hD
    have hall : (fun x => derivativeEnergyDensity (u t) x) = 0 :=
      (Continuous.ae_eq_iff_eq volume hdensCont continuous_const).mp hae
    intro x
    exact congrFun hall x
  have hderiv_zero : ∀ x j k, coordinateDerivativeField (u t) j x k = 0 := by
    intro x j k
    have hx := hdens_zero x
    unfold derivativeEnergyDensity at hx
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _)).mp hx j (Finset.mem_univ j)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg _)).mp hj k (Finset.mem_univ k)
    exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp hk
  have hfderiv_zero : ∀ x, fderiv ℝ (u t) x = 0 := by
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
    have hzero : fderiv ℝ (u t) x (basisVector i) = 0 := by
      funext k
      exact hderiv_zero x i k
    rw [hzero]
    simp
  have hconst : ∀ x, u t x = u t 0 :=
    fun x => is_const_of_fderiv_eq_zero (hw.differentiable (by norm_num)) hfderiv_zero x 0
  have hfin := hsol.sol.finite_energy t ht
  have hfun : (fun x : Space => ‖u t x‖ ^ 2) = fun _ => ‖u t 0‖ ^ 2 :=
    funext fun x => by rw [hconst x]
  rw [hfun] at hfin
  have hw0 : u t 0 = 0 := by
    rcases integrable_const_iff.mp hfin with h0 | hfinmeas
    · have hnorm : ‖u t 0‖ = 0 := by
        have hpp := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
        simpa using hpp
      exact norm_eq_zero.mp hnorm
    · exfalso
      exact (not_isFiniteMeasure_iff).mpr (by simp) hfinmeas
  intro x
  rw [hconst x, hw0]

/-!
## Consequences: rest is necessary, dissipation is strict
-/

/-- **Instantaneous rest forces zero.**  If the time-derivative slice
vanishes at one instant `t ≥ 0`, that slice is identically zero.  This is the
exact point at which the steady falsification used its hypothesis
(`∂ₜu = 0`): the proof of the steady theorem goes through instant by
instant, and a time-dependent witness must therefore move at every instant
it is nonzero. -/
theorem instantaneous_rest_eq_zero
    {ν : ℝ} (hν : 0 < ν) {u₀ : SchwartzVelocity} {u : VelocityEvolution}
    {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p)
    {t : ℝ} (ht : 0 ≤ t)
    (hrest : ∀ x, timeDerivative u t x = 0) :
    ∀ x, u t x = 0 := by
  have hbal := timeDependent_energy_balance hsol ht
  have hLHS : (∫ x : Space, ∑ i : Fin 3, timeDerivative u t x i * u t x i) = 0 := by
    have hfun : (fun x : Space => ∑ i : Fin 3, timeDerivative u t x i * u t x i) =
        fun _ => 0 :=
      funext fun x => by rw [hrest x]; simp
    rw [hfun]
    simp
  rw [hLHS] at hbal
  have hD : (∫ x : Space, derivativeEnergyDensity (u t) x) = 0 := by
    have h2 : ν * (∫ x : Space, derivativeEnergyDensity (u t) x) = 0 := by
      linarith [hbal]
    exact (mul_eq_zero.mp h2).resolve_left (ne_of_gt hν)
  exact eq_zero_of_densityIntegral_eq_zero hsol ht
    (integrable_derivativeEnergyDensity_slice hsol ht) hD

/-- A nonzero slice has strictly positive dissipation integral: vanishing
dissipation would make the slice zero. -/
theorem integral_density_pos_of_ne_zero
    {ν : ℝ} {u₀ : SchwartzVelocity} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p)
    {t : ℝ} (ht : 0 ≤ t)
    (hρ : ∃ x, u t x ≠ 0) :
    0 < ∫ x : Space, derivativeEnergyDensity (u t) x := by
  have hint := integrable_derivativeEnergyDensity_slice hsol ht
  have hnn : 0 ≤ ∫ x : Space, derivativeEnergyDensity (u t) x :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun x =>
      derivativeEnergyDensity_nonneg (u t) x)
  have hne : (∫ x : Space, derivativeEnergyDensity (u t) x) ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := hρ
    exact hx (eq_zero_of_densityIntegral_eq_zero hsol ht hint h x)
  exact lt_of_le_of_ne hnn hne.symm

/-- **Strict energy decrease at nonzero instants.**  For `ν > 0`, any
instant at which a compact-support classical solution is nonzero has
strictly negative integrated energy rate.  This is the sharpest statement
the energy identity alone supports: it is consistent with a decaying
nonzero witness and does not falsify one. -/
theorem timeDerivative_work_neg_of_ne_zero
    {ν : ℝ} (hν : 0 < ν) {u₀ : SchwartzVelocity} {u : VelocityEvolution}
    {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p)
    {t : ℝ} (ht : 0 ≤ t)
    (hρ : ∃ x, u t x ≠ 0) :
    (∫ x : Space, ∑ i : Fin 3, timeDerivative u t x i * u t x i) < 0 := by
  rw [timeDependent_energy_balance hsol ht]
  have hpos := integral_density_pos_of_ne_zero hsol ht hρ
  have hprod : 0 < ν * ∫ x : Space, derivativeEnergyDensity (u t) x :=
    mul_pos hν hpos
  linarith

/-- A nonzero witness must be genuinely time-dependent at that instant:
`∂ₜu(t)` is nonzero somewhere whenever `u(t)` is nonzero somewhere.
Equivalently, the steady route is the only route the energy identity
falsifies, and any further falsification must come from unique
continuation, which is not in this repository. -/
theorem timeDerivative_ne_zero_of_ne_zero
    {ν : ℝ} (hν : 0 < ν) {u₀ : SchwartzVelocity} {u : VelocityEvolution}
    {p : PressureEvolution}
    (hsol : CompactSupportClassicalSolution ν u₀ u p)
    {t : ℝ} (ht : 0 ≤ t)
    (hρ : ∃ x, u t x ≠ 0) :
    ∃ x, timeDerivative u t x ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨x, hx⟩ := hρ
  exact hx (instantaneous_rest_eq_zero hν hsol ht h x)

end Navier.Analysis.CompactSupportTimeDependentObstruction

#print axioms Navier.Analysis.CompactSupportTimeDependentObstruction.timeDependent_energy_balance
#print axioms Navier.Analysis.CompactSupportTimeDependentObstruction.instantaneous_rest_eq_zero
#print axioms Navier.Analysis.CompactSupportTimeDependentObstruction.timeDerivative_work_neg_of_ne_zero
#print axioms Navier.Analysis.CompactSupportTimeDependentObstruction.timeDerivative_ne_zero_of_ne_zero
