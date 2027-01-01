import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Topology.UniformSpace.Dini
import Navier.Analysis.PeriodicNativeEnergyBalance
import Navier.Analysis.VorticityStretchingDeWitt
import Navier.Analysis.Enstrophy
import Navier.Analysis.EuclideanPDETransport
import Navier.Analysis.HalfSpaceConsumerBridge
import Navier.Construction.PeriodicUniqueness

/-!
# Periodic enstrophy evolution on the native solution carrier

For an actual smooth unforced periodic solution, this file derives on the
physical Euclidean unit cell

`Z'(t) = S(t) - ν Dω(t)`,

where `Z = 1/2 ∫|ω|²`, `S = ∫⟨ω,(ω·∇)u⟩`, and
`Dω = ∫∑ᵢ|∂ᵢω|²`.  The vortex-stretching term is retained with its exact
sign.  A trajectory-dependent gradient bound gives
`Z' + ν Dω ≤ 2 G Z`.

This estimate is scale-consistent but supercritical: under the integer
periodic rescaling `u(t,x) ↦ λ u(λ²t,λx)`, `Z` scales like `λ⁴` on the fixed
unit cell while `Z'`, `S`, and `Dω` scale like `λ⁶`, and `G` like `λ²`.
Consequently this identity does not turn the kinetic-energy budget alone into
a horizon-uniform critical estimate; control of the stretching trajectory is
still required.

The periodic helicity and projected balances below use the native PDE.
The Fourier transfer uses the angular frequency 2πk and the transverse
projection of u × ω. Finite spectral tests converge on compact slabs.
The partition estimate charges transverse speed against energy loss.
The all-mode estimate instead subtracts the full heat remainder from
projected forcing before taking the positive part. Uniform control near
a potential singular time remains a separate question.

Reference: Majda--Bertozzi, *Vorticity and Incompressible Flow*, §3.3.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff Topology InnerProductSpace Matrix

namespace Navier.Analysis.PeriodicEnstrophyControl

open Navier
open Navier.Analysis.Vorticity

open Navier.Analysis.PeriodicNativeEnergyBalance

private theorem staticCurl_add_field (a b : VelocityField) (x : Space)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    staticCurl (fun y => a y + b y) x = staticCurl a x + staticCurl b x := by
  unfold staticCurl
  rw [show (fun y => a y + b y) = (a + b) from rfl, fderiv_add ha hb]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [add_apply, map_add]

private theorem staticCurl_sub_field (a b : VelocityField) (x : Space)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    staticCurl (fun y => a y - b y) x = staticCurl a x - staticCurl b x := by
  unfold staticCurl
  rw [show (fun y => a y - b y) = (a - b) from rfl, fderiv_sub ha hb]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [sub_apply, map_sub]

private theorem staticCurl_smul_field (c : ℝ) (a : VelocityField) (x : Space)
    (ha : DifferentiableAt ℝ a x) :
    staticCurl (fun y => c • a y) x = c • staticCurl a x := by
  unfold staticCurl
  rw [show (fun y => c • a y) = (c • a) from rfl, fderiv_const_smul ha]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (crossProduct (basisVector i))
      (c • fderiv ℝ a x (basisVector i)) =
    c • (crossProduct (basisVector i)) (fderiv ℝ a x (basisVector i))
  exact (crossProduct (basisVector i)).map_smul c _

/-- Curling the native periodic momentum equation gives the partial
vorticity equation.  This is the periodic analogue of the whole-space lemma;
it consumes only the smoothness and PDE fields present in
`IsPeriodicClassicalSolution`. -/
theorem periodic_curl_momentum
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    timeDerivative (fun s => vorticity u s) t x +
      staticCurl (fun y => convection u t y) x =
      ν • laplacian (fun s => vorticity u s) t x := by
  have huA : ContDiffAt ℝ ∞ (u t) x :=
    VorticityTransport.contDiffAt_spatial_slice hsol.velocity_smooth ht x
  have hpA : ContDiffAt ℝ ∞ (p t) x :=
    VorticityTransport.contDiffAt_spatial_slice hsol.pressure_smooth ht x
  have huAfd : ContDiffAt ℝ ∞ (fderiv ℝ (u t)) x := huA.fderiv_right (by simp)
  have hD_conv : DifferentiableAt ℝ (fun y => convection u t y) x :=
    (huAfd.clm_apply huA).differentiableAt (by decide)
  have hD_pg : DifferentiableAt ℝ (fun y => pressureGradient p t y) x := by
    have hpfd : ContDiffAt ℝ ∞ (fderiv ℝ (p t)) x := hpA.fderiv_right (by simp)
    rw [show (fun y => pressureGradient p t y) =
        (fun y i => fderiv ℝ (p t) y (basisVector i)) from rfl]
    apply differentiableAt_pi.mpr
    intro i
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVector i)).contDiff.contDiffAt).comp
      x hpfd |>.differentiableAt (by decide)
  have hD_lap : DifferentiableAt ℝ (laplacian u t) x := by
    rw [show (laplacian u t : VelocityField) =
        (∑ i : Fin 3, fun y =>
          fderiv ℝ (fun z => fderiv ℝ (u t) z (basisVector i)) y (basisVector i))
      from by ext y; simp only [laplacian, Finset.sum_apply]]
    apply DifferentiableAt.sum
    intro i hi
    have hg : ContDiffAt ℝ ∞
        (fun z => fderiv ℝ (u t) z (basisVector i)) x :=
      ((ContinuousLinearMap.apply ℝ Space (basisVector i)).contDiff.contDiffAt).comp
        x huAfd
    have hg' : ContDiffAt ℝ ∞
        (fderiv ℝ (fun z => fderiv ℝ (u t) z (basisVector i))) x :=
      hg.fderiv_right (by simp)
    exact (((ContinuousLinearMap.apply ℝ Space
      (basisVector i)).contDiff.contDiffAt).comp x hg').differentiableAt (by decide)
  have hMom : ∀ y : Space,
      timeDerivative u t y + convection u t y =
        ν • laplacian u t y - pressureGradient p t y := by
    intro y
    simpa [zeroForce] using hsol.equation t ht y
  have hD_smul_lap : DifferentiableAt ℝ (fun y => ν • laplacian u t y) x := by
    rw [show (fun y => ν • laplacian u t y) = (ν • laplacian u t) from rfl]
    exact hD_lap.const_smul ν
  have hD_time : DifferentiableAt ℝ (fun y => timeDerivative u t y) x := by
    have heq : (fun y => timeDerivative u t y) =
        (fun y => ν • laplacian u t y - pressureGradient p t y - convection u t y) := by
      funext y
      have hm := hMom y
      rw [← hm]
      abel
    rw [heq]
    exact (hD_smul_lap.sub hD_pg).sub hD_conv
  have hCurl : staticCurl (fun y => timeDerivative u t y + convection u t y) x =
      staticCurl (fun y => ν • laplacian u t y - pressureGradient p t y) x := by
    congr 1
    funext y
    exact hMom y
  rw [staticCurl_add_field _ _ _ hD_time hD_conv] at hCurl
  rw [VorticityTransport.staticCurl_timeDerivative_comm
    u hsol.velocity_smooth ht x] at hCurl
  rw [staticCurl_sub_field (fun y => ν • laplacian u t y)
      (fun y => pressureGradient p t y) x hD_smul_lap hD_pg] at hCurl
  rw [staticCurl_smul_field ν (laplacian u t) x hD_lap] at hCurl
  rw [VorticityTransport.staticCurl_laplacian_evolution_comm
    u hsol.velocity_smooth ht x] at hCurl
  rw [VorticityTransport.staticCurl_pressureGradient_eq_zero
    p hsol.pressure_smooth ht x, sub_zero] at hCurl
  exact hCurl

/-- The exact native vorticity transport equation for periodic solutions. -/
theorem periodic_vorticityTransportEquation
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    timeDerivative (fun s => vorticity u s) t x +
        spatialDerivative (fun s => vorticity u s) t x (u t x) =
      spatialDerivative u t x (vorticity u t x) +
        ν • laplacian (fun s => vorticity u s) t x := by
  have hpart := periodic_curl_momentum hsol ht x
  have hcurl := ConvectionCurl.staticCurl_convection_eq (u t) x
    (VorticityTransport.contDiffAt_spatial_slice hsol.velocity_smooth ht x)
    (hsol.incompressible t ht x)
  simp only [convection, spatialDerivative] at hpart
  rw [hcurl] at hpart
  simp only [spatialDerivative, vorticity]
  rw [← hpart]
  abel

/-- Vorticity inherits smoothness on the entire closed nonnegative-time
half-space.  The boundary regularity is obtained from the proved Seeley
extension and an actual differentiated extension, rather than assumed. -/
theorem vorticity_smoothOnNonnegativeTime
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p) :
    SmoothVelocityOnNonnegativeTime (fun t => vorticity u t) := by
  obtain ⟨w⟩ :=
    (HalfSpaceConsumerBridge.smoothVelocity_iff_globalExtension u).mp
      hsol.velocity_smooth
  let U : ℝ × Space → Space := w.extension
  let Ω : ℝ × Space → Space := fun z =>
    ∑ i : Fin 3, basisVector i ⨯₃
      (fderiv ℝ (fun y => U (z.1, y)) z.2 (basisVector i))
  have huncurry : ContDiff ℝ ∞
      (Function.uncurry (fun z : ℝ × Space => fun y : Space => U (z.1, y))) := by
    exact w.smooth.comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hD : ContDiff ℝ ∞ (fun z : ℝ × Space =>
      fderiv ℝ (fun y => U (z.1, y)) z.2) :=
    ContDiff.fderiv huncurry contDiff_snd (by simp)
  have hΩ : ContDiff ℝ ∞ Ω := by
    apply ContDiff.sum
    intro i hi
    exact (crossProduct (basisVector i)).toContinuousLinearMap.contDiff.comp
      (hD.clm_apply contDiff_const)
  refine hΩ.contDiffOn.congr ?_
  intro z hz
  have hslices : (fun y => U (z.1, y)) = u z.1 := by
    funext y
    exact w.agrees z.1 hz.1 y
  simp only [Ω, vorticity, staticCurl]
  rw [hslices]

/-- Native vorticity inherits every spatial unit period. -/
theorem vorticity_periodic
    {u : VelocityEvolution} (hu : SpatiallyPeriodicVelocity u) :
    SpatiallyPeriodicVelocity (fun t => vorticity u t) := by
  intro t ht x i
  have hfun : (fun y => u t (y + basisVector i)) = u t := by
    funext y
    exact hu t ht y i
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := u t)
    (x := x) (basisVector i)
  rw [hfun] at hd
  unfold vorticity staticCurl
  simp only
  apply Finset.sum_congr rfl
  intro j hj
  rw [← hd]

def euclideanVorticity (u : VelocityEvolution) :
    Navier.Analysis.EuclideanPDETransport.EVelocityField :=
  Navier.Analysis.EuclideanPDETransport.euclideanVelocity
    (fun t => vorticity u t)

/-- Physical enstrophy `1/2 ∫_[0,1]^3 |ω|²`. -/
def unitCellEnstrophy (u : VelocityEvolution) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Navier.Construction.PeriodicUniqueness.energy
    (euclideanVorticity u) 0 t

/-- Vorticity-gradient dissipation `∫_[0,1]^3 ∑ᵢ|∂ᵢω|²`. -/
def unitCellVorticityDissipation (u : VelocityEvolution) (t : ℝ) : ℝ :=
  Navier.Construction.PeriodicUniqueness.dissipation (euclideanVorticity u) t

/-- Exact vortex-stretching production in the unit cell. -/
def unitCellVortexStretching (u : VelocityEvolution) (t : ℝ) : ℝ :=
  Navier.Construction.PeriodicIntegration.cubeIntegral (fun x =>
    ⟪euclideanVorticity u (t, x),
      Navier.Construction.ProblemStatement.spatialDerivative
        (Navier.Analysis.EuclideanPDETransport.euclideanVelocity u) t x
        (euclideanVorticity u (t, x))⟫_ℝ)

theorem unitCellEnstrophy_nonneg (u : VelocityEvolution) (t : ℝ) :
    0 ≤ unitCellEnstrophy u t := by
  unfold unitCellEnstrophy
  exact mul_nonneg (by norm_num)
    (Navier.Construction.PeriodicUniqueness.energy_nonneg
      (euclideanVorticity u) 0 t)

theorem unitCellVorticityDissipation_nonneg (u : VelocityEvolution) (t : ℝ) :
    0 ≤ unitCellVorticityDissipation u t :=
  Navier.Construction.PeriodicUniqueness.dissipation_nonneg
    (euclideanVorticity u) t

private theorem directionalDerivative_nativeVelocity
    (a b : Navier.Analysis.EuclideanPDETransport.EVelocityField)
    {t : ℝ} {x : Navier.Analysis.EuclideanPDETransport.ESpace}
    (ha : DifferentiableAt ℝ (fun y => a (t, y)) x) :
    spatialDerivative
        (Navier.Analysis.EuclideanPDETransport.nativeVelocity a) t
        (Navier.Analysis.EuclideanPDETransport.toNative x)
        (Navier.Analysis.EuclideanPDETransport.nativeVelocity b t
          (Navier.Analysis.EuclideanPDETransport.toNative x)) =
      Navier.Analysis.EuclideanPDETransport.toNative
        (Navier.Analysis.EuclideanPDETransport.eSpatialDerivative a t x (b (t, x))) := by
  rw [Navier.Analysis.EuclideanPDETransport.spatialDerivative_nativeVelocity a ha]
  simp [Navier.Analysis.EuclideanPDETransport.nativeVelocity_value,
    ContinuousLinearMap.comp_apply]

/-- Euclidean-coordinate vorticity transport used by unit-cell integration. -/
theorem euclidean_vorticity_transport
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {t : ℝ} (ht : 0 < t)
    (x : Navier.Analysis.EuclideanPDETransport.ESpace) :
    Navier.Construction.ProblemStatement.temporalDerivative
        (euclideanVorticity u) t x +
      Navier.Construction.ProblemStatement.spatialDerivative
        (euclideanVorticity u) t x
        (Navier.Analysis.EuclideanPDETransport.euclideanVelocity u (t, x)) =
      Navier.Construction.ProblemStatement.spatialDerivative
          (Navier.Analysis.EuclideanPDETransport.euclideanVelocity u) t x
          (euclideanVorticity u (t, x)) +
        ν • Navier.Construction.ProblemStatement.spatialLaplacian
          (euclideanVorticity u) t x := by
  let ew := euclideanVorticity u
  let eu := Navier.Analysis.EuclideanPDETransport.euclideanVelocity u
  have hewSmooth := Navier.Analysis.EuclideanPDETransport.euclideanVelocity_smoothOnNonnegativeTime
    (vorticity_smoothOnNonnegativeTime hsol)
  have heuSmooth := Navier.Analysis.EuclideanPDETransport.euclideanVelocity_smoothOnNonnegativeTime
    hsol.velocity_smooth
  have hsw := Navier.Analysis.EuclideanPDETransport.eFutureSpatialSlice_contDiff
    hewSmooth ht.le
  have hsu := Navier.Analysis.EuclideanPDETransport.eFutureSpatialSlice_contDiff
    heuSmooth ht.le
  have htw := Navier.Analysis.EuclideanPDETransport.eFutureTimeSlice_differentiableAt
    hewSmooth ht x
  have hdt := Navier.Analysis.EuclideanPDETransport.timeDerivative_nativeVelocity_of_pos
    ew ht x htw
  have htrans := directionalDerivative_nativeVelocity ew eu
    (hsw.differentiable (by simp) x)
  have hstretch := directionalDerivative_nativeVelocity eu ew
    (hsu.differentiable (by simp) x)
  have hlap := Navier.Analysis.EuclideanPDETransport.laplacian_nativeVelocity
    ew (x := x) hsw
  have hpde := periodic_vorticityTransportEquation hsol ht.le
    (Navier.Analysis.EuclideanPDETransport.toNative x)
  change Navier.Analysis.EuclideanPDETransport.eTimeDerivative ew t x +
      Navier.Analysis.EuclideanPDETransport.eSpatialDerivative ew t x (eu (t, x)) =
    Navier.Analysis.EuclideanPDETransport.eSpatialDerivative eu t x (ew (t, x)) +
      ν • Navier.Analysis.EuclideanPDETransport.eLaplacian ew t x
  apply Navier.Analysis.EuclideanPDETransport.toNative.injective
  simp only [map_add, map_smul]
  rw [← hdt, ← htrans, ← hstretch, ← hlap]
  simpa [ew, eu, euclideanVorticity] using hpde

/-- Exact squared-enstrophy rate before the physical factor `1/2`. -/
theorem euclidean_vorticity_energyRate
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {t : ℝ} (ht : 0 < t) :
    Navier.Construction.PeriodicUniqueness.energyRate
        (euclideanVorticity u) 0 t =
      2 * unitCellVortexStretching u t -
        2 * ν * unitCellVorticityDissipation u t := by
  let ew : Navier.Construction.ProblemStatement.VelocityField := euclideanVorticity u
  let eu : Navier.Construction.ProblemStatement.VelocityField :=
    Navier.Analysis.EuclideanPDETransport.euclideanVelocity u
  have hewSmooth := Navier.Analysis.EuclideanPDETransport.euclideanVelocity_smoothOnNonnegativeTime
    (vorticity_smoothOnNonnegativeTime hsol)
  have heuSmooth := Navier.Analysis.EuclideanPDETransport.euclideanVelocity_smoothOnNonnegativeTime
    hsol.velocity_smooth
  have hsw := Navier.Analysis.EuclideanPDETransport.eFutureSpatialSlice_contDiff
    hewSmooth ht.le
  have hsu := Navier.Analysis.EuclideanPDETransport.eFutureSpatialSlice_contDiff
    heuSmooth ht.le
  have hpw := euclideanVelocity_unitPeriods
    (vorticity_periodic hsol.velocity_periodic) ht.le
  have hpu := euclideanVelocity_unitPeriods
    hsol.velocity_periodic ht.le
  have hdiv := fun x =>
    euclidean_spatialDivergence_zero hsol ht.le x
  have hL := (hsw.inner ℝ
    (Navier.Construction.PeriodicUniqueness.spatialLaplacian_contDiff hsw)).continuous
  have hT := (hsw.inner ℝ ((hsw.fderiv_right (by simp)).clm_apply hsu)).continuous
  have hS := (hsw.inner ℝ ((hsu.fderiv_right (by simp)).clm_apply hsw)).continuous
  have heq : (fun x => ⟪ew (t, x),
      Navier.Construction.ProblemStatement.temporalDerivative ew t x⟫_ℝ) =
    (fun x => ⟪ew (t, x),
        Navier.Construction.ProblemStatement.spatialDerivative eu t x (ew (t, x))⟫_ℝ +
      ν * ⟪ew (t, x),
        Navier.Construction.ProblemStatement.spatialLaplacian ew t x⟫_ℝ -
      ⟪ew (t, x),
        Navier.Construction.ProblemStatement.spatialDerivative ew t x (eu (t, x))⟫_ℝ) := by
    funext x
    have hpde := euclidean_vorticity_transport hsol ht x
    change Navier.Construction.ProblemStatement.temporalDerivative ew t x +
        Navier.Construction.ProblemStatement.spatialDerivative ew t x (eu (t, x)) =
      Navier.Construction.ProblemStatement.spatialDerivative eu t x (ew (t, x)) +
        ν • Navier.Construction.ProblemStatement.spatialLaplacian ew t x at hpde
    have hpde' := congrArg (fun z => z -
      Navier.Construction.ProblemStatement.spatialDerivative ew t x (eu (t, x))) hpde
    simp only [add_sub_cancel_right] at hpde'
    rw [hpde']
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
  have hrate : Navier.Construction.PeriodicUniqueness.energyRate ew 0 t =
      2 * Navier.Construction.PeriodicIntegration.cubeIntegral (fun x =>
        ⟪ew (t, x), Navier.Construction.ProblemStatement.temporalDerivative ew t x⟫_ℝ) := by
    simp [Navier.Construction.PeriodicUniqueness.energyRate,
      Navier.Construction.ProblemStatement.temporalDerivative,
      Navier.Construction.PeriodicIntegration.cubeIntegral_const_mul]
  change Navier.Construction.PeriodicUniqueness.energyRate ew 0 t =
    2 * Navier.Construction.PeriodicIntegration.cubeIntegral (fun x =>
      ⟪ew (t, x), Navier.Construction.ProblemStatement.spatialDerivative eu t x (ew (t, x))⟫_ℝ) -
      2 * ν * Navier.Construction.PeriodicUniqueness.dissipation ew t
  rw [hrate, heq]
  rw [Navier.Construction.PeriodicIntegration.cubeIntegral_sub
      (f := fun x =>
        ⟪ew (t, x), Navier.Construction.ProblemStatement.spatialDerivative eu t x
          (ew (t, x))⟫_ℝ +
        ν * ⟪ew (t, x), Navier.Construction.ProblemStatement.spatialLaplacian ew t x⟫_ℝ)
      (g := fun x =>
        ⟪ew (t, x), Navier.Construction.ProblemStatement.spatialDerivative ew t x
          (eu (t, x))⟫_ℝ)
      (hS.add (continuous_const.mul hL)) hT]
  simp only [Navier.Construction.ProblemStatement.spatialDerivative]
  rw [Navier.Construction.PeriodicIntegration.cubeIntegral_add
      (f := fun x => ⟪ew (t, x),
        (fderiv ℝ (fun y => eu (t, y)) x) (ew (t, x))⟫_ℝ)
      (g := fun x => ν * ⟪ew (t, x),
        Navier.Construction.ProblemStatement.spatialLaplacian ew t x⟫_ℝ)
      hS (continuous_const.mul hL),
    Navier.Construction.PeriodicIntegration.cubeIntegral_const_mul ν,
    Navier.Construction.PeriodicUniqueness.cubeIntegral_laplacian_energy
      (w := ew) (t := t) hsw hpw,
    Navier.Construction.PeriodicUniqueness.cubeIntegral_transport_energy_zero
      (w := fun x => ew (t, x)) (v := fun x => eu (t, x))
      hsw hsu hpw hpu hdiv]
  unfold Navier.Construction.PeriodicUniqueness.dissipation
  simp only [ew, eu, sub_zero]
  ring

/-- Exact physical enstrophy evolution with the signed stretching term. -/
theorem unitCellEnstrophy_hasDerivAt
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (unitCellEnstrophy u)
      (unitCellVortexStretching u t - ν * unitCellVorticityDissipation u t) t := by
  have hew := Navier.Analysis.EuclideanPDETransport.euclideanVelocity_smoothOnNonnegativeTime
    (vorticity_smoothOnNonnegativeTime hsol)
  have hewSlab : ContDiffOn ℝ ∞ (euclideanVorticity u)
      (Navier.Construction.PeriodicUniqueness.slab 0 (t + 1)) :=
    hew.mono (by intro z hz; exact ⟨hz.1.1, Set.mem_univ _⟩)
  have hz : ContDiffOn ℝ ∞ (0 : Navier.Construction.ProblemStatement.VelocityField)
      (Navier.Construction.PeriodicUniqueness.slab 0 (t + 1)) := contDiffOn_const
  have hd := Navier.Construction.PeriodicUniqueness.energy_hasDerivAt hewSlab hz
    (show t ∈ Ioo (0 : ℝ) (t + 1) by constructor <;> linarith)
  rw [euclidean_vorticity_energyRate hsol ht] at hd
  have hh := hd.const_mul (1 / 2 : ℝ)
  change HasDerivAt (fun s => (1 / 2 : ℝ) *
      Navier.Construction.PeriodicUniqueness.energy (euclideanVorticity u) 0 s)
    (unitCellVortexStretching u t - ν * unitCellVorticityDissipation u t) t
  have halg : (1 / 2 : ℝ) *
      (2 * unitCellVortexStretching u t -
        2 * ν * unitCellVorticityDissipation u t) =
      unitCellVortexStretching u t - ν * unitCellVorticityDissipation u t := by ring
  rw [← halg]
  exact hh

/-- A trajectory-wise gradient bound controls the exact stretching
production. -/
theorem unitCellVortexStretching_le
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {t G : ℝ} (ht : 0 ≤ t)
    (hgrad : ∀ y ∈ Navier.Construction.PeriodicIntegration.cube,
      ‖Navier.Construction.ProblemStatement.spatialDerivative
        (Navier.Analysis.EuclideanPDETransport.euclideanVelocity u) t
        (Navier.Construction.PeriodicIntegration.toSpace y)‖ ≤ G) :
    unitCellVortexStretching u t ≤ 2 * G * unitCellEnstrophy u t := by
  let ew : Navier.Construction.ProblemStatement.VelocityField := euclideanVorticity u
  let eu : Navier.Construction.ProblemStatement.VelocityField :=
    Navier.Analysis.EuclideanPDETransport.euclideanVelocity u
  have hewSmooth := Navier.Analysis.EuclideanPDETransport.euclideanVelocity_smoothOnNonnegativeTime
    (vorticity_smoothOnNonnegativeTime hsol)
  have heuSmooth := Navier.Analysis.EuclideanPDETransport.euclideanVelocity_smoothOnNonnegativeTime
    hsol.velocity_smooth
  have hsw := Navier.Analysis.EuclideanPDETransport.eFutureSpatialSlice_contDiff
    hewSmooth ht
  have hsu := Navier.Analysis.EuclideanPDETransport.eFutureSpatialSlice_contDiff
    heuSmooth ht
  have hleft := (hsw.inner ℝ ((hsu.fderiv_right (by simp)).clm_apply hsw)).continuous
  have hright : Continuous (fun x => G * ‖ew (t, x)‖ ^ 2) :=
    continuous_const.mul (hsw.norm_sq ℝ).continuous
  have hint : Navier.Construction.PeriodicIntegration.cubeIntegral (fun x =>
      ⟪ew (t, x), Navier.Construction.ProblemStatement.spatialDerivative eu t x
        (ew (t, x))⟫_ℝ) ≤
      Navier.Construction.PeriodicIntegration.cubeIntegral (fun x =>
        G * ‖ew (t, x)‖ ^ 2) := by
    apply Navier.Construction.PeriodicIntegration.cubeIntegral_mono_on_cube
      hleft hright
    intro y hy
    calc
      ⟪ew (t, Navier.Construction.PeriodicIntegration.toSpace y),
          Navier.Construction.ProblemStatement.spatialDerivative eu t
            (Navier.Construction.PeriodicIntegration.toSpace y)
            (ew (t, Navier.Construction.PeriodicIntegration.toSpace y))⟫_ℝ
          ≤ |⟪ew (t, Navier.Construction.PeriodicIntegration.toSpace y),
            Navier.Construction.ProblemStatement.spatialDerivative eu t
              (Navier.Construction.PeriodicIntegration.toSpace y)
              (ew (t, Navier.Construction.PeriodicIntegration.toSpace y))⟫_ℝ| :=
            le_abs_self _
      _ ≤ ‖ew (t, Navier.Construction.PeriodicIntegration.toSpace y)‖ *
          ‖Navier.Construction.ProblemStatement.spatialDerivative eu t
            (Navier.Construction.PeriodicIntegration.toSpace y)
            (ew (t, Navier.Construction.PeriodicIntegration.toSpace y))‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖ew (t, Navier.Construction.PeriodicIntegration.toSpace y)‖ *
          (G * ‖ew (t, Navier.Construction.PeriodicIntegration.toSpace y)‖) := by
          exact mul_le_mul_of_nonneg_left
            ((Navier.Construction.ProblemStatement.spatialDerivative eu t
              (Navier.Construction.PeriodicIntegration.toSpace y)).le_opNorm _ |>.trans
              (mul_le_mul_of_nonneg_right (hgrad y hy)
                (norm_nonneg _))) (norm_nonneg _)
      _ = G * ‖ew (t, Navier.Construction.PeriodicIntegration.toSpace y)‖ ^ 2 := by ring
  rw [Navier.Construction.PeriodicIntegration.cubeIntegral_const_mul] at hint
  change unitCellVortexStretching u t ≤ 2 * G * unitCellEnstrophy u t
  unfold unitCellVortexStretching unitCellEnstrophy
  change Navier.Construction.PeriodicIntegration.cubeIntegral (fun x =>
      ⟪ew (t, x), Navier.Construction.ProblemStatement.spatialDerivative eu t x
        (ew (t, x))⟫_ℝ) ≤
    2 * G * ((1 / 2 : ℝ) *
      Navier.Construction.PeriodicUniqueness.energy ew 0 t)
  have henergy : Navier.Construction.PeriodicUniqueness.energy ew 0 t =
      Navier.Construction.PeriodicIntegration.cubeIntegral (fun x => ‖ew (t, x)‖ ^ 2) := by
    simp [Navier.Construction.PeriodicUniqueness.energy]
  rw [henergy]
  nlinarith

/-- Scale-consistent differential inequality along the actual trajectory. -/
theorem unitCellEnstrophy_deriv_add_dissipation_le
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {t G : ℝ} (ht : 0 < t)
    (hgrad : ∀ y ∈ Navier.Construction.PeriodicIntegration.cube,
      ‖Navier.Construction.ProblemStatement.spatialDerivative
        (Navier.Analysis.EuclideanPDETransport.euclideanVelocity u) t
        (Navier.Construction.PeriodicIntegration.toSpace y)‖ ≤ G) :
    deriv (unitCellEnstrophy u) t + ν * unitCellVorticityDissipation u t ≤
      2 * G * unitCellEnstrophy u t := by
  rw [(unitCellEnstrophy_hasDerivAt hsol ht).deriv]
  have hs := unitCellVortexStretching_le hsol ht.le hgrad
  linarith

/-- Every witness supplied by periodic global regularity carries the exact
unit-cell enstrophy evolution.  This is a conditional enrichment of the
official B witness and does not establish periodic global regularity. -/
theorem ProblemStatements.PeriodicGlobalRegularity.with_unitCellEnstrophyEvolution
    (hreg : ProblemStatements.PeriodicGlobalRegularity)
    (ν : ℝ) (hν : 0 < ν) (u₀ : VelocityField) (hu₀ : PeriodicInitialDatum u₀) :
    ∃ (u : VelocityEvolution) (p : PressureEvolution),
      IsPeriodicClassicalSolution ν zeroForce u₀ u p ∧
      ∀ t : ℝ, 0 < t →
        HasDerivAt (unitCellEnstrophy u)
          (unitCellVortexStretching u t -
            ν * unitCellVorticityDissipation u t) t := by
  obtain ⟨u, p, hsol⟩ := hreg ν hν u₀ hu₀
  exact ⟨u, p, hsol, fun t ht => unitCellEnstrophy_hasDerivAt hsol ht⟩

section Betchov
open Navier.Construction.PeriodicIntegration Navier.Construction.PeriodicUniqueness
open Navier.Analysis.VorticityStretchingDeWitt
open Navier.Analysis.EuclideanPDETransport

/-- A skew gradient adds precisely a vorticity quadratic form to the determinant. -/
theorem det_gradient_split (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (vorticityVec A) ⬝ᵥ (A.mulVec (vorticityVec A)) =
      4 * (A.det - (strain A).det) := by
  simp [vorticityVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.det_fin_three, strain]
  ring

private theorem partial_swap {f : ESpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 3) (x : ESpace) :
    spatialPartial i (spatialPartial j f) x = spatialPartial j (spatialPartial i f) x := by
  have h2 : ContDiffAt ℝ 2 f x := (hf.of_le (by simp)).contDiffAt
  have hs := h2.isSymmSndFDerivAt (by simp)
  have hd := (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold spatialPartial
  rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hs (Navier.Construction.ProblemStatement.coordinateVector i)
    (Navier.Construction.ProblemStatement.coordinateVector j)

private def flux (f g h : ESpace → ℝ) (j k : Fin 3) (x : ESpace) : ℝ :=
  f x * (spatialPartial j g x * spatialPartial k h x)

private theorem partial_flux {f g h : ESpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (i j k : Fin 3) (x : ESpace) :
    spatialPartial i (flux f g h j k) x =
      spatialPartial i f x * (spatialPartial j g x * spatialPartial k h x) +
      f x * (spatialPartial i (spatialPartial j g) x * spatialPartial k h x +
        spatialPartial j g x * spatialPartial i (spatialPartial k h) x) := by
  have cg : ContDiff ℝ ∞ (spatialPartial j g) := spatial_partial_contDiff hg j
  have ch : ContDiff ℝ ∞ (spatialPartial k h) := spatial_partial_contDiff hh k
  unfold flux
  rw [partial_mul (hf.of_le (by simp)) ((cg.mul ch).of_le (by simp)),
    partial_mul (cg.of_le (by simp)) (ch.of_le (by simp))]
  ring

/-- The signed Jacobian of any smooth periodic map integrates to zero.
Expand the determinant as six derivatives. All mixed second derivatives cancel. -/
theorem periodic_det_zero (v : ESpace → ESpace) (hv : ContDiff ℝ ∞ v) (hp : UnitPeriods v) :
    cubeIntegral (fun x => (Matrix.of (fun i j : Fin 3 =>
      spatialPartial j (fun y => v y i) x)).det) = 0 := by
  let a := fun i : Fin 3 => fun y => v y i
  have ha (i) : ContDiff ℝ ∞ (a i) := component_contDiff hv i
  have pa (i) : UnitPeriods (a i) := component_periodic hp i
  let F := flux (a 0) (a 1) (a 2)
  have hF (j k) : ContDiff ℝ 1 (F j k) :=
    ((ha 0).mul ((spatial_partial_contDiff (ha 1) j).mul
      (spatial_partial_contDiff (ha 2) k))).of_le (by simp)
  have pF (j k) : UnitPeriods (F j k) := by
    intro x i
    unfold F flux
    rw [pa 0 x i, spatial_partial_periodic (pa 1) j x i, spatial_partial_periodic (pa 2) k x i]
  let G := fun i j k => spatialPartial i (F j k)
  have cg (i j k) : Continuous (G i j k) := continuous_partial (hF j k) i
  have ig (i j k) : cubeIntegral (G i j k) = 0 :=
    cubeIntegral_partial_eq_zero (hF j k) (pF j k) i
  have H : (fun x => (Matrix.of (fun i j : Fin 3 => spatialPartial j (a i) x)).det) =
      (fun x => (G 0 1 2 x - G 0 2 1 x) + (G 1 2 0 x - G 1 0 2 x) +
        (G 2 0 1 x - G 2 1 0 x)) := by
    funext x
    simp only [G, F, partial_flux (ha 0) (ha 1) (ha 2), Matrix.det_fin_three, Matrix.of_apply]
    rw [partial_swap (ha 1) 1 0, partial_swap (ha 1) 2 0, partial_swap (ha 1) 2 1,
        partial_swap (ha 2) 1 0, partial_swap (ha 2) 2 0, partial_swap (ha 2) 2 1]
    ring
  have subc (i j k) : Continuous (fun x => G i j k x - G i k j x) :=
    (cg i j k).sub (cg i k j)
  have plusc : Continuous (fun x => (G 0 1 2 x - G 0 2 1 x) + (G 1 2 0 x - G 1 0 2 x)) :=
    (subc 0 1 2).add (subc 1 2 0)
  rw [H, cubeIntegral_add plusc (subc 2 0 1), cubeIntegral_add (subc 0 1 2) (subc 1 2 0)]
  simp only [cubeIntegral_sub (cg ..) (cg ..), ig, sub_zero, add_zero]

private theorem slice_gradient (u : VelocityEvolution) (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x))) :
    Continuous (fun x => velocityGrad (u t) (toNative x)) ∧
    ∀ x i j, velocityGrad (u t) (toNative x) i j =
      spatialPartial j (fun y => euclideanVelocity u (t,y) i) x := by
  let v := fun x => euclideanVelocity u (t,x)
  let A := fun x => velocityGrad (u t) (toNative x)
  have chain (x : ESpace) (w : Space) :
      fderiv ℝ (u t) (toNative x) w =
        toNative (fderiv ℝ v x (toEuclidean w)) := by
    have h := spatialDerivative_nativeVelocity (euclideanVelocity u)
      (t := t) (x := x) (hu.differentiable (by simp) x)
    rw [nativeVelocity_euclideanVelocity] at h
    exact congrArg (fun L : Space →L[ℝ] Space => L w) h
  have e (x : ESpace) (i j : Fin 3) :
      A x i j = spatialPartial j (fun y => v y i) x := by
    change fderiv ℝ (u t) (toNative x) (basisVector j) i = _
    unfold spatialPartial
    rw [chain, toEuclidean_basisVector, fderiv_component hu]
    rfl
  have ca (i j : Fin 3) : Continuous (fun x => A x i j) := by
    simp_rw [e]
    exact (spatial_partial_contDiff (component_contDiff hu i) j).continuous
  exact ⟨continuous_matrix ca, e⟩

private theorem strain_continuous_slice (u : VelocityEvolution) (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x))) :
    Continuous (fun x => strainAt (u t) (toNative x)) := by
  have cA := (slice_gradient u t hu).1
  exact (cA.add cA.matrix_transpose).const_smul (1/2:ℝ)

/-- Rewrite the physical stretching integral on any smooth periodic slice.
This needs no prior global existence or dynamical bound. -/
theorem stretching_eq_strain_det (u : VelocityEvolution) (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hp : UnitPeriods (fun x => euclideanVelocity u (t,x))) :
    unitCellVortexStretching u t =
      -4 * cubeIntegral (fun x => (strainAt (u t) (toNative x)).det) := by
  let v := fun x => euclideanVelocity u (t,x)
  let A := fun x => velocityGrad (u t) (toNative x)
  obtain ⟨cA,e⟩ := slice_gradient u t hu
  have cD := strain_continuous_slice u t hu
  have zero : cubeIntegral (fun x => (A x).det) = 0 := by
    have eq : A = fun x => Matrix.of (fun i j => spatialPartial j (fun y => v y i) x) := by
      funext x
      ext i j
      exact e x i j
    rw [eq]
    exact periodic_det_zero v hu hp
  have point (x : ESpace) :
      ⟪euclideanVorticity u (t,x), Navier.Construction.ProblemStatement.spatialDerivative
          (euclideanVelocity u) t x (euclideanVorticity u (t,x))⟫_ℝ =
        4 * ((A x).det - (strain (A x)).det) := by
    rw [← det_gradient_split]
    unfold A
    rw [vorticityVec_velocityGrad_evolution, velocityGrad_mulVec]
    have chain := spatialDerivative_nativeVelocity (euclideanVelocity u)
      (t := t) (x := x) (hu.differentiable (by simp) x)
    rw [nativeVelocity_euclideanVelocity] at chain
    change _ = _ ⬝ᵥ (spatialDerivative u t (toNative x) _)
    rw [chain]
    change ⟪EuclideanPDETransport.toEuclidean (vorticity u t (toNative x)),
      fderiv ℝ v x (EuclideanPDETransport.toEuclidean (vorticity u t (toNative x)))⟫_ℝ = _
    simp [PiLp.inner_apply, dotProduct, mul_comm, eSpatialDerivative, v]
  unfold unitCellVortexStretching
  simp_rw [point]
  have cd : Continuous (fun x => (strain (A x)).det) := cD.matrix_det
  have ca : Continuous (fun x => (A x).det) := cA.matrix_det
  rw [cubeIntegral_const_mul, cubeIntegral_sub ca cd, zero]
  change 4 * (0 - cubeIntegral (fun x => (strain (A x)).det)) =
    -4 * cubeIntegral (fun x => (strain (A x)).det)
  ring

/-- Signed determinant evolution of physical half-enstrophy. -/
theorem unitCellEnstrophy_strain_hasDerivAt
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (unitCellEnstrophy u)
      (-4 * cubeIntegral (fun x => (strainAt (u t) (toNative x)).det) -
        ν * unitCellVorticityDissipation u t) t := by
  have hu := eFutureSpatialSlice_contDiff
    (euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth) ht.le
  rw [← stretching_eq_strain_det u t hu (euclideanVelocity_unitPeriods hs.velocity_periodic ht.le)]
  exact unitCellEnstrophy_hasDerivAt hs ht

/-- A moment of the strain, with the Frobenius norm taken before integration. -/
def strainCubic (u : VelocityEvolution) (t : ℝ) : ℝ :=
  cubeIntegral fun x => Real.sqrt (frobSq (strainAt (u t) (toNative x))) ^ 3

/-- The determinant comparison uses only the spatial slice and divergence constraint. -/
theorem stretching_le_strainCubic (u : VelocityEvolution) (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hp : UnitPeriods (fun x => euclideanVelocity u (t,x)))
    (hd : ∀ x, staticDivergence (u t) x = 0) :
    unitCellVortexStretching u t ≤ 4 / Real.sqrt 54 * strainCubic u t := by
  let A := fun x => strainAt (u t) (toNative x)
  have ca : Continuous A := strain_continuous_slice u t hu
  have cf : Continuous (fun x => frobSq (A x)) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (ca.matrix_elem i j).pow 2
  rw [stretching_eq_strain_det u t hu hp, strainCubic,
    ← cubeIntegral_const_mul, ← cubeIntegral_const_mul]
  apply cubeIntegral_mono (continuous_const.mul ca.matrix_det)
    (continuous_const.mul (cf.sqrt.pow 3))
  intro x
  have hx : (A x).det ^ 2 ≤ 1/54 * frobSq (A x) ^ 3 :=
    (pointwise_betchov_bounds (u t) (toNative x) (hd _)).2
  have sq : (Real.sqrt (frobSq (A x)) ^ 3)^2 = frobSq (A x)^3 := by
    rw [← pow_mul, mul_comm (3:ℕ), pow_mul, Real.sq_sqrt (frobSq_nonneg _)]
  have hs : (Real.sqrt 54)^2 = (54:ℝ) := Real.sq_sqrt (by norm_num)
  change -4 * (A x).det ≤ 4 / Real.sqrt 54 * Real.sqrt (frobSq (A x)) ^ 3
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, hs, sq]
  linarith only [hx]

/-- The physical enstrophy growth bound uses the cubic strain moment,
without a trajectory gradient supremum. -/
theorem unitCellEnstrophy_rate_le_strainCubic
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 < t) :
    deriv (unitCellEnstrophy u) t + ν * unitCellVorticityDissipation u t ≤
      4 / Real.sqrt 54 * strainCubic u t := by
  have hu := eFutureSpatialSlice_contDiff
    (euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth) ht.le
  have hp := euclideanVelocity_unitPeriods hs.velocity_periodic ht.le
  rw [(unitCellEnstrophy_hasDerivAt hs ht).deriv, sub_add_cancel]
  exact stretching_le_strainCubic u t hu hp (hs.incompressible t ht.le)

/-- On positive compact windows the strain moment is continuous. -/
theorem strainCubic_continuousOn {u : VelocityEvolution}
    (hu : SmoothVelocityOnNonnegativeTime u) {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (strainCubic u) (Icc a b) := by
  obtain ⟨w⟩ := (HalfSpaceConsumerBridge.smoothVelocity_iff_globalExtension u).mp hu
  let U : Navier.Construction.ProblemStatement.VelocityField := fun z =>
    EuclideanPDETransport.toEuclidean (w.extension (z.1, toNative z.2))
  have hU : ContDiff ℝ ∞ U :=
    EuclideanPDETransport.toEuclidean.contDiff.comp
      (w.smooth.comp (contDiff_fst.prodMk (toNative.contDiff.comp contDiff_snd)))
  let DU := fun z : ℝ × ESpace =>
    Navier.Construction.ProblemStatement.spatialDerivative U z.1 z.2
  have hDU : ContDiff ℝ ∞ DU := by
    rw [← contDiffOn_univ]
    exact Navier.Construction.ResidualRegularity.contDiffOn_spatialDerivative isOpen_univ hU.contDiffOn
  let A := fun z => Matrix.of (fun i j : Fin 3 =>
    DU z (Navier.Construction.ProblemStatement.coordinateVector j) i)
  have cA : Continuous A := by
    apply continuous_matrix
    intro i j
    exact (EuclideanSpace.proj i : ESpace →L[ℝ] ℝ).continuous.comp
      (hDU.continuous.clm_apply continuous_const)
  have cS : Continuous (fun z => strain (A z)) :=
    (cA.add cA.matrix_transpose).const_smul (1/2:ℝ)
  have cf : Continuous (fun z => frobSq (strain (A z))) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (cS.matrix_elem i j).pow 2
  have c := cubeIntegral_continuousOn_Icc (a := a) (b := b)
    (cf.sqrt.pow 3).continuousOn
  refine c.congr ?_
  intro t ht
  have hsu := eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime hu)
    (ha.trans ht.1)
  have eq : (fun y => U (t,y)) = fun y => euclideanVelocity u (t,y) := by
    funext y
    simp only [U, euclideanVelocity, w.agrees t (ha.trans ht.1)]
  have hA (x : ESpace) : A (t,x) = velocityGrad (u t) (toNative x) := by
    ext i j
    rw [(slice_gradient u t hsu).2 x i j]
    unfold spatialPartial
    rw [fderiv_component hsu, ← eq]
    rfl
  unfold strainCubic strainAt
  simp only [Pi.pow_apply, hA]

/-- Local comparison on a finite window. Only the interior needs smooth
periodic slices and the physical enstrophy law. The envelope may retain
the entire viscous saving and signed cancellations. -/
theorem enstrophy_window_control {u : VelocityEvolution} {a b ν : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn (unitCellEnstrophy u) (Icc a b))
    (hu : ∀ t ∈ Ioo a b, ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hp : ∀ t ∈ Ioo a b, UnitPeriods (fun x => euclideanVelocity u (t,x)))
    (hl : ∀ t ∈ Ioo a b, HasDerivAt (unitCellEnstrophy u)
      (unitCellVortexStretching u t - ν * unitCellVorticityDissipation u t) t)
    {f : ℝ → ℝ} (hi : IntegrableOn f (Icc a b))
    (hf : ∀ t ∈ Ioo a b,
      -4 * cubeIntegral (fun x => (strainAt (u t) (toNative x)).det) -
        ν * unitCellVorticityDissipation u t ≤ f t) :
    unitCellEnstrophy u b - unitCellEnstrophy u a ≤ ∫ t in a..b, f t := by
  refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g' := fun t => unitCellVortexStretching u t - ν * unitCellVorticityDissipation u t)
    hab hc (fun t ht => (hl t ht).hasDerivWithinAt) hi ?_
  intro t ht
  rw [stretching_eq_strain_det u t (hu t ht) (hp t ht)]
  exact hf t ht

/-- Cubic strain cost of an increase, including windows starting at zero. -/
theorem unitCellEnstrophy_increment_le
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    unitCellEnstrophy u b - unitCellEnstrophy u a ≤
      (4 / Real.sqrt 54) * ∫ t in a..b, strainCubic u t := by
  rw [← intervalIntegral.integral_const_mul]
  have hew := euclideanVelocity_smoothOnNonnegativeTime (vorticity_smoothOnNonnegativeTime hs)
  have hws : ContinuousOn (euclideanVorticity u) (Icc a b ×ˢ (univ : Set ESpace)) :=
    hew.continuousOn.mono (by intro z hz; exact ⟨ha.trans hz.1.1, Set.mem_univ _⟩)
  have hc : ContinuousOn (unitCellEnstrophy u) (Icc a b) := by
    unfold unitCellEnstrophy energy
    simp only [sub_zero]
    have h1 : ContinuousOn (fun t => cubeIntegral (fun x => ‖euclideanVorticity u (t, x)‖ ^ 2))
        (Icc a b) :=
      cubeIntegral_continuousOn_Icc (F := fun z => ‖euclideanVorticity u z‖ ^ 2) (hws.norm.pow 2)
    exact ContinuousOn.mul (f := fun _ => (1 / 2 : ℝ)) continuousOn_const h1
  have hci : ContinuousOn (fun t => (4 / Real.sqrt 54) * strainCubic u t) (Icc a b) :=
    continuousOn_const.mul (strainCubic_continuousOn hs.velocity_smooth ha)
  have hu (t : ℝ) (ht : t ∈ Ioo a b) := eFutureSpatialSlice_contDiff
    (euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth) (ha.trans ht.1.le)
  have hp (t : ℝ) (ht : t ∈ Ioo a b) :=
    euclideanVelocity_unitPeriods hs.velocity_periodic (ha.trans ht.1.le)
  refine enstrophy_window_control (ν := ν) hab hc hu hp
    (fun t ht => unitCellEnstrophy_hasDerivAt hs (ha.trans_lt ht.1)) hci.integrableOn_Icc ?_
  intro t ht
  rw [← stretching_eq_strain_det u t (hu t ht) (hp t ht)]
  exact (sub_le_self _ (mul_nonneg hn.le (unitCellVorticityDissipation_nonneg u t))).trans
    (stretching_le_strainCubic u t (hu t ht) (hp t ht) (hs.incompressible t (ha.trans ht.1.le)))

/-- A finite-time unbounded enstrophy trajectory must beat each positive
rate after every restart. The *same* time witnesses both the negative
strain determinant overcoming viscosity and a large cubic strain moment.
Only interior slices and a local balance are assumed. -/
theorem concentration_witness {u : VelocityEvolution} {a T ν : ℝ}
    (hc : ContinuousOn (unitCellEnstrophy u) (Ico a T))
    (hu : ∀ t ∈ Ioo a T, ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hp : ∀ t ∈ Ioo a T, UnitPeriods (fun x => euclideanVelocity u (t,x)))
    (hd : ∀ t ∈ Ioo a T, ∀ x, staticDivergence (u t) x = 0)
    (hl : ∀ t ∈ Ioo a T, HasDerivAt (unitCellEnstrophy u)
      (unitCellVortexStretching u t - ν * unitCellVorticityDissipation u t) t)
    (hb : ∀ M : ℝ, ∃ b ∈ Ioo a T, M < unitCellEnstrophy u b)
    {R : ℝ} (hr : 0 ≤ R) :
    ∃ t ∈ Ioo a T, R + ν * unitCellVorticityDissipation u t <
      -4 * cubeIntegral (fun x => (strainAt (u t) (toNative x)).det) ∧
      R + ν * unitCellVorticityDissipation u t < 4 / Real.sqrt 54 * strainCubic u t := by
  obtain ⟨b, ⟨hab, hbt⟩, hbig⟩ := hb (unitCellEnstrophy u a + R * (T - a))
  obtain ⟨t, ⟨hat, htb⟩, he⟩ := exists_hasDerivAt_eq_slope (unitCellEnstrophy u)
    (fun s => unitCellVortexStretching u s - ν * unitCellVorticityDissipation u s)
    hab (hc.mono (fun _ hx => ⟨hx.1, hx.2.trans_lt hbt⟩))
    (fun s hs => hl s ⟨hs.1, hs.2.trans hbt⟩)
  have ht : t ∈ Ioo a T := ⟨hat, htb.trans hbt⟩
  have hs : R < unitCellVortexStretching u t - ν * unitCellVorticityDissipation u t := by
    rw [he, lt_div_iff₀ (sub_pos.mpr hab)]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hbt.le a) hr).trans_lt
      (by linarith only [hbig])
  have h := lt_sub_iff_add_lt.mp hs
  refine ⟨t, ht, ?_, h.trans_le (stretching_le_strainCubic u t (hu t ht) (hp t ht) (hd t ht))⟩
  rw [← stretching_eq_strain_det u t (hu t ht) (hp t ht)]
  exact h

/-- An increasing change of variable converts an upper growth envelope into
a budget on every compact window. No integrability of the rate is required. -/
theorem transformed_growth_le {Z P q Φ w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn Z (Icc a b)) (hz : ∀ t, 0 ≤ Z t)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt Z (P t) t)
    (hw : ∀ x, 0 ≤ x → 0 < w x)
    (hΦ : ∀ x, 0 ≤ x → HasDerivAt Φ (w x)⁻¹ x)
    (hi : IntegrableOn q (Icc a b))
    (hp : ∀ t ∈ Ioo a b, P t ≤ q t * w (Z t)) :
    Φ (Z b) - Φ (Z a) ≤ ∫ t in a..b, q t := by
  have hcont : ContinuousOn (Φ ∘ Z) (Icc a b) :=
    fun t ht => (hΦ _ (hz t)).continuousAt.comp_continuousWithinAt (hc t ht)
  refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g' := fun t => (w (Z t))⁻¹ * P t) hab hcont ?_ hi ?_
  · intro t ht
    exact ((hΦ _ (hz t)).comp t (hd t ht)).hasDerivWithinAt
  · intro t ht
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ (hw _ (hz t))).mpr (hp t ht)

/-- Osgood comparison at the logarithmic improvement of quadratic growth. -/
theorem loglog_growth_le {Z P q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn Z (Icc a b)) (hz : ∀ t, 0 ≤ Z t)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt Z (P t) t)
    (hi : IntegrableOn q (Icc a b))
    (hp : ∀ t ∈ Ioo a b, P t ≤ q t * ((2 + Z t) * Real.log (2 + Z t))) :
    2 + Z b ≤ Real.exp (Real.log (2 + Z a) * Real.exp (∫ t in a..b, q t)) := by
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 < Real.log (2 + x) :=
    Real.log_pos (by linarith)
  have h := transformed_growth_le (Φ := fun x => Real.log (Real.log (2 + x)))
    (w := fun x => (2 + x) * Real.log (2 + x)) hab hc hz hd
    (fun x hx => mul_pos (by linarith) (hpos x hx)) (by
      intro x hx
      have d : HasDerivAt (fun y : ℝ => 2 + y) 1 x := (hasDerivAt_id' x).const_add 2
      simpa only [one_mul, div_eq_mul_inv, mul_inv] using
        ((d.log (by dsimp; linarith)).log (hpos x hx).ne')) hi hp
  rw [← Real.log_le_iff_le_exp (by linarith [hz b])]
  have he := Real.exp_le_exp.mpr (sub_le_iff_le_add'.mp h)
  rw [Real.exp_log (hpos _ (hz b)), Real.exp_add, Real.exp_log (hpos _ (hz a))] at he
  exact he

/-- Unbounded enstrophy forces a violation of every finite transformed
budget. The signed determinant, dissipation and strain moment refer to
one and the same physical slice. -/
theorem loglog_concentration_witness {u : VelocityEvolution} {a T ν M : ℝ}
    (hc : ContinuousOn (unitCellEnstrophy u) (Ico a T))
    (hu : ∀ t ∈ Ioo a T, ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hp : ∀ t ∈ Ioo a T, UnitPeriods (fun x => euclideanVelocity u (t,x)))
    (hd : ∀ t ∈ Ioo a T, ∀ x, staticDivergence (u t) x = 0)
    (hl : ∀ t ∈ Ioo a T, HasDerivAt (unitCellEnstrophy u)
      (unitCellVortexStretching u t - ν * unitCellVorticityDissipation u t) t)
    (hb : ∀ L : ℝ, ∃ b ∈ Ioo a T, L < unitCellEnstrophy u b)
    (hM : ∀ b ∈ Ioo a T, (∫ s in a..b, unitCellEnstrophy u s) ≤ M)
    {R : ℝ} (hr : 0 ≤ R) :
    ∃ t ∈ Ioo a T,
      let z := unitCellEnstrophy u t
      let cost := R * z * ((2 + z) * Real.log (2 + z)) + ν * unitCellVorticityDissipation u t
      cost < -4 * cubeIntegral (fun x => (strainAt (u t) (toNative x)).det) ∧
      cost < 4 / Real.sqrt 54 * strainCubic u t := by
  obtain ⟨b, hbt, hbig⟩ := hb (Real.exp (Real.log (2 + unitCellEnstrophy u a) * Real.exp (R * M)))
  have hsub : Ioo a b ⊆ Ioo a T := fun _ hx => ⟨hx.1, hx.2.trans hbt.2⟩
  have hcb := hc.mono (show Icc a b ⊆ Ico a T from fun _ hx => ⟨hx.1, hx.2.trans_lt hbt.2⟩)
  by_contra hn
  have h := loglog_growth_le (q := fun t => R * unitCellEnstrophy u t)
    (P := fun t => unitCellVortexStretching u t - ν * unitCellVorticityDissipation u t)
    hbt.1.le hcb (unitCellEnstrophy_nonneg u) (fun t ht => hl t (hsub ht))
    (continuousOn_const.mul hcb).integrableOn_Icc (by
      intro t ht
      have ht' := hsub ht
      apply le_of_not_gt
      intro hg
      have hs := lt_sub_iff_add_lt.mp hg
      apply hn
      refine ⟨t, ht', ?_, hs.trans_le (stretching_le_strainCubic u t (hu t ht') (hp t ht') (hd t ht'))⟩
      rw [← stretching_eq_strain_det u t (hu t ht') (hp t ht')]
      exact hs)
  rw [intervalIntegral.integral_const_mul] at h
  have hlog : 0 ≤ Real.log (2 + unitCellEnstrophy u a) :=
    Real.log_nonneg (by linarith [unitCellEnstrophy_nonneg u a])
  have bound := h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM b hbt) hr)) hlog))
  linarith only [bound, hbig]

/-- Squaring the logarithm destroys this comparison method. Every primitive
for the reciprocal weight is bounded above on the nonnegative axis. -/
theorem logSquared_primitive_bounded {Φ : ℝ → ℝ}
    (hd : ∀ x, 0 ≤ x → HasDerivAt Φ ((2 + x) * Real.log (2 + x) ^ 2)⁻¹ x)
    {b : ℝ} (hb : 0 ≤ b) :
    Φ b < Φ 0 + (Real.log 2)⁻¹ := by
  let F := fun x => Φ x + (Real.log (2 + x))⁻¹
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 < Real.log (2 + x) := Real.log_pos (by linarith)
  have hf (x : ℝ) (hx : 0 ≤ x) : HasDerivAt F 0 x := by
    have d : HasDerivAt (fun y : ℝ => 2 + y) 1 x := (hasDerivAt_id' x).const_add 2
    have hi := (d.log (by dsimp; linarith)).inv (hp x hx).ne'
    convert (hd x hx).add hi using 1
    simp [div_eq_mul_inv, mul_comm]
  have he : F b = F 0 := by
    rcases hb.eq_or_lt with h | h
    · rw [h]
    obtain ⟨c, _, hs⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) h
      (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => hf x hx.1.le)
    have hz := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp hs
    linarith only [hz]
  simp only [F, add_zero] at he
  linarith only [he, inv_pos.mpr (hp b hb)]

/-- Obstruction at the level of localized dilation laws. If a seed has
positive net production P, scaling its enstrophy by λ and net rate by λ³
defeats every fixed logarithmic comparison coefficient, even at
arbitrarily large dilations. This lemma assumes the scaling laws as
scalar inputs and makes no assertion of persistence in time. -/
theorem localized_scaling_obstruction {Z P R L : ℝ} (hz : 0 ≤ Z)
    (hp : 0 < P) (hr : 0 ≤ R) :
    ∃ s : ℝ, L < s ∧ 1 ≤ s ∧
      R * (s * Z) * ((2 + s * Z) * Real.log (2 + s * Z)) < s ^ 3 * P := by
  obtain ⟨n, hn⟩ := exists_gt (max (max L 1) (2 * R * Z * (2 + Z)^2 / P))
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hn
  obtain ⟨hl, ho⟩ := max_lt_iff.mp h1
  have hn0 : 0 < n := by linarith
  have hs : n ≤ n^2 := by nlinarith
  have h3 := (div_lt_iff₀ hp).mp h2
  have ha : 2 + n^2 * Z ≤ n^2 * (2 + Z) := by linarith
  have hc : 2 + n^2 * Z ≤ (n * (2 + Z))^2 := by
    rw [mul_pow]
    exact ha.trans (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg n))
  have hlog : Real.log (2 + n^2 * Z) ≤ 2 * (n * (2 + Z)) := by
    have h := Real.log_le_log (by positivity) hc
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_le_sub_one_of_pos (show 0 < n * (2 + Z) by positivity)]
  refine ⟨n^2, hl.trans_le hs, ho.le.trans hs, ?_⟩
  calc
    _ ≤ R * (n^2 * Z) * ((n^2 * (2 + Z)) * (2 * (n * (2 + Z)))) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans
          (mul_le_mul_of_nonneg_right ha (by positivity))) (by positivity)
    _ = 2 * R * Z * (2 + Z)^2 * n^5 := by ring
    _ < n * P * n^5 := mul_lt_mul_of_pos_right h3 (by positivity)
    _ = _ := by ring

/-- The curl direction annihilates the skew part of the velocity gradient. -/
private theorem curl_swap (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Space) :
    vorticityVec A ⬝ᵥ A.mulVec v = v ⬝ᵥ A.mulVec (vorticityVec A) := by
  simp [vorticityVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private theorem curl_swap_slice (u : VelocityEvolution) (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x))) (x : ESpace) :
    let v := fun y => euclideanVelocity u (t,y)
    let w := euclideanVorticity u (t,x)
    ⟪w, fderiv ℝ v x (v x)⟫_ℝ = ⟪v x, fderiv ℝ v x w⟫_ℝ := by
  have h := curl_swap (velocityGrad (u t) (toNative x)) (u t (toNative x))
  rw [vorticityVec_velocityGrad_evolution, velocityGrad_mulVec, velocityGrad_mulVec] at h
  have chain := spatialDerivative_nativeVelocity (euclideanVelocity u)
    (t := t) (x := x) (hu.differentiable (by simp) x)
  rw [nativeVelocity_euclideanVelocity] at chain
  change vorticity u t (toNative x) ⬝ᵥ spatialDerivative u t (toNative x) _ =
    u t (toNative x) ⬝ᵥ spatialDerivative u t (toNative x) _ at h
  rw [chain] at h
  simpa [euclideanVorticity, euclideanVelocity, PiLp.inner_apply, dotProduct,
    mul_comm, eSpatialDerivative] using h

private theorem periodic_vorticity_div (u : VelocityEvolution) (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hw : ContDiff ℝ ∞ (fun x => euclideanVorticity u (t,x))) (x : ESpace) :
    Navier.Construction.ProblemStatement.spatialDivergence (euclideanVorticity u) t x = 0 := by
    let v := fun x => euclideanVelocity u (t,x)
    have h := divergence_nativeVelocity (euclideanVelocity (fun t => vorticity u t))
      (t := t) (x := x) (hw.differentiable (by simp) x)
    rw [nativeVelocity_euclideanVelocity] at h
    have hs : ContDiff ℝ ∞ (u t) := by
      have e : u t = fun y => toNative (v (toEuclidean y)) := by
        funext y
        simp [v, euclideanVelocity]
      rw [e]
      exact toNative.contDiff.comp (hu.comp toEuclidean.contDiff)
    exact h.symm.trans (Navier.Analysis.CurlIdentities.staticDivergence_staticCurl_eq_zero
      (u t) _ ((hs.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt))

/-- Spatially varying Beltrami coefficient. The sole correction to residual
stretching is transport of the coefficient along the residual itself. -/
theorem stretching_eq_beltrami_defect (u : VelocityEvolution) (t : ℝ)
    (c : ESpace → ℝ) (hc : ContDiff ℝ ∞ c) (hpc : UnitPeriods c)
    (hu : ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hw : ContDiff ℝ ∞ (fun x => euclideanVorticity u (t,x)))
    (hp : UnitPeriods (fun x => euclideanVelocity u (t,x)))
    (hq : UnitPeriods (fun x => euclideanVorticity u (t,x)))
    (hd : ∀ x, staticDivergence (u t) x = 0) :
    unitCellVortexStretching u t = cubeIntegral (fun x =>
      let r := euclideanVorticity u (t,x) - c x • euclideanVelocity u (t,x)
      ⟪r, fderiv ℝ (fun y => euclideanVelocity u (t,y)) x r⟫_ℝ -
        ‖euclideanVelocity u (t,x)‖^2 * fderiv ℝ c x r) := by
  let v := fun x => euclideanVelocity u (t,x)
  let w := fun x => euclideanVorticity u (t,x)
  have dv (x : ESpace) : (∑ i : Fin 3, spatialPartial i v x i) = 0 := by
    have h := divergence_nativeVelocity (euclideanVelocity u)
      (t := t) (x := x) (hu.differentiable (by simp) x)
    rw [nativeVelocity_euclideanVelocity] at h
    exact h.symm.trans (hd _)
  have dw := periodic_vorticity_div u t hu hw
  let F := fun x => c x * ‖v x‖^2
  let H := fun x => c x * F x
  have cf : ContDiff ℝ ∞ F := hc.mul (hu.norm_sq ℝ)
  have ch : ContDiff ℝ ∞ H := hc.mul cf
  have pf : UnitPeriods F := by
    intro x i
    unfold F v
    rw [hpc x i]
    exact congrArg (fun z : ESpace => c x * ‖z‖^2) (hp x i)
  have ph : UnitPeriods H := by
    intro x i
    unfold H
    rw [hpc x i, pf x i]
  have z₁ := cubeIntegral_fderiv_apply_zero cf hw pf hq dw
  have z₂ := cubeIntegral_fderiv_apply_zero ch hu ph hp dv
  let A := fun x => fderiv ℝ v x
  let r := fun x => w x - c x • v x
  let b := fun x => ⟪w x, A x (w x)⟫_ℝ
  let f := fun x => fderiv ℝ F x (w x)
  let g := fun x => fderiv ℝ H x (v x)
  have e (x : ESpace) : ⟪r x, A x (r x)⟫_ℝ - ‖v x‖^2 * fderiv ℝ c x (r x) =
      b x - f x + (1/2:ℝ) * g x := by
    have h : ⟪w x, A x (v x)⟫_ℝ = ⟪v x, A x (w x)⟫_ℝ := curl_swap_slice u t hu x
    have dF (y : ESpace) : fderiv ℝ F x y =
        c x * (2 * ⟪v x, A x y⟫_ℝ) + ‖v x‖^2 * fderiv ℝ c x y := by
      unfold F A
      have hv : ContDiff ℝ ∞ v := hu
      rw [fderiv_fun_mul (hc.differentiable (by simp) x)
        ((hv.norm_sq ℝ).differentiable (by simp) x)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, fderiv_normsq hv]
    unfold r b f g H
    rw [fderiv_fun_mul (hc.differentiable (by simp) x) (cf.differentiable (by simp) x)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dF, map_sub, map_smul,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h]
    unfold F
    ring
  have cb : Continuous b :=
    (hw.inner ℝ ((hu.fderiv_right (by simp)).clm_apply hw)).continuous
  have c₁ : Continuous f := ((cf.fderiv_right (by simp)).clm_apply hw).continuous
  have c₂ : Continuous g := ((ch.fderiv_right (by simp)).clm_apply hu).continuous
  change cubeIntegral b = cubeIntegral (fun x =>
    ⟪r x, A x (r x)⟫_ℝ - ‖v x‖^2 * fderiv ℝ c x (r x))
  simp_rw [e]
  have cp : Continuous (fun x => b x - f x) := cb.sub c₁
  have cq : Continuous (fun x => (1/2:ℝ) * g x) := continuous_const.mul c₂
  change cubeIntegral f = 0 at z₁
  change cubeIntegral g = 0 at z₂
  rw [cubeIntegral_add cp cq, cubeIntegral_sub cb c₁, cubeIntegral_const_mul, z₁, z₂]
  ring

/-- Local upper cost. Retain the sign of the coefficient transport. -/
def beltramiCost (u : VelocityEvolution) (t : ℝ) (c : ESpace → ℝ) : ℝ :=
  cubeIntegral fun x =>
    let r := euclideanVorticity u (t,x) - c x • euclideanVelocity u (t,x)
    ‖fderiv ℝ (fun y => euclideanVelocity u (t,y)) x‖ * ‖r‖^2 -
      ‖euclideanVelocity u (t,x)‖^2 * fderiv ℝ c x r

/-- Quadratic residual in the semidefinite metric ‖A‖I − sym A. -/
def strainGap (A : ESpace →L[ℝ] ESpace) (r : ESpace) : ℝ :=
  ‖A‖ * ‖r‖^2 - ⟪r, A r⟫_ℝ

theorem strainGap_nonneg (A : ESpace →L[ℝ] ESpace) (r : ESpace) :
    0 ≤ strainGap A r := by
  apply sub_nonneg.mpr
  calc
    _ ≤ |⟪r, A r⟫_ℝ| := le_abs_self _
    _ ≤ ‖r‖ * ‖A r‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖r‖ * (‖A‖ * ‖r‖) := mul_le_mul_of_nonneg_left (A.le_opNorm r) (norm_nonneg _)
    _ = _ := by ring

/-- Exact excess above the signed production. Both coefficient transport
terms cancel in the difference, even for a spatially varying fit. -/
theorem beltramiCost_gap (u : VelocityEvolution) (t : ℝ)
    (c : ESpace → ℝ) (hc : ContDiff ℝ ∞ c) (hpc : UnitPeriods c)
    (hu : ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hw : ContDiff ℝ ∞ (fun x => euclideanVorticity u (t,x)))
    (hp : UnitPeriods (fun x => euclideanVelocity u (t,x)))
    (hq : UnitPeriods (fun x => euclideanVorticity u (t,x)))
    (hd : ∀ x, staticDivergence (u t) x = 0) :
    beltramiCost u t c - unitCellVortexStretching u t =
      cubeIntegral (fun x => strainGap (fderiv ℝ (fun y => euclideanVelocity u (t,y)) x)
        (euclideanVorticity u (t,x) - c x • euclideanVelocity u (t,x))) := by
  rw [stretching_eq_beltrami_defect u t c hc hpc hu hw hp hq hd]
  let v := fun x => euclideanVelocity u (t,x)
  let r := fun x => euclideanVorticity u (t,x) - c x • v x
  let A := fun x => fderiv ℝ v x
  have cr : Continuous r := hw.continuous.sub (hc.continuous.smul hu.continuous)
  have ca : Continuous A := hu.continuous_fderiv (by simp)
  have cf : Continuous (fun x => ‖v x‖^2 * fderiv ℝ c x (r x)) :=
    (hu.continuous.norm.pow 2).mul ((hc.continuous_fderiv (by simp)).clm_apply cr)
  unfold beltramiCost
  rw [← cubeIntegral_sub]
  · apply congrArg cubeIntegral
    funext x
    exact sub_sub_sub_cancel_right _ _ _
  · exact (ca.norm.mul (cr.norm.pow 2)).sub cf
  · exact (cr.inner (𝕜 := ℝ) (ca.clm_apply cr)).sub cf

/-- A single extra direction in the fit has an exact quadratic gain.
The slope pairing includes both orientations, so A need not be symmetric. -/
theorem strainGap_fit (A : ESpace →L[ℝ] ESpace) (w v : ESpace) (c : ℝ) :
    let b := 2 * ‖A‖ * ⟪w,v⟫_ℝ - ⟪w,A v⟫_ℝ - ⟪v,A w⟫_ℝ
    strainGap A (w - c • v) = strainGap A w - c*b + c^2 * strainGap A v := by
  dsimp only [strainGap]
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, map_sub, map_smul]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Even a degenerate direction has a well-defined optimal saving.
Real division by zero is zero; in that case the linear term must vanish. -/
theorem strainGap_optimal (A : ESpace →L[ℝ] ESpace) (w v : ESpace) (c : ℝ) :
    let b := 2 * ‖A‖ * ⟪w,v⟫_ℝ - ⟪w,A v⟫_ℝ - ⟪v,A w⟫_ℝ
    let d := strainGap A v
    strainGap A (w - c • v) =
      strainGap A w - b^2/(4*d) + d * (c - b/(2*d))^2 := by
  let b := 2 * ‖A‖ * ⟪w,v⟫_ℝ - ⟪w,A v⟫_ℝ - ⟪v,A w⟫_ℝ
  let d := strainGap A v
  change _ = strainGap A w - b^2/(4*d) + d * (c - b/(2*d))^2
  have e (x : ℝ) : strainGap A (w - x • v) = strainGap A w - x*b + x^2*d :=
    strainGap_fit A w v x
  rw [e]
  by_cases hd : d = 0
  · have hb : b = 0 := by
      by_contra hn
      have h := strainGap_nonneg A (w - ((strainGap A w + 1)/b) • v)
      rw [e, hd, div_mul_cancel₀ _ hn] at h
      linarith
    simp [hd, hb]
  field_simp
  ring

theorem stretching_le_beltramiCost (u : VelocityEvolution) (t : ℝ)
    (c : ESpace → ℝ) (hc : ContDiff ℝ ∞ c) (hpc : UnitPeriods c)
    (hu : ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hw : ContDiff ℝ ∞ (fun x => euclideanVorticity u (t,x)))
    (hp : UnitPeriods (fun x => euclideanVelocity u (t,x)))
    (hq : UnitPeriods (fun x => euclideanVorticity u (t,x)))
    (hd : ∀ x, staticDivergence (u t) x = 0) :
    unitCellVortexStretching u t ≤ beltramiCost u t c := by
  apply sub_nonneg.mp
  rw [beltramiCost_gap u t c hc hpc hu hw hp hq hd]
  exact cubeIntegral_nonneg fun _ => strainGap_nonneg _ _

/-- No constant-speed assumption, and even the proportionality factor
may vary. The cancellation is integrated over the periodic cell. -/
theorem stretching_zero_of_beltrami (u : VelocityEvolution) (t : ℝ)
    (c : ESpace → ℝ) (hc : ContDiff ℝ ∞ c) (hpc : UnitPeriods c)
    (hu : ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hw : ContDiff ℝ ∞ (fun x => euclideanVorticity u (t,x)))
    (hp : UnitPeriods (fun x => euclideanVelocity u (t,x)))
    (hq : UnitPeriods (fun x => euclideanVorticity u (t,x)))
    (hd : ∀ x, staticDivergence (u t) x = 0)
    (he : ∀ x, euclideanVorticity u (t,x) = c x • euclideanVelocity u (t,x)) :
    unitCellVortexStretching u t = 0 := by
  rw [stretching_eq_beltrami_defect u t c hc hpc hu hw hp hq hd]
  simp only [he, sub_self, map_zero, inner_zero_right, mul_zero, cubeIntegral_zero]

/-- The time is selected before the coefficient. Even an adaptive spatial
fit chosen after observing the slice must pay this much. -/
theorem beltrami_concentration_witness {u : VelocityEvolution} {a T ν M : ℝ}
    (hc : ContinuousOn (unitCellEnstrophy u) (Ico a T))
    (hu : ∀ t ∈ Ioo a T, ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hw : ∀ t ∈ Ioo a T, ContDiff ℝ ∞ (fun x => euclideanVorticity u (t,x)))
    (hq : ∀ t ∈ Ioo a T, UnitPeriods (fun x => euclideanVorticity u (t,x)))
    (hp : ∀ t ∈ Ioo a T, UnitPeriods (fun x => euclideanVelocity u (t,x)))
    (hd : ∀ t ∈ Ioo a T, ∀ x, staticDivergence (u t) x = 0)
    (hl : ∀ t ∈ Ioo a T, HasDerivAt (unitCellEnstrophy u)
      (unitCellVortexStretching u t - ν * unitCellVorticityDissipation u t) t)
    (hb : ∀ L : ℝ, ∃ b ∈ Ioo a T, L < unitCellEnstrophy u b)
    (hM : ∀ b ∈ Ioo a T, (∫ s in a..b, unitCellEnstrophy u s) ≤ M)
    {R : ℝ} (hr : 0 ≤ R) :
    ∃ t ∈ Ioo a T,
      let z := unitCellEnstrophy u t
      let cost := R * z * ((2 + z) * Real.log (2 + z)) + ν * unitCellVorticityDissipation u t
      ∀ c : ESpace → ℝ, ContDiff ℝ ∞ c → UnitPeriods c → cost < beltramiCost u t c := by
  obtain ⟨t, ht, h, _⟩ := loglog_concentration_witness hc hu hp hd hl hb hM hr
  rw [← stretching_eq_strain_det u t (hu t ht) (hp t ht)] at h
  refine ⟨t, ht, ?_⟩
  dsimp only
  intro c hs hpc
  exact h.trans_le (stretching_le_beltramiCost u t c hs hpc
    (hu t ht) (hw t ht) (hp t ht) (hq t ht) (hd t ht))

/-- Orthogonal projection onto the velocity. The coefficient is helicity
divided by the squared L² norm. Assume positive kinetic energy.
-/
theorem beltrami_projection (v w : ESpace → ESpace)
    (hv : Continuous v) (hw : Continuous w)
    (hk : 0 < cubeIntegral (fun x => ‖v x‖^2)) (c : ℝ) :
    let K := cubeIntegral (fun x => ‖v x‖^2)
    let H := cubeIntegral (fun x => ⟪w x, v x⟫_ℝ)
    cubeIntegral (fun x => ‖w x - c • v x‖^2) =
      cubeIntegral (fun x => ‖w x‖^2) - H^2 / K + K * (c - H/K)^2 := by
  have he (x : ESpace) : ‖w x - c • v x‖^2 =
      ‖w x‖^2 - (2*c) * ⟪w x, v x⟫_ℝ + c^2 * ‖v x‖^2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have a : Continuous (fun x => ‖w x‖^2) := hw.norm.pow 2
  have b : Continuous (fun x => (2*c) * ⟪w x, v x⟫_ℝ) :=
    continuous_const.mul (hw.inner (𝕜 := ℝ) hv)
  have d : Continuous (fun x => c^2 * ‖v x‖^2) := continuous_const.mul (hv.norm.pow 2)
  have e : Continuous (fun x => ‖w x‖^2 - (2*c) * ⟪w x, v x⟫_ℝ) := a.sub b
  dsimp only
  simp_rw [he]
  rw [cubeIntegral_add e d, cubeIntegral_sub a b, cubeIntegral_const_mul, cubeIntegral_const_mul]
  field_simp
  ring

/-- The periodic rate pays only the helicity-orthogonal part of the
vorticity. This improves the gradient estimate by exactly G H²/K. -/
theorem enstrophy_rate_le_helicity_defect
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 < t)
    (hk : 0 < cubeIntegral (fun x => ‖euclideanVelocity u (t,x)‖^2))
    {G : ℝ} (hg : ∀ y ∈ cube,
      ‖fderiv ℝ (fun x => euclideanVelocity u (t,x)) (toSpace y)‖ ≤ G) :
    let K := cubeIntegral (fun x => ‖euclideanVelocity u (t,x)‖^2)
    let H := cubeIntegral (fun x => ⟪euclideanVorticity u (t,x), euclideanVelocity u (t,x)⟫_ℝ)
    deriv (unitCellEnstrophy u) t + ν * unitCellVorticityDissipation u t ≤
      G * (2 * unitCellEnstrophy u t - H^2/K) := by
  let v := fun x => euclideanVelocity u (t,x)
  let w := fun x => euclideanVorticity u (t,x)
  let K := cubeIntegral (fun x => ‖v x‖^2)
  let H := cubeIntegral (fun x => ⟪w x, v x⟫_ℝ)
  let r := fun x => w x - (H/K) • v x
  have hv : ContDiff ℝ ∞ v := eFutureSpatialSlice_contDiff
    (euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth) ht.le
  have hw : ContDiff ℝ ∞ w := eFutureSpatialSlice_contDiff
    (euclideanVelocity_smoothOnNonnegativeTime (vorticity_smoothOnNonnegativeTime hs)) ht.le
  have h := stretching_le_beltramiCost u t (fun _ => H/K) contDiff_const (by intro x i; rfl)
    hv hw (euclideanVelocity_unitPeriods hs.velocity_periodic ht.le)
    (euclideanVelocity_unitPeriods (vorticity_periodic hs.velocity_periodic) ht.le)
    (hs.incompressible t ht.le)
  unfold beltramiCost at h
  simp [fderiv_fun_const] at h
  have cr : Continuous r := hw.continuous.sub ((continuous_const (y := H/K)).smul hv.continuous)
  have hle : cubeIntegral (fun x => ‖fderiv ℝ v x‖ * ‖r x‖^2) ≤
      cubeIntegral (fun x => G * ‖r x‖^2) :=
    cubeIntegral_mono_on_cube ((hv.continuous_fderiv (by simp)).norm.mul (cr.norm.pow 2))
      (continuous_const.mul (cr.norm.pow 2))
      (fun y hy => mul_le_mul_of_nonneg_right (hg y hy) (sq_nonneg _))
  rw [cubeIntegral_const_mul] at hle
  have hr : cubeIntegral (fun x => ‖r x‖^2) =
      cubeIntegral (fun x => ‖w x‖^2) - H^2/K + K * (H/K - H/K)^2 :=
    beltrami_projection v w hv.continuous hw.continuous hk (H/K)
  have hz : cubeIntegral (fun x => ‖w x‖^2) = 2 * unitCellEnstrophy u t := by
    simp [unitCellEnstrophy, energy, w]
  rw [hr, hz, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hle
  dsimp only
  rw [(unitCellEnstrophy_hasDerivAt hs ht).deriv, sub_add_cancel]
  exact h.trans hle

/-- The normalized squared residual for the velocity span, with totalized
division at vanishing vorticity. K=∫|u|², W=∫|ω|², H=∫⟨ω,u⟩. -/
def helicityGhost (K W H : ℝ) : ℝ := (W - H^2/K)/W

/-- The optimal constant-pitch projection realizes exactly the relative
ghost fraction in the real L² metric. -/
theorem helicityGhost_projection (v w : ESpace → ESpace)
    (hv : Continuous v) (hw : Continuous w)
    (hk : 0 < cubeIntegral (fun x => ‖v x‖^2)) :
    let K := cubeIntegral (fun x => ‖v x‖^2)
    let W := cubeIntegral (fun x => ‖w x‖^2)
    let H := cubeIntegral (fun x => ⟪w x,v x⟫_ℝ)
    helicityGhost K W H = cubeIntegral (fun x => ‖w x - (H/K) • v x‖^2)/W ∧
      helicityGhost K W H ∈ Icc (0:ℝ) 1 := by
  intro K W H
  have h : cubeIntegral (fun x => ‖w x - (H/K) • v x‖^2) = W - H^2/K := by
    simpa only [H, K, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
      beltrami_projection v w hv hw hk (H/K)
  have hw0 : 0 ≤ W := cubeIntegral_nonneg (fun _ => sq_nonneg _)
  unfold helicityGhost
  rw [h]
  refine ⟨rfl, div_nonneg (h ▸ cubeIntegral_nonneg (fun x => sq_nonneg ‖w x - (H/K) • v x‖)) hw0, ?_⟩
  exact div_le_one_of_le₀ (sub_le_self _ (div_nonneg (sq_nonneg _) hk.le)) hw0

/-- Algebraic four-dimensional lift: optimize 1−2|cH|/(W+c²K).
Only the action and charge moments enter. No spacetime field equation
is asserted. The two optimizers generally differ. -/
theorem helicityGhost_calibration {K W H : ℝ} (hk : 0 < K) (hw : 0 < W)
    (c : ℝ) :
    let d := 1 - |H| / Real.sqrt (K*W)
    helicityGhost K W H = d * (2 - d) ∧
      d ≤ 1 - 2 * |c*H| / (W + c^2*K) := by
  intro d
  have hs := Real.sqrt_pos.mpr (mul_pos hk hw)
  constructor
  · unfold helicityGhost d
    field_simp
    rw [show W*K * (Real.sqrt (W*K) - |H|) * (Real.sqrt (W*K) * 2 -
        (Real.sqrt (W*K) - |H|)) = W*K * (Real.sqrt (W*K)^2 - |H|^2) by ring]
    rw [Real.sq_sqrt (by positivity), sq_abs]
    ring
  · unfold d
    apply sub_le_sub_left
    rw [div_le_div_iff₀ (by positivity) hs, abs_mul]
    have hj := sq_nonneg (Real.sqrt W - |c| * Real.sqrt K)
    rw [sub_sq, mul_pow, sq_abs, Real.sq_sqrt hw.le, Real.sq_sqrt hk.le] at hj
    rw [Real.sqrt_mul hk.le]
    nlinarith only [mul_nonneg (abs_nonneg H) hj]

/-- Differentiating the optimal residual costs no derivative of the
minimizing coefficient. J is the vorticity/curl pairing. The energy,
helicity and enstrophy laws are explicit hypotheses. -/
theorem projected_enstrophy_derivative {K H Z : ℝ → ℝ} {t ν B D J : ℝ}
    (hk : 0 < K t) (dk : HasDerivAt K (-4*ν*Z t) t)
    (dh : HasDerivAt H (-2*ν*J) t) (dz : HasDerivAt Z (B - ν*D) t) :
    HasDerivAt (fun s => Z s - H s ^ 2 / (2 * K s))
      (B - ν * (D - 2*(H t/K t)*J + (H t/K t)^2 * (2*Z t))) t := by
  convert dz.sub ((dh.pow 2).div (dk.const_mul 2) (by simpa using hk.ne')) using 1
  dsimp
  field_simp
  ring

/-- An unbounded trajectory exhausts every finite normalized excess
budget. One endpoint defeats all integrable envelopes, with a possibly
different smooth spatial fit at every time. No time regularity of the
selected coefficients is required. -/
theorem beltrami_excess_unbounded {u : VelocityEvolution} {a T ν M : ℝ}
    (hc : ContinuousOn (unitCellEnstrophy u) (Ico a T))
    (hu : ∀ t ∈ Ioo a T, ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hw : ∀ t ∈ Ioo a T, ContDiff ℝ ∞ (fun x => euclideanVorticity u (t,x)))
    (hq : ∀ t ∈ Ioo a T, UnitPeriods (fun x => euclideanVorticity u (t,x)))
    (hp : ∀ t ∈ Ioo a T, UnitPeriods (fun x => euclideanVelocity u (t,x)))
    (hd : ∀ t ∈ Ioo a T, ∀ x, staticDivergence (u t) x = 0)
    (hl : ∀ t ∈ Ioo a T, HasDerivAt (unitCellEnstrophy u)
      (unitCellVortexStretching u t - ν * unitCellVorticityDissipation u t) t)
    (hb : ∀ L : ℝ, ∃ b ∈ Ioo a T, L < unitCellEnstrophy u b)
    (hM : ∀ b ∈ Ioo a T, (∫ s in a..b, unitCellEnstrophy u s) ≤ M)
    {R : ℝ} (hr : 0 ≤ R) (L : ℝ) :
    ∃ b ∈ Ioo a T, ∀ q : ℝ → ℝ, IntegrableOn q (Icc a b) →
      (∀ t ∈ Ioo a b, ∃ c : ESpace → ℝ, ContDiff ℝ ∞ c ∧ UnitPeriods c ∧
        beltramiCost u t c - ν * unitCellVorticityDissipation u t ≤
          (R * unitCellEnstrophy u t + q t) *
            ((2 + unitCellEnstrophy u t) * Real.log (2 + unitCellEnstrophy u t))) →
      L < ∫ s in a..b, q s := by
  obtain ⟨b, hbt, hbig⟩ := hb (Real.exp (Real.log (2 + unitCellEnstrophy u a) *
    Real.exp (R * M + L)))
  refine ⟨b, hbt, ?_⟩
  intro q hi hqfit
  have hsub : Ioo a b ⊆ Ioo a T := fun _ hx => ⟨hx.1, hx.2.trans hbt.2⟩
  have hcb := hc.mono (show Icc a b ⊆ Ico a T from fun _ hx => ⟨hx.1, hx.2.trans_lt hbt.2⟩)
  have hR : ContinuousOn (fun t => R * unitCellEnstrophy u t) (Icc a b) :=
    continuousOn_const.mul hcb
  have h := loglog_growth_le (q := fun t => R * unitCellEnstrophy u t + q t)
    (P := fun t => unitCellVortexStretching u t - ν * unitCellVorticityDissipation u t)
    hbt.1.le hcb (unitCellEnstrophy_nonneg u) (fun t ht => hl t (hsub ht))
    (hR.integrableOn_Icc.add hi) (by
      intro t ht
      obtain ⟨c, cs, cp, bound⟩ := hqfit t ht
      have ht' := hsub ht
      exact (sub_le_sub (stretching_le_beltramiCost u t c cs cp
        (hu t ht') (hw t ht') (hp t ht') (hq t ht') (hd t ht')) le_rfl).trans bound)
  rw [intervalIntegral.integral_add
    (hR.intervalIntegrable_of_Icc hbt.1.le)
    (intervalIntegrable_iff_integrableOn_Icc_of_le hbt.1.le |>.mpr hi),
    intervalIntegral.integral_const_mul] at h
  by_contra! hn
  have hlog : 0 ≤ Real.log (2 + unitCellEnstrophy u a) :=
    Real.log_nonneg (by linarith [unitCellEnstrophy_nonneg u a])
  have bound := h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left (hM b hbt) hr) hn)) hlog))
  linarith only [bound, hbig]

/-- A completed square in any real Hilbert model of a curl chain
u, w=curl u, k=curl w. Only the two indicated moment identities enter.
The result controls dissipation of the moving residual without a lower
bound on kinetic energy. -/
theorem curlResidual_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w k : E) (c : ℝ) (h₁ : ⟪w,u⟫_ℝ = c * ‖u‖^2)
    (h₂ : ⟪k,u⟫_ℝ = ‖w‖^2) :
    4 * ‖k‖^2 - 3 * ‖k - c • w‖^2 = ‖k + (3*c) • w - (6*c^2) • u‖^2 := by
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, h₁, h₂]
  ring

/-- The derivative of the enstrophy is subject to two simultaneous
constraints when the gradient-killing part F of the Lamb vector pairs
with k=curl ω. The pairing is an explicit premise. -/
theorem lamb_witness_floor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F k : E) {ν A : ℝ} (hn : 0 < ν) (hp : A + ν * ‖k‖^2 < ⟪F,k⟫_ℝ) :
    4 * ν * A + ‖F - (2*ν) • k‖^2 < ‖F‖^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith only [mul_lt_mul_of_pos_left hp hn]

/-- Sharp scalar absorption for a fourth-power production estimate.
The polynomial remainder vanishes at B = 4νD/3. -/
theorem residual_absorption {B ν D M : ℝ} (hn : 0 < ν) (hd : 0 ≤ D)
    (hm : 0 ≤ M) (h : B^4 ≤ M * D^3) :
    B - ν*D ≤ 27*M/(256*ν^3) := by
  rcases hd.eq_or_lt with hz | hp
  · subst D
    simp only [zero_pow (by decide : 3 ≠ 0), mul_zero] at h
    have hb : B ≤ 0 := by
      by_contra! hh
      exact (not_lt.mpr h) (by positivity)
    rw [mul_zero, sub_zero]
    exact hb.trans (by positivity)
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < D^3 by positivity)
  have p : 0 ≤ 3 * B^2 + 8 * B * (ν*D) + 16 * (ν*D)^2 := by
    nlinarith only [sq_nonneg (B + 4*(ν*D)), sq_nonneg B]
  have q := mul_nonneg (sq_nonneg (3*B - 4*(ν*D))) p
  linarith only [q, h]

/-- Remove any tested direction p orthogonal to the solenoidal Lamb
force. In particular use a linear combination of velocity and curl.
The gain is positive for a nonzero orthogonal projection of k. -/
theorem lamb_orthogonal_floor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F k p : E) {ν A : ℝ} (hn : 0 < ν) (ho : ⟪F,p⟫_ℝ = 0)
    (hp : A + ν * ‖k‖^2 < ⟪F,k⟫_ℝ) :
    4*ν*(A + ν*(2*⟪k,p⟫_ℝ - ‖p‖^2)) + ‖F - (2*ν) • (k-p)‖^2 < ‖F‖^2 := by
  apply lamb_witness_floor F (k-p) hn
  rw [inner_sub_right, ho, norm_sub_sq_real]
  linarith only [hp]

/-- Scalar step of the projected-force route. Y and X model squared
half and three-halves Sobolev norms, A the accumulated forcing budget
plus the initial Y. The fractional heat and interpolation estimates are
hypotheses. Retaining terminal Y saves its whole square. -/
theorem fractional_budget_log_bound {Y X A Z a' y' z' : ℝ → ℝ} {s t ν C : ℝ}
    (hn : 0 < ν) (hc : 0 ≤ C) (hst : s ≤ t)
    (hA : ContinuousOn A (Icc s t)) (hY : ContinuousOn Y (Icc s t))
    (hZ : ContinuousOn Z (Icc s t)) (hz : ∀ x ∈ Icc s t, 0 ≤ Z x)
    (ha : ∀ x ∈ Ioo s t, HasDerivAt A (a' x) x)
    (hy : ∀ x ∈ Ioo s t, HasDerivAt Y (y' x) x)
    (hd : ∀ x ∈ Ioo s t, HasDerivAt Z (z' x) x)
    (hbudget : ∀ x ∈ Ioo s t, 0 ≤ Y x ∧ Y x ≤ A x ∧ 0 ≤ a' x)
    (hheat : ∀ x ∈ Ioo s t, y' x + ν * X x ≤ a' x)
    (hinterp : ∀ x ∈ Ioo s t, 4 * Z x ^ 2 ≤ Y x * X x)
    (hrate : ∀ x ∈ Ioo s t, z' x ≤ C * Z x ^ 3) :
    8 * ν * (Real.log (1 + Z t) - Real.log (1 + Z s)) ≤
      C * ((A t ^ 2 - Y t ^ 2) - (A s ^ 2 - Y s ^ 2)) := by
  let f := fun x => 8 * ν * Real.log (1 + Z x) - C * (A x ^ 2 - Y x ^ 2)
  let g := fun x => 8 * ν * (z' x / (1 + Z x)) -
    C * (2 * A x * a' x - 2 * Y x * y' x)
  have pos (x) (hx : x ∈ Icc s t) : 0 < 1 + Z x := by linarith [hz x hx]
  have hf : ContinuousOn f (Icc s t) :=
    (continuousOn_const.mul ((continuousOn_const.add hZ).log
      (fun x hx => (pos x hx).ne'))).sub
      (continuousOn_const.mul ((hA.pow 2).sub (hY.pow 2)))
  have df (x) (hx : x ∈ Ioo s t) : HasDerivAt f (g x) x := by
    have d := (((hd x hx).const_add 1).log (pos x (Ioo_subset_Icc_self hx)).ne').const_mul (8 * ν)
    simpa [f, g] using! d.sub ((((ha x hx).pow 2).sub ((hy x hx).pow 2)).const_mul C)
  rcases hst.eq_or_lt with h | h
  · simp [h]
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope f g h hf df
  obtain ⟨p,q,r⟩ := hbudget x hx
  have bound : 8*ν * Z x ^ 2 ≤ 2 * A x * a' x - 2 * Y x * y' x := by
    linarith only [mul_le_mul_of_nonneg_left (hheat x hx) p,
      mul_le_mul_of_nonneg_left (hinterp x hx) hn.le, mul_le_mul_of_nonneg_right q r]
  have hl : z' x / (1 + Z x) ≤ C * Z x ^ 2 := by
    apply (div_le_iff₀ (pos x (Ioo_subset_Icc_self hx))).mpr
    linarith only [hrate x hx, mul_nonneg hc (sq_nonneg (Z x))]
  have neg : g x ≤ 0 := by
    unfold g
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 8 * ν by positivity),
      mul_le_mul_of_nonneg_left bound hc]
  rw [e] at neg
  have he : f t - f s ≤ 0 := by
    simpa using (div_le_iff₀ (sub_pos.mpr h)).mp neg
  unfold f at he
  linarith only [he]

local notation "PSL" => Navier.Construction.ProblemStatement.spatialLaplacian
local notation "PTD" => Navier.Construction.ProblemStatement.temporalDerivative
local notation "PSD" => Navier.Construction.ProblemStatement.spatialDerivative
local notation "PPG" => Navier.Construction.ProblemStatement.pressureGradient

/-- Mixed Dirichlet pairing in a single physical period cell. -/
def cellDirichlet (v w : ESpace → ESpace) : ℝ :=
  ∑ i : Fin 3, cubeIntegral (fun x => ⟪spatialPartial i v x, spatialPartial i w x⟫_ℝ)

theorem cellDirichlet_symm (v w : ESpace → ESpace) :
    cellDirichlet v w = cellDirichlet w v := by
  unfold cellDirichlet
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg cubeIntegral
  funext x
  exact real_inner_comm _ _

theorem cubeIntegral_laplacian_pair {v w : EVelocityField} {t : ℝ}
    (hv : ContDiff ℝ ∞ (fun x => v (t,x))) (hw : ContDiff ℝ ∞ (fun x => w (t,x)))
    (pv : UnitPeriods (fun x => v (t,x))) (pw : UnitPeriods (fun x => w (t,x))) :
    cubeIntegral (fun x => ⟪v (t,x), PSL w t x⟫_ℝ) =
      -cellDirichlet (fun x => v (t,x)) (fun x => w (t,x)) := by
  simp only [Navier.Construction.ProblemStatement.spatialLaplacian, Navier.Construction.ProblemStatement.spatialDerivative, inner_sum, cellDirichlet]
  rw [cubeIntegral_sum Finset.univ _ (fun i _ =>
    (hv.inner ℝ (spatial_partial_contDiff (spatial_partial_contDiff hw i) i)).continuous),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact cubeIntegral_inner_partial hv (spatial_partial_contDiff hw i) pv
    (spatial_partial_periodic pw i) i

/-- Physical helicity on the fundamental cell. -/
def unitCellHelicity (u : VelocityEvolution) (t : ℝ) : ℝ :=
  cubeIntegral fun x => ⟪euclideanVelocity u (t,x), euclideanVorticity u (t,x)⟫_ℝ

def cellHelicityDissipation (u : VelocityEvolution) (t : ℝ) : ℝ :=
  cellDirichlet (fun x => euclideanVelocity u (t,x)) (fun x => euclideanVorticity u (t,x))

private theorem cellPair_hasDerivAt {v w : EVelocityField} {t : ℝ}
    (hv : ContDiffOn ℝ ∞ v (slab 0 (t+1))) (hw : ContDiffOn ℝ ∞ w (slab 0 (t+1)))
    (ht : 0 < t) :
    HasDerivAt (fun s => cubeIntegral fun x => ⟪v (s,x), w (s,x)⟫_ℝ)
      (cubeIntegral fun x => ⟪PTD v t x, w (t,x)⟫_ℝ + ⟪v (t,x), PTD w t x⟫_ℝ) t := by
  have hF : ContDiffOn ℝ 1 (fun z => ⟪v z, w z⟫_ℝ) (Ioo 0 (t+1) ×ˢ univ) :=
    ((hv.inner ℝ hw).of_le (by simp)).mono (fun _ hz => ⟨⟨hz.1.1.le,hz.1.2.le⟩,hz.2⟩)
  have hi : t ∈ Ioo 0 (t+1) := ⟨ht, by linarith⟩
  have h := hasDerivAt_cubeIntegral_of_contDiffOn isOpen_Ioo hF hi
  have e (x : ESpace) : deriv (fun s => ⟪v (s,x), w (s,x)⟫_ℝ) t =
      ⟪PTD v t x, w (t,x)⟫_ℝ + ⟪v (t,x), PTD w t x⟫_ℝ := by
    have dv := (time_differentiable_at_interior hv hi x).hasDerivAt
    have dw := (time_differentiable_at_interior hw hi x).hasDerivAt
    simpa only [deriv, Navier.Construction.ProblemStatement.temporalDerivative, add_comm]
      using! (dv.inner ℝ dw).deriv
  simp_rw [e] at h
  exact h

/-- Unforced viscous helicity evolution on one periodic cell. Both
transport terms form a total derivative of the mixed density and the
remaining stretching of the velocity is a second periodic flux. -/
theorem unitCellHelicity_hasDerivAt
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (unitCellHelicity u) (-2 * ν * cellHelicityDissipation u t) t := by
  let v := euclideanVelocity u
  let w := euclideanVorticity u
  let q := euclideanPressure p
  let V := fun x => v (t,x)
  let W := fun x => w (t,x)
  have ev := euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth
  have ew := euclideanVelocity_smoothOnNonnegativeTime (vorticity_smoothOnNonnegativeTime hs)
  have hv : ContDiff ℝ ∞ V := eFutureSpatialSlice_contDiff ev ht.le
  have hw : ContDiff ℝ ∞ W := eFutureSpatialSlice_contDiff ew ht.le
  have hq : ContDiff ℝ ∞ (fun x => q (t,x)) :=
    eFuturePressureSlice_contDiff (euclideanPressure_smoothOnNonnegativeTime hs.pressure_smooth) ht.le
  have pv : UnitPeriods V := euclideanVelocity_unitPeriods hs.velocity_periodic ht.le
  have pw : UnitPeriods W := euclideanVelocity_unitPeriods (vorticity_periodic hs.velocity_periodic) ht.le
  have pq := euclideanPressure_unitPeriods hs.pressure_periodic ht.le
  have dv := euclidean_spatialDivergence_zero hs ht.le
  have dw := periodic_vorticity_div u t hv hw
  let f := fun x => ⟪V x,W x⟫_ℝ
  have pf : UnitPeriods f := by
    intro x i
    unfold f
    rw [pv x i, pw x i]
  have hf : ContDiff ℝ ∞ f := hv.inner ℝ hw
  have zeroF := cubeIntegral_fderiv_apply_zero hf hv pf pv dv
  have zeroS := cubeIntegral_transport_energy_zero hv hw pv pw dw
  have zeroP := cubeIntegral_pressure_energy_zero (w := w) (p := q) (t := t) hw hq pw pq dw
  have d := cellPair_hasDerivAt (v := v) (w := w)
    (ev.mono (by intro z hz; exact ⟨hz.1.1, Set.mem_univ _⟩))
    (ew.mono (by intro z hz; exact ⟨hz.1.1, Set.mem_univ _⟩)) ht
  let L := fun x => ⟪V x, PSL w t x⟫_ℝ
  let M := fun x => ⟪W x, PSL v t x⟫_ℝ
  let S := fun x => ⟪V x, fderiv ℝ V x (W x)⟫_ℝ
  let T := fun x => fderiv ℝ f x (V x)
  let P := fun x => ⟪W x, PPG q t x⟫_ℝ
  have e (x : ESpace) : ⟪PTD v t x, W x⟫_ℝ + ⟪V x, PTD w t x⟫_ℝ =
      ν * (L x + M x) + S x - T x - P x := by
    have a : PTD v t x = ν • PSL v t x - PPG q t x - PSD v t x (V x) :=
      eq_sub_of_add_eq (euclidean_momentum_equation hs ht x)
    have b : PTD w t x = PSD v t x (W x) + ν • PSL w t x - PSD w t x (V x) :=
      eq_sub_of_add_eq (euclidean_vorticity_transport hs ht x)
    unfold L M S T P f
    rw [a, b, Navier.Construction.PeriodicUniqueness.fderiv_inner hv hw]
    simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (W x) (PSL v t x), real_inner_comm (W x) (PPG q t x)]
    unfold Navier.Construction.ProblemStatement.spatialDerivative V W
    ring
  have cl : Continuous L := (hv.inner ℝ (spatialLaplacian_contDiff hw)).continuous
  have cm : Continuous M := (hw.inner ℝ (spatialLaplacian_contDiff hv)).continuous
  have cs : Continuous S := hv.continuous.inner ((hv.continuous_fderiv (by simp)).clm_apply hw.continuous)
  have ct : Continuous T := (hf.continuous_fderiv (by simp)).clm_apply hv.continuous
  have cp : Continuous P := (hw.inner ℝ (pressureGradient_contDiff hq)).continuous
  have cn : Continuous (fun x => ν * (L x + M x)) := continuous_const.mul (cl.add cm)
  have ca : Continuous (fun x => ν * (L x + M x) + S x) := cn.add cs
  have cb : Continuous (fun x => ν * (L x + M x) + S x - T x) := ca.sub ct
  have l : cubeIntegral L = -cellDirichlet V W :=
    cubeIntegral_laplacian_pair (v := v) (w := w) (t := t) hv hw pv pw
  have m : cubeIntegral M = -cellDirichlet W V :=
    cubeIntegral_laplacian_pair (v := w) (w := v) (t := t) hw hv pw pv
  change cubeIntegral S = 0 at zeroS
  change cubeIntegral T = 0 at zeroF
  change cubeIntegral P = 0 at zeroP
  change HasDerivAt (unitCellHelicity u) (cubeIntegral fun x =>
    ⟪PTD v t x, W x⟫_ℝ + ⟪V x, PTD w t x⟫_ℝ) t at d
  simp_rw [e] at d
  rw [cubeIntegral_sub cb cp, cubeIntegral_sub ca ct, cubeIntegral_add cn cs,
    cubeIntegral_const_mul, cubeIntegral_add cl cm, l, m, cellDirichlet_symm W V,
    zeroS, zeroF, zeroP] at d
  change HasDerivAt (unitCellHelicity u) (-2 * ν * cellDirichlet V W) t
  convert d using 1
  ring

private theorem div_partial_zero {v : ESpace → ESpace} (hv : ContDiff ℝ ∞ v)
    (hd : ∀ x, (∑ j : Fin 3, spatialPartial j v x j) = 0) (i : Fin 3) (x : ESpace) :
    (∑ j : Fin 3, spatialPartial j (spatialPartial i v) x j) = 0 := by
  let g := fun j : Fin 3 => spatialPartial j (fun y => v y j)
  have hg (j : Fin 3) : ContDiff ℝ ∞ (g j) :=
    spatial_partial_contDiff (component_contDiff hv j) j
  have z : (fun y => ∑ j : Fin 3, g j y) = fun _ => (0 : ℝ) := by
    funext y
    simpa only [g, spatialPartial, fderiv_component hv] using hd y
  have eq (j : Fin 3) : spatialPartial j (spatialPartial i v) x j =
      spatialPartial i (g j) x := by
    unfold g
    rw [partial_swap (component_contDiff hv j) i j]
    have e : spatialPartial i (fun y => v y j) = fun y => spatialPartial i v y j := by
      funext y
      exact fderiv_component hv j y _
    rw [e]
    exact (fderiv_component (spatial_partial_contDiff hv i) j x
      (Navier.Construction.ProblemStatement.coordinateVector j)).symm
  simp_rw [eq]
  have d := congrArg (fun f : ESpace → ℝ => spatialPartial i f x) z
  dsimp only [spatialPartial] at d ⊢
  rw [fderiv_fun_sum (fun j _ => (hg j).differentiable (by simp) x),
    _root_.sum_apply] at d
  simpa using d

/-- On a periodic solenoidal slice the Dirichlet norm is the squared
curl norm. This uses no spectral representation. -/
theorem unitCellDissipation_eq_twice_enstrophy (u : VelocityEvolution) (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hp : UnitPeriods (fun x => euclideanVelocity u (t,x)))
    (hd : ∀ x, (∑ j : Fin 3, spatialPartial j (fun y => euclideanVelocity u (t,y)) x j) = 0) :
    unitCellDissipation u t = 2 * unitCellEnstrophy u t := by
  let v := fun y => euclideanVelocity u (t,y)
  let f := fun i : Fin 3 => fun y => v y i
  let T := fun (i : Fin 3) (x : ESpace) => fderiv ℝ (f i) x (spatialPartial i v x)
  have zero (i : Fin 3) : cubeIntegral (T i) = 0 :=
    cubeIntegral_fderiv_apply_zero (component_contDiff hu i) (spatial_partial_contDiff hu i)
      (component_periodic hp i) (spatial_partial_periodic hp i) (div_partial_zero hu hd i)
  have ct (i : Fin 3) : Continuous (T i) :=
    ((component_contDiff hu i).continuous_fderiv (by simp)).clm_apply
      (spatial_partial_contDiff hu i).continuous
  let N := fun (i : Fin 3) (x : ESpace) => ‖spatialPartial i v x‖^2
  have cn (i : Fin 3) : Continuous (N i) := (spatial_partial_contDiff hu i).continuous.norm.pow 2
  have e (x : ESpace) : ‖euclideanVorticity u (t,x)‖^2 =
      (∑ i, N i x) - ∑ i, T i x := by
    let A := velocityGrad (u t) (toNative x)
    have a (i j : Fin 3) : A i j = spatialPartial j v x i := by
      rw [show A i j = _ from (slice_gradient u t hu).2 x i j]
      exact fderiv_component hu i x _
    have z : euclideanVorticity u (t,x) = EuclideanPDETransport.toEuclidean (vorticityVec A) := by
      unfold A
      rw [vorticityVec_velocityGrad_evolution]
      rfl
    have q (i : Fin 3) : T i x = ∑ j : Fin 3, spatialPartial i v x j * spatialPartial j v x i := by
      unfold T f
      rw [fderiv_apply_eq_sum]
      have hv : ContDiff ℝ ∞ v := hu
      simp only [fderiv_component hv, spatialPartial]
    rw [z]
    simp only [q, N, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    change (∑ i, (vorticityVec A i)^2) = _
    simp [vorticityVec, Fin.sum_univ_three, a]
    ring
  have e2 : 2 * unitCellEnstrophy u t = cubeIntegral (fun x => ‖euclideanVorticity u (t,x)‖^2) := by
    simp [unitCellEnstrophy, energy]
  rw [e2]
  simp_rw [e]
  rw [cubeIntegral_sub (continuous_finsetSum _ fun i _ => cn i)
    (continuous_finsetSum _ fun i _ => ct i), cubeIntegral_sum _ N (fun i _ => cn i),
    cubeIntegral_sum _ T (fun i _ => ct i)]
  simp only [zero, Finset.sum_const_zero, sub_zero]
  rfl

/-- The previously abstract projected balance, now with all three rates
derived from the periodic momentum equation. K is twice kinetic energy. -/
theorem unitCellProjectedEnstrophy_hasDerivAt
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 < t)
    (hk : 0 < unitCellKineticEnergy u t) :
    let K := fun s => 2 * unitCellKineticEnergy u s
    let c := unitCellHelicity u t / K t
    HasDerivAt (fun s => unitCellEnstrophy u s - unitCellHelicity u s ^ 2 / (2 * K s))
      (unitCellVortexStretching u t - ν * (unitCellVorticityDissipation u t -
         2*c * cellHelicityDissipation u t + c^2 * (2*unitCellEnstrophy u t))) t := by
  have h := (unitCellKineticEnergy_hasDerivAt hs ht).const_mul 2
  rw [unitCellDissipation_eq_twice_enstrophy u t
    (eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth) ht.le)
    (euclideanVelocity_unitPeriods hs.velocity_periodic ht.le)
    (euclidean_spatialDivergence_zero hs ht.le)] at h
  rw [show 2 * (-ν * (2 * unitCellEnstrophy u t)) = -4*ν*unitCellEnstrophy u t by ring] at h
  exact projected_enstrophy_derivative (mul_pos (by norm_num) hk) h
    (unitCellHelicity_hasDerivAt hs ht) (unitCellEnstrophy_hasDerivAt hs ht)

/-- Exact energy cost of cumulative enstrophy, including terminal energy. -/
theorem unitCellEnstrophy_integral_identity
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {T : ℝ} (ht : 0 ≤ T) :
    unitCellKineticEnergy u T + 2 * ν * (∫ t in (0:ℝ)..T, unitCellEnstrophy u t) =
      unitCellKineticEnergy u 0 := by
  have h := unitCell_energy_dissipation_identity hs ht
  have e : (∫ t in (0:ℝ)..T, unitCellDissipation u t) =
      ∫ t in (0:ℝ)..T, 2 * unitCellEnstrophy u t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro t h
    exact unitCellDissipation_eq_twice_enstrophy u t
      (eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth) h.1)
      (euclideanVelocity_unitPeriods hs.velocity_periodic h.1)
      (euclidean_spatialDivergence_zero hs h.1)
  rw [e, intervalIntegral.integral_const_mul] at h
  linarith only [h]

/-- Uniform cumulative enstrophy from the actual initial energy. -/
theorem unitCellEnstrophy_integral_le
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    {T : ℝ} (ht : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, unitCellEnstrophy u t) ≤ unitCellKineticEnergy u 0 / (2*ν) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [unitCellEnstrophy_integral_identity hs ht, unitCellKineticEnergy_nonneg u T]

/-- Arbitrary-size energy-law estimate on a local interval. The squared
enstrophy above the moving threshold L E is the only uncontrolled term.
The correction min(Z,L E)² costs nothing extra. -/
theorem cumulative_enstrophy_excess {E Z : ℝ → ℝ} {s t ν L : ℝ}
    (hst : s ≤ t) (hn : 0 < ν) (hZpos : ∀ r ∈ Icc s t, 0 ≤ Z r)
    (hE : ContinuousOn E (Icc s t)) (hZ : ContinuousOn Z (Icc s t))
    (hd : ∀ r ∈ Ioo s t, HasDerivAt E (-ν * (2 * Z r)) r) :
    2 * ν * (∫ r in s..t, Z r ^ 2 + min (Z r) (L * E r) ^ 2 -
      max (Z r - L * E r) 0 ^ 2) ≤ L * (E s ^ 2 - E t ^ 2) := by
  rw [← intervalIntegral.integral_const_mul,
    show L * (E s ^ 2 - E t ^ 2) = -L * E t ^ 2 - -L * E s ^ 2 by ring]
  have hc : ContinuousOn (fun r => L * E r) (Icc s t) := continuousOn_const.mul hE
  apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hst
    ((continuousOn_const (c := -L)).mul (hE.pow 2))
    (g' := fun r => -L * (2 * E r * (-ν * (2 * Z r))))
  · intro r hr
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using! (((hd r hr).pow 2).const_mul (-L)).hasDerivWithinAt
  · exact (continuousOn_const.mul (((hZ.pow 2).add ((hZ.inf hc).pow 2)).sub
      (((hZ.sub hc).sup continuousOn_const).pow 2))).integrableOn_Icc
  · intro r hr
    rcases le_total (Z r) (L * E r) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      have hz : 0 ≤ Z r := by exact hZpos r (Ioo_subset_Icc_self hr)
      linarith only [mul_nonneg (mul_nonneg hn.le hz) (sub_nonneg.mpr h)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      exact le_of_eq (by ring)

/-- Application on any nonnegative time window of a classical periodic flow. -/
theorem unitCellEnstrophy_excess_bound
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    {s t : ℝ} (hs₀ : 0 ≤ s) (hst : s ≤ t) (L : ℝ) :
    let E := unitCellKineticEnergy u
    let Z := unitCellEnstrophy u
    2 * ν * (∫ r in s..t, Z r ^ 2 + min (Z r) (L * E r) ^ 2 -
      max (Z r - L * E r) 0 ^ 2) ≤ L * (E s ^ 2 - E t ^ 2) := by
  intro E Z
  have hv := euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth
  have hslab : ContDiffOn ℝ ∞ (euclideanVelocity u) (slab s t) :=
    hv.mono (by intro z hz; exact ⟨hs₀.trans hz.1.1, Set.mem_univ _⟩)
  have hzero : ContDiffOn ℝ ∞ (0 : EVelocityField) (slab s t) := contDiffOn_const
  have hE : ContinuousOn E (Icc s t) :=
    (energy_continuousOn hslab hzero).const_mul (1 / 2 : ℝ)
  have heq (r : ℝ) (hr : 0 ≤ r) : unitCellDissipation u r = 2 * Z r :=
    unitCellDissipation_eq_twice_enstrophy u r (eFutureSpatialSlice_contDiff hv hr)
      (euclideanVelocity_unitPeriods hs.velocity_periodic hr)
      (euclidean_spatialDivergence_zero hs hr)
  have hZ : ContinuousOn Z (Icc s t) := by
    apply (((unitCellDissipation_continuousOn hs t).mono
      (Icc_subset_Icc_left hs₀)).div_const 2).congr
    intro r hr
    simp only [heq r (hs₀.trans hr.1)]
    ring
  apply cumulative_enstrophy_excess hst hn (fun r _ => unitCellEnstrophy_nonneg u r) hE hZ
  intro r hr
  have hd := unitCellKineticEnergy_hasDerivAt hs (hs₀.trans_lt hr.1)
  rw [heq r (hs₀.trans hr.1.le)] at hd
  exact hd

open Filter

/-- The exact square discarded by the half-order heat inequality.
With σ = ν the residual inside the norm is the mode time derivative. -/
def heatRemainder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ l : ℝ) (u f : E) : ℝ := l⁻¹ * ‖f - (σ * l^2) • u‖^2

theorem mode_heat_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν δ l : ℝ) (u f : E) :
    (2 * ν - δ) * (2 * l * ⟪f - (ν * l^2) • u, u⟫_ℝ + δ * (l^3 * ‖u‖^2)) =
      l⁻¹ * ‖f‖^2 - heatRemainder (2 * ν - δ) l u f := by
  by_cases hl : l = 0
  · simp [hl, heatRemainder]
  unfold heatRemainder
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow (|(2 * ν - δ) * l ^ 2|), sq_abs, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- The square left by testing one Fourier equation with its half-order weight.
The case of zero frequency contributes zero to every tested term. -/
private theorem fractional_mode_test {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν δ l : ℝ} (hσ : 0 < 2 * ν - δ) (hl : 0 ≤ l) (u f : E) :
    2 * l * ⟪f - (ν * l^2) • u, u⟫_ℝ + δ * (l^3 * ‖u‖^2) ≤
      (l⁻¹ * ‖f‖^2) / (2 * ν - δ) := by
  rw [le_div_iff₀ hσ, mul_comm, mode_heat_identity]
  exact sub_le_self _ (mul_nonneg (inv_nonneg.mpr hl) (sq_nonneg _))

/-- Testing each forced Fourier equation with frequency times its velocity
coefficient gives the half-order energy inequality on any finite mode set. -/
theorem hasDerivAt_finite_fractional_heat {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Finset ι) (l : ι → ℝ) (hl : ∀ k ∈ S, 0 ≤ l k)
    (u f : ℝ → ι → E) {ν t : ℝ} (hν : 0 < ν)
    (heq : ∀ k ∈ S, HasDerivAt (fun s => u s k)
      (f t k - (ν * l k^2) • u t k) t) :
    let rate := ∑ k ∈ S, 2 * l k * ⟪f t k - (ν * l k^2) • u t k, u t k⟫_ℝ
    HasDerivAt (fun s => ∑ k ∈ S, l k * ‖u s k‖^2) rate t ∧
      rate + ν * (∑ k ∈ S, l k^3 * ‖u t k‖^2) ≤
        (∑ k ∈ S, (l k)⁻¹ * ‖f t k‖^2) / ν := by
  dsimp only
  constructor
  · apply HasDerivAt.fun_sum
    intro k hk
    convert ((heq k hk).norm_sq).const_mul (l k) using 1
    rw [real_inner_comm]
    ring
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_le_sum
    intro k hk
    simpa only [show 2 * ν - ν = ν by ring] using
      fractional_mode_test (ν := ν) (δ := ν) (by linarith) (hl k hk) (u t k) (f t k)

/-- Exact interpolation constant for the half, first, and three-halves
homogeneous Fourier energies. A single frequency attains equality. -/
theorem finite_fractional_interpolation {ι E : Type*} [NormedAddCommGroup E]
    (S : Finset ι) (l : ι → ℝ) (hl : ∀ k ∈ S, 0 ≤ l k) (u : ι → E) :
    (∑ k ∈ S, l k^2 * ‖u k‖^2)^2 ≤
      (∑ k ∈ S, l k * ‖u k‖^2) * (∑ k ∈ S, l k^3 * ‖u k‖^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun k => Real.sqrt (l k) * ‖u k‖) (fun k => Real.sqrt (l k) * l k * ‖u k‖)
  have h₁ (k : ι) (hk : k ∈ S) :
      (Real.sqrt (l k) * ‖u k‖) * (Real.sqrt (l k) * l k * ‖u k‖) =
        l k^2 * ‖u k‖^2 := by
    calc
      _ = (Real.sqrt (l k))^2 * l k * ‖u k‖^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (hl k hk)]; ring
  have h₂ (k : ι) (hk : k ∈ S) :
      (Real.sqrt (l k) * ‖u k‖)^2 = l k * ‖u k‖^2 := by
    rw [mul_pow, Real.sq_sqrt (hl k hk)]
  have h₃ (k : ι) (hk : k ∈ S) :
      (Real.sqrt (l k) * l k * ‖u k‖)^2 = l k^3 * ‖u k‖^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (hl k hk)]
    ring
  rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, Finset.sum_congr rfl h₃] at h
  exact h

/-- Countable Fourier interpolation obtained by exhausting the same finite
mode sets for all three energies. -/
theorem fractional_fourier_interpolation {ι E : Type*} [NormedAddCommGroup E]
    (l : ι → ℝ) (hl : ∀ k, 0 ≤ l k) (u : ι → E)
    (hs : ∀ p : ℕ, p ∈ ({1, 2, 3} : Finset ℕ) →
      Summable fun k => l k^p * ‖u k‖^2) :
    (∑' k, l k^2 * ‖u k‖^2)^2 ≤
      (∑' k, l k * ‖u k‖^2) * (∑' k, l k^3 * ‖u k‖^2) := by
  have h1 := (hs 1 (by decide)).hasSum
  have h2 := (hs 2 (by decide)).hasSum
  have h3 := (hs 3 (by decide)).hasSum
  simp only [pow_one] at h1
  exact le_of_tendsto_of_tendsto (h2.pow 2) (Filter.Tendsto.mul h1 h3)
    (Filter.Eventually.of_forall (fun S => finite_fractional_interpolation S l
      (fun k _ => hl k) u))

/-- Differentiate the actual Fourier energy series on an open time window.
A summable bound on the individual test derivatives justifies the exchange.
The other summability hypotheses make the viscous and force budgets genuine. -/
theorem hasDerivAt_fractional_heat {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (l : ι → ℝ) (hl : ∀ k, 0 ≤ l k)
    (u f : ℝ → ι → E) {ν δ a b t : ℝ} (hσ : 0 < 2 * ν - δ) (ht : t ∈ Ioo a b)
    (heq : ∀ s ∈ Ioo a b, ∀ k, HasDerivAt (fun r => u r k)
      (f s k - (ν * l k^2) • u s k) s)
    (hs : Summable fun k => l k * ‖u t k‖^2)
    (hd : Summable fun k => l k^3 * ‖u t k‖^2)
    (hf : Summable fun k => (l k)⁻¹ * ‖f t k‖^2)
    {M : ι → ℝ} (hM : Summable M)
    (hbound : ∀ k, ∀ s ∈ Ioo a b,
      ‖2 * l k * ⟪f s k - (ν * l k^2) • u s k, u s k⟫_ℝ‖ ≤ M k) :
    let rate := ∑' k, 2 * l k * ⟪f t k - (ν * l k^2) • u t k, u t k⟫_ℝ
    HasDerivAt (fun s => ∑' k, l k * ‖u s k‖^2) rate t ∧
      rate + δ * (∑' k, l k^3 * ‖u t k‖^2) ≤
        (∑' k, (l k)⁻¹ * ‖f t k‖^2) / (2 * ν - δ) := by
  let g := fun k s => 2 * l k * ⟪f s k - (ν * l k^2) • u s k, u s k⟫_ℝ
  change HasDerivAt (fun s => ∑' k, l k * ‖u s k‖^2) (∑' k, g k t) t ∧ _
  constructor
  · apply hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioo isPreconnected_Ioo
    · intro k s h
      dsimp [g]
      convert ((heq s h k).norm_sq).const_mul (l k) using 1
      rw [real_inner_comm]
      ring
    · exact hbound
    · exact ht
    · exact hs
    · exact ht
  · have hg := hM.of_norm_bounded (fun k => hbound k t ht)
    rw [← tsum_mul_left, ← hg.tsum_add (hd.mul_left δ), ← tsum_div_const]
    exact (hg.add (hd.mul_left δ)).tsum_le_tsum
      (fun k => fractional_mode_test (ν := ν) (δ := δ) hσ (hl k) (u t k) (f t k)) (hf.div_const (2 * ν - δ))

/-- Squared homogeneous Fourier energy. The exponent is twice the Sobolev
order, so the three energies used below have exponents one, two, and three. -/
def fractionalFourierEnergy {ι E : Type*} [NormedAddCommGroup E]
    (l : ι → ℝ) (u : ℝ → ι → E) (p : ℕ) (s : ℝ) : ℝ :=
  ∑' k, l k^p * ‖u s k‖^2

/-- Transfer cumulative and logarithmic control to forced Fourier
coefficients on a closed time slab. The physical enstrophy identification
and the cubic enstrophy estimate enter as explicit hypotheses. The
half-order differential inequality and the interpolation estimate follow
from the actual mode equations and their summable derivative bounds.
Any dissipation reserve 0 < δ < 2ν is allowed. Choosing δ = ν gives
the symmetric split. Only the logarithmic conclusion uses cubic growth. -/
theorem fractional_fourier_cumulative_bound {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (l : ι → ℝ) (hl : ∀ k, 0 ≤ l k)
    (u f : ℝ → ι → E) {ν δ s t : ℝ} (hδ : 0 < δ) (hσ : 0 < 2 * ν - δ) (hst : s ≤ t)
    (Z A a' : ℝ → ℝ)
    (hA : ContinuousOn A (Icc s t)) (hZ : ContinuousOn Z (Icc s t))
    (hY : ContinuousOn (fractionalFourierEnergy l u 1) (Icc s t))
    (hstart : fractionalFourierEnergy l u 1 s ≤ A s)
    (hphysical : ∀ τ ∈ Ioo s t, fractionalFourierEnergy l u 2 τ = 2 * Z τ)
    (ha : ∀ τ ∈ Ioo s t, HasDerivAt A (a' τ) τ)
    (heq : ∀ τ ∈ Ioo s t, ∀ k, HasDerivAt (fun r => u r k)
      (f τ k - (ν * l k^2) • u τ k) τ)
    (hsum : ∀ τ ∈ Ioo s t, ∀ p : ℕ, p ∈ ({1, 2, 3} : Finset ℕ) →
      Summable fun k => l k^p * ‖u τ k‖^2)
    (hf : ∀ τ ∈ Ioo s t, Summable fun k => (l k)⁻¹ * ‖f τ k‖^2)
    (hforce : ∀ τ ∈ Ioo s t, (∑' k, (l k)⁻¹ * ‖f τ k‖^2) / (2 * ν - δ) ≤ a' τ)
    {M : ι → ℝ} (hM : Summable M)
    (hbound : ∀ k, ∀ τ ∈ Ioo s t,
      ‖2 * l k * ⟪f τ k - (ν * l k^2) • u τ k, u τ k⟫_ℝ‖ ≤ M k) :
    8 * δ * (∫ τ in s..t, Z τ ^ 2) ≤
      (A t ^ 2 - fractionalFourierEnergy l u 1 t ^ 2) -
      (A s ^ 2 - fractionalFourierEnergy l u 1 s ^ 2) ∧
    ∀ (C : ℝ) (z' : ℝ → ℝ), 0 ≤ C → (∀ τ ∈ Icc s t, 0 ≤ Z τ) →
    (∀ τ ∈ Ioo s t, HasDerivAt Z (z' τ) τ) →
    (∀ τ ∈ Ioo s t, z' τ ≤ C * Z τ ^ 3) →
    8 * δ * (Real.log (1 + Z t) - Real.log (1 + Z s)) ≤
      C * ((A t ^ 2 - fractionalFourierEnergy l u 1 t ^ 2) -
        (A s ^ 2 - fractionalFourierEnergy l u 1 s ^ 2)) := by
  let Y := fractionalFourierEnergy l u 1
  let X := fractionalFourierEnergy l u 3
  let y' := fun τ => ∑' k, 2 * l k * ⟪f τ k - (ν * l k^2) • u τ k, u τ k⟫_ℝ
  have Y₀ (τ : ℝ) : 0 ≤ Y τ := tsum_nonneg fun k => mul_nonneg (by positivity [hl k]) (sq_nonneg _)
  have X₀ (τ : ℝ) : 0 ≤ X τ := tsum_nonneg fun k => mul_nonneg (by positivity [hl k]) (sq_nonneg _)
  have ha₀ (τ : ℝ) (hτ : τ ∈ Ioo s t) : 0 ≤ a' τ :=
    (div_nonneg (tsum_nonneg (fun k => mul_nonneg (inv_nonneg.mpr (hl k)) (sq_nonneg _)))
      hσ.le).trans (hforce τ hτ)
  have hmode (τ : ℝ) (hτ : τ ∈ Ioo s t) :
      HasDerivAt Y (y' τ) τ ∧ y' τ + δ * X τ ≤ a' τ := by
    obtain ⟨hderiv, hheat⟩ := hasDerivAt_fractional_heat (ν := ν) (δ := δ) l hl u f hσ hτ heq
      (by simpa only [pow_one] using hsum τ hτ 1 (by decide)) (hsum τ hτ 3 (by decide))
      (hf τ hτ) hM hbound
    refine ⟨?_, hheat.trans (hforce τ hτ)⟩
    unfold Y fractionalFourierEnergy y'
    simp only [pow_one]
    exact hderiv
  have hmono : MonotoneOn (fun τ => A τ - Y τ) (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t) (hA.sub hY)
      (f' := fun τ => a' τ - y' τ) ?_ ?_
    · rw [interior_Icc]
      exact fun τ hτ => ((ha τ hτ).sub (hmode τ hτ).1).hasDerivWithinAt
    · rw [interior_Icc]
      intro τ hτ
      linarith only [(hmode τ hτ).2, mul_nonneg hδ.le (X₀ τ)]
  have hfit (τ : ℝ) (hτ : τ ∈ Ioo s t) : 0 ≤ Y τ ∧ Y τ ≤ A τ ∧ 0 ≤ a' τ := by
    have h := hmono (left_mem_Icc.mpr hst) (Ioo_subset_Icc_self hτ) hτ.1.le
    dsimp only at h
    exact ⟨Y₀ τ, by linarith only [h, hstart], ha₀ τ hτ⟩
  have interp (τ : ℝ) (hτ : τ ∈ Ioo s t) : 4 * Z τ ^ 2 ≤ Y τ * X τ := by
    have h := fractional_fourier_interpolation l hl (u τ) (hsum τ hτ)
    have hi : (fractionalFourierEnergy l u 2 τ)^2 ≤ Y τ * X τ := by
      unfold Y X fractionalFourierEnergy
      simp only [pow_one]
      exact h
    rw [hphysical τ hτ] at hi
    linarith only [hi]
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hst
      ((hA.pow 2).sub (hY.pow 2))
      (g' := fun τ => 2 * A τ * a' τ - 2 * Y τ * y' τ)
    · intro τ hτ
      simpa [Y] using! (((ha τ hτ).pow 2).sub ((hmode τ hτ).1.pow 2)).hasDerivWithinAt
    · exact (continuousOn_const.mul (hZ.pow 2)).integrableOn_Icc
    · intro τ hτ
      obtain ⟨p, q, r⟩ := hfit τ hτ
      linarith only [mul_le_mul_of_nonneg_left (hmode τ hτ).2 p,
        mul_le_mul_of_nonneg_left (interp τ hτ) hδ.le, mul_le_mul_of_nonneg_right q r]
  · intro C z' hC hz hd hrate
    exact fractional_budget_log_bound hδ hC hst hA hY hZ hz ha
      (fun τ hτ => (hmode τ hτ).1) hd hfit (fun τ hτ => (hmode τ hτ).2) interp hrate

open UnitAddTorus

/-- Fourier coefficients from the actual unit cell, using its half-open
coordinates to represent the unit torus. -/
def unitCellFourierCoeff (f : ESpace → ℂ) (k : Fin 3 → ℤ) : ℂ :=
  mFourierCoeff (fun x : UnitAddTorus (Fin 3) =>
    f (toSpace ((measurableEquivPiIoc (0 : Fin 3 → ℝ) x).1))) k

/-- Parseval on the physical integration carrier, with no boundary mass.
This applies directly to each component of the periodic vorticity. -/
theorem unitCellFourierCoeff_parseval (f : ESpace → ℂ) (hf : Continuous f) :
    HasSum (fun k : Fin 3 → ℤ => ‖unitCellFourierCoeff f k‖^2)
      (cubeIntegral (fun x => ‖f x‖^2)) := by
  let e := measurableEquivPiIoc (0 : Fin 3 → ℝ)
  let g := fun x : UnitAddTorus (Fin 3) => f (toSpace (e x).1)
  have hg : Measurable g := hf.measurable.comp (toSpace.continuous.measurable.comp
    (measurable_subtype_coe.comp e.measurable))
  have hc (x : UnitAddTorus (Fin 3)) : (e x).1 ∈ cube := by
    constructor <;> intro i
    · exact ((e x).2 i).1.le
    · simpa only [Pi.zero_apply, Pi.one_apply, zero_add] using ((e x).2 i).2
  have hcompact : IsCompact cube := isCompact_Icc
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    (hf.comp toSpace.continuous).continuousOn
  let μ : Measure (UnitAddTorus (Fin 3)) :=
    Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
  have hLp : MemLp g 2 μ :=
    MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x => hC _ (hc x))
  let G := hLp.toLp g
  have hcoeff (k : Fin 3 → ℤ) : mFourierCoeff G k = unitCellFourierCoeff f k := by
    unfold mFourierCoeff unitCellFourierCoeff
    exact integral_congr_ae ((ae_eq_rfl).smul hLp.coeFn_toLp)
  have hG : (∫ x, ‖G x‖^2 ∂μ) = ∫ x, ‖g x‖^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp] with x hx
    rw [hx]
  have hphysical : (∫ x, ‖g x‖^2 ∂μ) = cubeIntegral (fun x => ‖f x‖^2) := by
    have eq : (∫ x, ‖g x‖^2 ∂μ) =
        ∫ x : Fin 3 → ℝ in {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1},
          ‖g (fun i => (x i : UnitAddCircle))‖^2 := by
      simpa only [Pi.zero_apply, zero_add] using!
        (integral_preimage (fun x => ‖g x‖^2) (0 : Fin 3 → ℝ))
    rw [eq]
    unfold cubeIntegral cubeMeasure
    have hb : {x : Fin 3 → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} =ᵐ[volume] cube := by
      simpa only [Pi.zero_apply, Pi.one_apply, cube, Set.pi, mem_univ,
        forall_true_left] using!
        (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ))
          (f := 0) (g := 1))
    rw [← setIntegral_congr_set hb]
    apply setIntegral_congr_fun
    · exact MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
    intro x hx
    have he : (e (fun i => (x i : UnitAddCircle))).1 = x := by
      funext i
      exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (by simpa only [Pi.zero_apply, zero_add] using hx i))
    simp only [g, he]
  rw [← hphysical, ← hG]
  have h := hasSum_sq_mFourierCoeff G
  simpa only [hcoeff] using! h

section FourierDifferentiation

open Navier.Construction.ProblemStatement

/-- Linear phase for the conjugate Fourier character in the coefficient integral. -/
def unitCellFourierPhase (k : Fin 3 → ℤ) : ESpace →L[ℝ] ℂ :=
  ∑ j : Fin 3, (-2 * Real.pi * Complex.I * (k j : ℂ)) •
    (Complex.ofRealCLM.comp (EuclideanSpace.proj j))

private theorem unitCellFourierPhase_direction (k : Fin 3 → ℤ) (i : Fin 3) :
    unitCellFourierPhase k (coordinateVector i) = -2 * Real.pi * Complex.I * (k i : ℂ) := by
  classical
  simp only [unitCellFourierPhase, sum_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply]
  rw [Finset.sum_eq_single i]
  · simp [coordinateVector]
  · intro j _ hji
    simp [coordinateVector, hji]
  · simp

private theorem unitCellFourierPhase_character (k : Fin 3 → ℤ) (x : ESpace) :
    mFourier (-k) (fun i => (x i : UnitAddCircle)) =
      Complex.exp (unitCellFourierPhase k x) := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply,
    Complex.ofReal_one, div_one, Int.cast_neg, unitCellFourierPhase,
    sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => congrArg Complex.exp ?_
  change _ = -2 * Real.pi * Complex.I * (k i : ℂ) * (x i : ℂ)
  ring

theorem unitCellFourierCoeff_eq_cubeIntegral (f : ESpace → ℂ) (k : Fin 3 → ℤ) :
    unitCellFourierCoeff f k =
      cubeIntegral (fun x => Complex.exp (unitCellFourierPhase k x) * f x) := by
  let e := measurableEquivPiIoc (0 : Fin 3 → ℝ)
  let g := fun x : UnitAddTorus (Fin 3) => f (toSpace (e x).1)
  change mFourierCoeff g k = _
  rw [mFourierCoeff_eq_integral g k (0 : Fin 3 → ℝ)]
  simp only [Pi.zero_apply, zero_add]
  unfold cubeIntegral cubeMeasure
  have hb : {x : Fin 3 → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} =ᵐ[volume] cube := by
    simpa only [Pi.zero_apply, Pi.one_apply, cube, Set.pi, mem_univ,
      forall_true_left] using!
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ))
        (f := 0) (g := 1))
  rw [← setIntegral_congr_set hb]
  apply setIntegral_congr_fun
  · exact MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  intro x hx
  have he : (e (fun i => (x i : UnitAddCircle))).1 = x := by
    funext i
    exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq
      (by simpa only [Pi.zero_apply, zero_add] using hx i))
  simp only [g, he, smul_eq_mul, ← unitCellFourierPhase_character, toSpace_apply]

/-- Linearity of the physical coefficient for continuous fields on the cell. -/
theorem unitCellFourierCoeff_add {f g : ESpace → ℂ} (hf : Continuous f)
    (hg : Continuous g) (k : Fin 3 → ℤ) :
    unitCellFourierCoeff (fun x => f x + g x) k =
      unitCellFourierCoeff f k + unitCellFourierCoeff g k := by
  simp only [unitCellFourierCoeff_eq_cubeIntegral, cubeIntegral, mul_add]
  have hc : Continuous (fun x => Complex.exp (unitCellFourierPhase k x)) :=
    Complex.continuous_exp.comp (unitCellFourierPhase k).continuous
  exact integral_add (integrable_cube (hc.mul hf)) (integrable_cube (hc.mul hg))

theorem unitCellFourierCoeff_sub {f g : ESpace → ℂ} (hf : Continuous f)
    (hg : Continuous g) (k : Fin 3 → ℤ) :
    unitCellFourierCoeff (fun x => f x - g x) k =
      unitCellFourierCoeff f k - unitCellFourierCoeff g k := by
  simp only [unitCellFourierCoeff_eq_cubeIntegral, cubeIntegral, mul_sub]
  have hc : Continuous (fun x => Complex.exp (unitCellFourierPhase k x)) :=
    Complex.continuous_exp.comp (unitCellFourierPhase k).continuous
  exact integral_sub (integrable_cube (hc.mul hf)) (integrable_cube (hc.mul hg))

theorem unitCellFourierCoeff_const_mul (c : ℂ) (f : ESpace → ℂ) (k : Fin 3 → ℤ) :
    unitCellFourierCoeff (fun x => c * f x) k = c * unitCellFourierCoeff f k := by
  simp only [unitCellFourierCoeff_eq_cubeIntegral, cubeIntegral, mul_left_comm _ c,
    integral_const_mul]

theorem unitCellFourierCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → ESpace → ℂ)
    (hf : ∀ j ∈ s, Continuous (f j)) (k : Fin 3 → ℤ) :
    unitCellFourierCoeff (fun x => ∑ j ∈ s, f j x) k =
      ∑ j ∈ s, unitCellFourierCoeff (f j) k := by
  simp only [unitCellFourierCoeff_eq_cubeIntegral, cubeIntegral, Finset.mul_sum]
  have hc : Continuous (fun x => Complex.exp (unitCellFourierPhase k x)) :=
    Complex.continuous_exp.comp (unitCellFourierPhase k).continuous
  exact integral_finsetSum s (fun j hj => integrable_cube (hc.mul (hf j hj)))

private theorem cubeIntegral_complex_partial_eq_zero {f : ESpace → ℂ}
    (hf : ContDiff ℝ 1 f) (hp : UnitPeriods f) (i : Fin 3) :
    cubeIntegral (spatialPartial i f) = 0 := by
  have h (p : ℂ →L[ℝ] ℝ) : p (cubeIntegral (spatialPartial i f)) = 0 := by
    have hperiod : UnitPeriods (p ∘ f) := fun x j => congrArg p (hp x j)
    have hpartial (x : ESpace) :
        spatialPartial i (p ∘ f) x = p (spatialPartial i f x) := by
      unfold spatialPartial
      rw [((p.hasFDerivAt).comp x ((hf.differentiable (by norm_num) x).hasFDerivAt)).fderiv]
      rfl
    have hz := cubeIntegral_partial_eq_zero (p.contDiff.comp hf) hperiod i
    unfold cubeIntegral at hz ⊢
    simp_rw [hpartial] at hz
    rw [p.integral_comp_comm (integrable_cube (continuous_partial hf i))] at hz
    exact hz
  apply Complex.ext
  · exact h Complex.reCLM
  · exact h Complex.imCLM

/-- The physical unit-cell coefficient differentiates by the signed angular frequency. -/
theorem unitCellFourierCoeff_spatialPartial {f : ESpace → ℂ}
    (hf : ContDiff ℝ 1 f) (hp : UnitPeriods f) (i : Fin 3) (k : Fin 3 → ℤ) :
    unitCellFourierCoeff (spatialPartial i f) k =
      (2 * Real.pi * Complex.I * (k i : ℂ)) * unitCellFourierCoeff f k := by
  let chi : ESpace → ℂ := fun x => Complex.exp (unitCellFourierPhase k x)
  let c : ℂ := 2 * Real.pi * Complex.I * (k i : ℂ)
  have hc : ContDiff ℝ 1 chi := Complex.contDiff_exp.comp (unitCellFourierPhase k).contDiff
  have hcp : UnitPeriods chi := by
    intro x j
    change Complex.exp (unitCellFourierPhase k (x + coordinateVector j)) =
      Complex.exp (unitCellFourierPhase k x)
    rw [map_add, Complex.exp_add, unitCellFourierPhase_direction]
    rw [show -2 * Real.pi * Complex.I * (k j : ℂ) =
      (-(k j) : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  have hcd (x : ESpace) : spatialPartial i chi x = -c * chi x := by
    change fderiv ℝ (Complex.exp ∘ ⇑(unitCellFourierPhase k)) x (coordinateVector i) = _
    rw [((Complex.hasDerivAt_exp (unitCellFourierPhase k x)).hasFDerivAt.restrictScalars ℝ
      |>.comp x (unitCellFourierPhase k).hasFDerivAt).fderiv]
    change unitCellFourierPhase k (coordinateVector i) * chi x = -c * chi x
    rw [unitCellFourierPhase_direction]
    dsimp only [c]
    ring
  have hp' : UnitPeriods (fun x => chi x * f x) := by
    intro x j
    change chi (x + coordinateVector j) * f (x + coordinateVector j) = chi x * f x
    rw [hcp x j, hp x j]
  have h := cubeIntegral_complex_partial_eq_zero (hc.mul hf) hp' i
  have he (x : ESpace) :
      spatialPartial i (fun y => chi y * f y) x =
        chi x * spatialPartial i f x + (-c) * (chi x * f x) := by
    change fderiv ℝ (fun y => chi y * f y) x (coordinateVector i) = _
    rw [fderiv_fun_mul (hc.differentiable (by norm_num) x) (hf.differentiable (by norm_num) x)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    change chi x * spatialPartial i f x + f x * spatialPartial i chi x = _
    rw [hcd]
    ring
  rw [show spatialPartial i (fun x => chi x * f x) = _ from funext he] at h
  have hb : cubeIntegral (fun x => chi x * spatialPartial i f x + -c * (chi x * f x)) =
      cubeIntegral (fun x => chi x * spatialPartial i f x) +
      cubeIntegral (fun x => -c * (chi x * f x)) :=
    integral_add (integrable_cube (hc.continuous.mul (continuous_partial hf i)))
      (integrable_cube (continuous_const.mul (hc.continuous.mul hf.continuous)))
  have hm : cubeIntegral (fun x => -c * (chi x * f x)) =
      -c * cubeIntegral (fun x => chi x * f x) := integral_const_mul _ _
  rw [hb, hm] at h
  rw [unitCellFourierCoeff_eq_cubeIntegral, unitCellFourierCoeff_eq_cubeIntegral]
  change cubeIntegral (fun x => chi x * spatialPartial i f x) =
    c * cubeIntegral (fun x => chi x * f x)
  simpa only [neg_mul, neg_neg] using eq_neg_of_add_eq_zero_left h

end FourierDifferentiation

/-- All three velocity coefficients on the same physical cell. -/
def cellSpectrum (v : ESpace → ESpace) (k : Fin 3 → ℤ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (fun i => unitCellFourierCoeff (fun x => (v x i : ℂ)) k)

theorem cellSpectrum_parseval {v : ESpace → ESpace} (hv : Continuous v) :
    HasSum (fun k => ‖cellSpectrum v k‖^2) (cubeIntegral fun x => ‖v x‖^2) := by
  let f := fun (i : Fin 3) x => (v x i : ℂ)
  have c (i : Fin 3) : Continuous (f i) :=
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp hv)
  have he (x : ESpace) : ‖v x‖^2 = ∑ i, ‖f i x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [f, Complex.norm_real]
  simp_rw [he, PiLp.norm_sq_eq_of_L2]
  rw [cubeIntegral_sum Finset.univ (fun i x => ‖f i x‖^2) (fun i _ => (c i).norm.pow 2)]
  exact hasSum_sum fun i _ => unitCellFourierCoeff_parseval (f i) (c i)

/-- The actual physical vorticity energy as the sum over curl Fourier
coefficients. This is the Parseval half of the enstrophy transfer. -/
theorem unitCellEnstrophy_fourier_parseval (u : Navier.VelocityEvolution) (t : ℝ)
    (hw : Continuous (fun x => euclideanVorticity u (t,x))) :
    2 * unitCellEnstrophy u t = ∑' k : Fin 3 → ℤ,
      ∑ i : Fin 3, ‖unitCellFourierCoeff
        (fun x => (euclideanVorticity u (t,x) i : ℂ)) k‖^2 := by
  let w := fun x => euclideanVorticity u (t,x)
  have he : 2 * unitCellEnstrophy u t = cubeIntegral (fun x => ‖w x‖^2) := by
    unfold unitCellEnstrophy Navier.Construction.PeriodicUniqueness.energy
    simp only [w, sub_zero]
    ring
  rw [he]
  have h := (cellSpectrum_parseval hw).tsum_eq.symm
  simp only [PiLp.norm_sq_eq_of_L2, w]
  simp only [PiLp.norm_sq_eq_of_L2] at h
  exact h

/-- The quadratic term left after absorbing kinetic pressure. -/
def cellLamb (v w : ESpace) : ESpace :=
  toEuclidean (crossProduct (toNative v) (toNative w))

theorem cellLamb_continuous {v w : ESpace → ESpace} (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x => cellLamb (v x) (w x)) :=
  toEuclidean.continuous.comp
    ((IsModuleTopology.continuous_bilinear_of_pi_fintype (Fin 3) crossProduct).comp
      ((toNative.continuous.comp hv).prodMk (toNative.continuous.comp hw)))

theorem cellLamb_square (v w : ESpace) :
    ‖cellLamb v w‖^2 = ‖v‖^2 * ‖w‖^2 - ⟪v, w⟫_ℝ^2 := by
  have he (a b : ESpace) : ⟪a,b⟫_ℝ = dotProduct (toNative a) (toNative b) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  simp only [← real_inner_self_eq_norm_sq, he, cellLamb, toNative_toEuclidean]
  rw [cross_dot_cross, dotProduct_comm (toNative w) (toNative v), sq]

/-- Any frequency-wise orthogonal projection contracts the inverse-frequency
cost. Including the zero mode costs nothing since its inverse weight is zero. -/
theorem projected_cell_force (P : (Fin 3 → ℤ) → Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
    (l : (Fin 3 → ℤ) → ℝ) {b : ℝ} (hl : ∀ k, 0 ≤ (l k)⁻¹ ∧ (l k)⁻¹ ≤ b)
    {g : ESpace → ESpace} (hg : Continuous g) :
    let cost := fun k => (l k)⁻¹ * ‖(P k).starProjection (cellSpectrum g k)‖^2
    Summable cost ∧ (∑' k, cost k) ≤ b * cubeIntegral (fun x => ‖g x‖^2) := by
  intro cost
  have hs := (cellSpectrum_parseval hg).mul_left b
  have h (k) : cost k ≤ b * ‖cellSpectrum g k‖^2 := by
    have hp := (P k).starProjection.le_of_opNorm_le (P k).starProjection_norm_le (cellSpectrum g k)
    rw [one_mul] at hp
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2)
      (hl k).1).trans (mul_le_mul_of_nonneg_right (hl k).2 (sq_nonneg _))
  have hc := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (hl k).1 (sq_nonneg _)) h hs.summable
  exact ⟨hc, (hc.tsum_le_tsum h hs.summable).trans_eq hs.tsum_eq⟩

/-- A pointwise transverse speed bound suffices. Any parallel component
can be removed, with no derivatives of the chosen coefficient. -/
theorem cellLamb_transverse (v w : ESpace) (c : ℝ) :
    ‖cellLamb v w‖^2 ≤ ‖v - c • w‖^2 * ‖w‖^2 := by
  rw [cellLamb_square, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  linarith only [sq_nonneg (⟪v,w⟫_ℝ - c * ‖w‖^2)]

def periodicLambForce (P : (Fin 3 → ℤ) → Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
    (u : VelocityEvolution) (t : ℝ) (k : Fin 3 → ℤ) :=
  (P k).starProjection (cellSpectrum (fun x =>
    cellLamb (euclideanVelocity u (t,x)) (euclideanVorticity u (t,x))) k)

/-- The budget follows by spending the kinetic energy lost since s.
The multiplier and the transverse speed cap are uniform on the slab.
No smallness of the initial velocity is needed. -/
theorem periodicLamb_budget
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    (P : (Fin 3 → ℤ) → Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
    (l : (Fin 3 → ℤ) → ℝ) {b R σ : ℝ} (hb : 0 ≤ b) (hσ : 0 < σ)
    (hl : ∀ k, 0 ≤ (l k)⁻¹ ∧ (l k)⁻¹ ≤ b)
    (s y : ℝ) {t : ℝ} (ht : 0 < t)
    (hR : ∀ z ∈ cube, ∃ c : ℝ, ‖euclideanVelocity u (t,toSpace z) -
      c • euclideanVorticity u (t,toSpace z)‖^2 ≤ R) :
    let cost := fun k => (l k)⁻¹ * ‖periodicLambForce P u t k‖^2
    let A := fun r => y + b * R / (ν * σ) * (unitCellKineticEnergy u s - unitCellKineticEnergy u r)
    let rate := b * R * unitCellDissipation u t / σ
    Summable cost ∧ (∑' k, cost k) / σ ≤ rate ∧ HasDerivAt A rate t := by
  intro cost A rate
  let v := fun x => euclideanVelocity u (t,x)
  let w := fun x => euclideanVorticity u (t,x)
  have hv := eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime
    hs.velocity_smooth) ht.le
  have hw := eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime
    (vorticity_smoothOnNonnegativeTime hs)) ht.le
  have hg := cellLamb_continuous hv.continuous hw.continuous
  obtain ⟨hsum, hcost⟩ := projected_cell_force P l hl hg
  refine ⟨hsum, div_le_div_of_nonneg_right ?_ hσ.le, ?_⟩
  · have h : cubeIntegral (fun x => ‖cellLamb (v x) (w x)‖^2) ≤
        cubeIntegral (fun x => R * ‖w x‖^2) := by
      apply cubeIntegral_mono_on_cube (hg.norm.pow 2) (continuous_const.mul (hw.continuous.norm.pow 2))
      intro z hz
      obtain ⟨c,hc⟩ := hR z hz
      exact (cellLamb_transverse _ _ c).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    have hd : unitCellDissipation u t = cubeIntegral (fun x => ‖w x‖^2) := by
      rw [unitCellDissipation_eq_twice_enstrophy u t hv
        (euclideanVelocity_unitPeriods hs.velocity_periodic ht.le)
        (euclidean_spatialDivergence_zero hs ht.le)]
      unfold unitCellEnstrophy energy
      simp only [w, sub_zero]
      ring
    rw [cubeIntegral_const_mul, ← hd] at h
    rw [mul_assoc]
    exact hcost.trans (mul_le_mul_of_nonneg_left h hb)
  · have d := (((unitCellKineticEnergy_hasDerivAt hs ht).const_sub
      (unitCellKineticEnergy u s)).const_mul (b * R / (ν * σ))).const_add y
    convert d using 1
    unfold rate
    field_simp

private theorem cellSpectrum_momentum {v g q : ESpace → ESpace} (ν : ℝ)
    (hv : Continuous v) (hg : Continuous g) (hq : Continuous q) (k : Fin 3 → ℤ) :
    cellSpectrum (fun x => ν • v x + g x - q x) k =
      ν • cellSpectrum v k + cellSpectrum g k - cellSpectrum q k := by
  apply PiLp.ext
  intro i
  have c (a : ESpace → ESpace) (h : Continuous a) :
      Continuous (fun x => (a x i : ℂ)) :=
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp h)
  simp only [cellSpectrum, WithLp.ofLp_toLp, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    Complex.ofReal_sub, Complex.ofReal_add, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
  have cm : Continuous (fun x => (ν : ℂ) * (v x i : ℂ)) := continuous_const.mul (c v hv)
  have ca : Continuous (fun x => (ν : ℂ) * (v x i : ℂ) + (g x i : ℂ)) := cm.add (c g hg)
  rw [unitCellFourierCoeff_sub ca (c q hq), unitCellFourierCoeff_add cm (c g hg),
    unitCellFourierCoeff_const_mul]
section TimeTransfer
open Navier.Construction.ProblemStatement

/-- Time differentiation commutes with the physical unit-cell Fourier
coefficient on an open slab of a jointly smooth velocity field. -/
theorem unitCellFourierCoeff_hasDerivAt {v : EVelocityField}
    {a b t : ℝ} (hv : ContDiffOn ℝ ∞ v (slab a b)) (ht : t ∈ Ioo a b)
    (i : Fin 3) (k : Fin 3 → ℤ) :
    HasDerivAt (fun s => unitCellFourierCoeff (fun x => (v (s, x) i : ℂ)) k)
      (unitCellFourierCoeff (fun x => (temporalDerivative v t x i : ℂ)) k) t := by
  let χ : ESpace → ℂ := fun x => Complex.exp (unitCellFourierPhase k x)
  let L : ESpace →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  let F : ℝ × ESpace → ℂ := fun z => χ z.2 * L (v z)
  have hχ : ContDiff ℝ 1 χ := Complex.contDiff_exp.comp (unitCellFourierPhase k).contDiff
  have hv' : ContDiffOn ℝ 1 v (Ioo a b ×ˢ (univ : Set ESpace)) :=
    (hv.of_le (by simp)).mono (fun _ hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2⟩)
  have hF : ContDiffOn ℝ 1 F (Ioo a b ×ˢ (univ : Set ESpace)) :=
    (hχ.comp contDiff_snd).contDiffOn.mul (L.contDiff.comp_contDiffOn hv')
  have h := hasDerivAt_cubeIntegral_of_contDiffOn isOpen_Ioo hF ht
  have e (x : ESpace) : deriv (fun s => F (s, x)) t =
      χ x * L (temporalDerivative v t x) := by
    have hd : HasDerivAt (fun s => v (s, x)) (temporalDerivative v t x) t :=
      (time_differentiable_at_interior hv ht x).hasDerivAt
    exact ((L.hasFDerivAt.comp_hasDerivAt t hd).const_mul (χ x)).deriv
  simp_rw [e] at h
  simp_rw [unitCellFourierCoeff_eq_cubeIntegral]
  exact h

/-- Specialization of differentiation under the coefficient integral to
the velocity field of the native initial-value problem. -/
theorem unitCellVelocityFourierCoeff_hasDerivAt {u : VelocityEvolution}
    (hu : SmoothVelocityOnNonnegativeTime u) {t : ℝ} (ht : 0 < t)
    (i : Fin 3) (k : Fin 3 → ℤ) :
    HasDerivAt (fun s => unitCellFourierCoeff (fun x => (euclideanVelocity u (s, x) i : ℂ)) k)
      (unitCellFourierCoeff (fun x => (temporalDerivative (euclideanVelocity u) t x i : ℂ)) k) t := by
  have hv := euclideanVelocity_smoothOnNonnegativeTime hu
  have hslab : ContDiffOn ℝ ∞ (euclideanVelocity u) (slab 0 (t + 1)) :=
    hv.mono (fun _ hz => ⟨hz.1.1, hz.2⟩)
  exact unitCellFourierCoeff_hasDerivAt hslab ⟨ht, by linarith⟩ i k

/-- Vector form of the time derivative for all velocity components at a mode. -/
theorem cellVelocitySpectrum_hasDerivAt {u : VelocityEvolution}
    (hu : SmoothVelocityOnNonnegativeTime u) {t : ℝ} (ht : 0 < t)
    (k : Fin 3 → ℤ) :
    HasDerivAt (fun s => cellSpectrum (fun x => euclideanVelocity u (s, x)) k)
      (cellSpectrum (temporalDerivative (euclideanVelocity u) t) k) t := by
  let U : ℝ → Fin 3 → ℂ := fun s i =>
    unitCellFourierCoeff (fun x => (euclideanVelocity u (s, x) i : ℂ)) k
  let dU : Fin 3 → ℂ := fun i =>
    unitCellFourierCoeff (fun x => (temporalDerivative (euclideanVelocity u) t x i : ℂ)) k
  have hd : HasDerivAt U dU t :=
    hasDerivAt_pi.mpr (fun i => unitCellVelocityFourierCoeff_hasDerivAt hu ht i k)
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).symm.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t hd
end TimeTransfer

/-- Angular-frequency vector, viewed in the complex coefficient space. -/
def cellFrequencyVector (k : Fin 3 → ℤ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (fun i => ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ))

/-- Physical angular frequency of a Fourier mode on the unit cell. -/
def cellFrequency (k : Fin 3 → ℤ) : ℝ :=
  ‖cellFrequencyVector k‖

private theorem cellFrequency_sq (k : Fin 3 → ℤ) :
    cellFrequency k ^ 2 = ∑ i : Fin 3, (2 * Real.pi * (k i : ℝ)) ^ 2 := by
  simp only [cellFrequency, PiLp.norm_sq_eq_of_L2, cellFrequencyVector,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem cellFourierCoeff_spatialPartial_component {v : ESpace → ESpace}
    (hv : ContDiff ℝ ∞ v) (hp : UnitPeriods v) (i j : Fin 3) (k : Fin 3 → ℤ) :
    unitCellFourierCoeff (fun x => (spatialPartial i v x j : ℂ)) k =
      (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)) *
        unitCellFourierCoeff (fun x => (v x j : ℂ)) k := by
  have h : spatialPartial i (fun x => (v x j : ℂ)) =
      fun x => (spatialPartial i v x j : ℂ) := by
    funext x
    have hd := Complex.ofRealCLM.hasFDerivAt.comp x
      ((component_contDiff hv j).differentiable (by simp) x).hasFDerivAt
    dsimp only [Function.comp_def] at hd
    change fderiv ℝ (fun y => Complex.ofRealCLM (v y j)) x _ = _
    rw [hd.fderiv]
    change ((fderiv ℝ (fun y => v y j) x (Navier.Construction.ProblemStatement.coordinateVector i) : ℝ) : ℂ) = _
    rw [fderiv_component hv j]
    rfl
  rw [← h]
  exact unitCellFourierCoeff_spatialPartial
    ((Complex.ofRealCLM.contDiff.comp (component_contDiff hv j)).of_le (by simp))
    (fun x d => congrArg Complex.ofReal (component_periodic hp j x d)) i k

/-- The velocity spectrum weighted by squared angular frequency is
summable with sum equal to the physical Dirichlet energy. -/
theorem cellSpectrum_gradient_hasSum
    {v : ESpace → ESpace} (hv : ContDiff ℝ ∞ v) (hp : UnitPeriods v) :
    HasSum (fun k => cellFrequency k ^ 2 * ‖cellSpectrum v k‖ ^ 2)
      (∑ i : Fin 3, cubeIntegral (fun x => ‖spatialPartial i v x‖ ^ 2)) := by
  have hmode (i : Fin 3) (k : Fin 3 → ℤ) :
      ‖cellSpectrum (spatialPartial i v) k‖ ^ 2 =
        (2 * Real.pi * (k i : ℝ)) ^ 2 * ‖cellSpectrum v k‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ‖unitCellFourierCoeff (fun x => (spatialPartial i v x j : ℂ)) k‖ ^ 2 =
      (2 * Real.pi * (k i : ℝ)) ^ 2 * ‖unitCellFourierCoeff (fun x => (v x j : ℂ)) k‖ ^ 2
    rw [cellFourierCoeff_spatialPartial_component hv hp i j k, norm_mul, mul_pow]
    congr 1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ) =
        ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp [mul_pow, sq_abs]
  have hsum (i : Fin 3) := cellSpectrum_parseval (spatial_partial_contDiff hv i).continuous
  have htotal : HasSum (fun k => ∑ i : Fin 3, ‖cellSpectrum (spatialPartial i v) k‖ ^ 2)
      (∑ i : Fin 3, cubeIntegral (fun x => ‖spatialPartial i v x‖ ^ 2)) :=
    hasSum_sum fun i _ => hsum i
  convert htotal using 1
  funext k
  simp only [hmode]
  rw [cellFrequency_sq, Finset.sum_mul]

/-- On a smooth solenoidal periodic slice the squared-frequency velocity
spectrum represents twice the physical enstrophy. -/
theorem unitCellEnstrophy_velocityFourier_hasSum (u : VelocityEvolution) (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hp : UnitPeriods (fun x => euclideanVelocity u (t,x)))
    (hd : ∀ x, (∑ j : Fin 3, spatialPartial j (fun y => euclideanVelocity u (t,y)) x j) = 0) :
    HasSum (fun k => cellFrequency k ^ 2 *
        ‖cellSpectrum (fun x => euclideanVelocity u (t,x)) k‖ ^ 2)
      (2 * unitCellEnstrophy u t) := by
  rw [← unitCellDissipation_eq_twice_enstrophy u t hu hp hd]
  exact cellSpectrum_gradient_hasSum hu hp

/-- Specialization of the physical velocity-symbol transfer to the classical
periodic solution carrier used by the energy law. -/
theorem unitCellEnstrophy_velocityFourierEnergy
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    fractionalFourierEnergy cellFrequency
      (fun τ => cellSpectrum (fun x => euclideanVelocity u (τ,x))) 2 t =
      2 * unitCellEnstrophy u t :=
  (unitCellEnstrophy_velocityFourier_hasSum u t
    (eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth) ht)
    (euclideanVelocity_unitPeriods hs.velocity_periodic ht)
    (euclidean_spatialDivergence_zero hs ht)).tsum_eq

theorem cellFrequency_inverse_bound (k : Fin 3 → ℤ) :
    0 ≤ (cellFrequency k)⁻¹ ∧ (cellFrequency k)⁻¹ ≤ (2 * Real.pi)⁻¹ := by
  have hn : 0 ≤ cellFrequency k := norm_nonneg _
  refine ⟨inv_nonneg.mpr hn, ?_⟩
  by_cases h : k = 0
  · have e : cellFrequency (0 : Fin 3 → ℤ) = 0 := by
      have a := cellFrequency_sq 0
      simp at a
      exact a
    rw [h,e,inv_zero]
    positivity
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change k i ≠ 0 at hi
  have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |k i| by rw [abs_eq_max_neg]; omega)
  have h2 : (2 * Real.pi)^2 ≤ cellFrequency k ^ 2 := by
    rw [cellFrequency_sq]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => (2 * Real.pi * (k j : ℝ))^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    rw [mul_pow (2 * Real.pi), ← sq_abs (k i : ℝ)]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h1)
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (by nlinarith : 2 * Real.pi ≤ cellFrequency k)
local notation "PCV" => Navier.Construction.ProblemStatement.coordinateVector

private theorem curl_cross_advection_adjoint (A : Matrix (Fin 3) (Fin 3) ℝ)
    (v : Space) (i : Fin 3) :
    A.mulVec v i + crossProduct v (vorticityVec A) i = ∑ j : Fin 3, v j * A j i := by
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, crossProduct, vorticityVec, Fin.sum_univ_three] <;> ring

/-- The pointwise Bernoulli gradient identity on a smooth velocity slice. -/
theorem euclidean_advection_add_lamb_eq_kinetic_gradient
    (u : VelocityEvolution) (t : ℝ) (x : ESpace)
    (hu : ContDiff ℝ ∞ (fun y => euclideanVelocity u (t, y))) :
    PSD (euclideanVelocity u) t x (euclideanVelocity u (t, x)) +
        cellLamb (euclideanVelocity u (t, x)) (euclideanVorticity u (t, x)) =
      PPG (fun z => (1 / 2 : ℝ) * ‖euclideanVelocity u z‖ ^ 2) t x := by
  let v := fun y => euclideanVelocity u (t, y)
  let A := velocityGrad (u t) (toNative x)
  have chain := spatialDerivative_nativeVelocity (euclideanVelocity u)
    (t := t) (x := x) (hu.differentiable (by simp) x)
  rw [nativeVelocity_euclideanVelocity] at chain
  have a (i j : Fin 3) : A i j = fderiv ℝ v x (PCV j) i := by
    change fderiv ℝ (u t) (toNative x) (basisVector j) i = _
    rw [show fderiv ℝ (u t) (toNative x) = Navier.spatialDerivative u t (toNative x) by rfl, chain]
    simp [v, eSpatialDerivative, Navier.Construction.ProblemStatement.coordinateVector, eBasisVector]
  have adv (i : Fin 3) : (PSD (euclideanVelocity u) t x (v x)) i =
      A.mulVec (toNative (v x)) i := by
    rw [velocityGrad_mulVec]
    change _ = (Navier.spatialDerivative u t (toNative x) (toNative (v x))) i
    rw [chain]
    simp [eSpatialDerivative, Navier.Construction.ProblemStatement.spatialDerivative]
  have w : euclideanVorticity u (t, x) = EuclideanPDETransport.toEuclidean (vorticityVec A) := by
    unfold A
    rw [vorticityVec_velocityGrad_evolution]
    rfl
  ext i
  change (PSD (euclideanVelocity u) t x (v x)) i +
      cellLamb (v x) (euclideanVorticity u (t, x)) i = _
  rw [adv, w]
  have h := curl_cross_advection_adjoint A (toNative (v x)) i
  simp only [a, toNative_apply] at h
  rw [show cellLamb (v x) (EuclideanPDETransport.toEuclidean (vorticityVec A)) i =
      crossProduct (toNative (v x)) (vorticityVec A) i by simp [cellLamb]]
  rw [h]
  let q : EPressureField := fun z => (1 / 2 : ℝ) * ‖euclideanVelocity u z‖ ^ 2
  have g := inner_pressureGradient q t x (PCV i)
  have e : (fun y => q (t,y)) = fun y => (1/2:ℝ) * ‖v y‖^2 := rfl
  have hn : ContDiff ℝ ∞ (fun y => ‖v y‖^2) := by
    simpa only [real_inner_self_eq_norm_sq] using hu.inner ℝ hu
  rw [e, fderiv_const_mul (hn.differentiable (by simp) x) (1/2:ℝ),
    smul_apply, fderiv_normsq hu, smul_eq_mul] at g
  rw [show PCV i = EuclideanSpace.single i (1 : ℝ) from rfl,
    EuclideanSpace.inner_single_left] at g
  simp only [map_one, one_mul] at g
  change _ = (PPG q t x) i
  rw [g, ← mul_assoc]
  norm_num [v, Navier.Construction.ProblemStatement.coordinateVector, PiLp.inner_apply, mul_comm]

/-- Pressure plus pointwise kinetic energy on the physical periodic cell. -/
def cellBernoulliPressure (u : VelocityEvolution) (p : PressureEvolution) : EPressureField :=
  fun z => euclideanPressure p z + (1 / 2 : ℝ) * ‖euclideanVelocity u z‖ ^ 2

theorem cellBernoulliPressure_contDiff
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x => cellBernoulliPressure u p (t,x)) :=
  (eFuturePressureSlice_contDiff (euclideanPressure_smoothOnNonnegativeTime hs.pressure_smooth) ht).add
    (contDiff_const.mul (show ContDiff ℝ ∞ (fun x => ‖euclideanVelocity u (t,x)‖ ^ 2) by
      have hv := eFutureSpatialSlice_contDiff
        (euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth) ht
      simpa only [real_inner_self_eq_norm_sq] using hv.inner ℝ hv))

theorem cellBernoulliPressure_unitPeriods
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 ≤ t) :
    Navier.Construction.PeriodicIntegration.UnitPeriods (fun x => cellBernoulliPressure u p (t,x)) := by
  intro x i
  simp only [cellBernoulliPressure, euclideanPressure_unitPeriods hs.pressure_periodic ht x i,
    euclideanVelocity_unitPeriods hs.velocity_periodic ht x i]

/-- The unforced periodic equations in rotational form with Bernoulli pressure. -/
theorem euclidean_momentum_lamb
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 < t) (x : ESpace) :
    PTD (euclideanVelocity u) t x =
      ν • PSL (euclideanVelocity u) t x +
        cellLamb (euclideanVelocity u (t, x)) (euclideanVorticity u (t, x)) -
        PPG (cellBernoulliPressure u p) t x := by
  let v := euclideanVelocity u
  let q := euclideanPressure p
  let k : EPressureField := fun z => (1 / 2 : ℝ) * ‖v z‖ ^ 2
  have hv : ContDiff ℝ ∞ (fun y => v (t, y)) :=
    eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth) ht.le
  have hq : ContDiff ℝ ∞ (fun y => q (t, y)) :=
    eFuturePressureSlice_contDiff (euclideanPressure_smoothOnNonnegativeTime hs.pressure_smooth) ht.le
  have hk₀ : ContDiff ℝ ∞ (fun y => ‖v (t,y)‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hv.inner ℝ hv
  have hk : ContDiff ℝ ∞ (fun y => k (t, y)) := contDiff_const.mul hk₀
  have g : PPG (fun z => q z + k z) t x = PPG q t x + PPG k t x := by
    unfold Navier.Construction.ProblemStatement.pressureGradient
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [fderiv_fun_add (hq.differentiable (by simp) x) (hk.differentiable (by simp) x),
      add_apply, add_smul]
  have a := eq_sub_of_add_eq (euclidean_momentum_equation hs ht x)
  have b := euclidean_advection_add_lamb_eq_kinetic_gradient u t x hv
  change PTD v t x = _ at a
  change PSD v t x _ + _ = PPG k t x at b
  change PTD v t x = ν • PSL v t x + _ - PPG (fun z => q z + k z) t x
  rw [g, ← b, a]
  unfold Navier.Construction.ProblemStatement.advection
  abel
section Momentum
open Navier.Construction

/-- Project the Fourier momentum equation onto the orthogonal complement
of the frequency vector. Solenoidality on a neighborhood fixes the
velocity path under projection. The pressure term belongs to the discarded
line, including the trivial line at zero frequency. -/
theorem hasDerivAt_leray_mode
    {u : ℝ → EuclideanSpace ℂ (Fin 3)} {t d : ℝ}
    {f ξ : EuclideanSpace ℂ (Fin 3)} {p : ℂ}
    (hdiv : ∀ᶠ s in 𝓝 t, u s ∈ (ℂ ∙ ξ)ᗮ)
    (hraw : HasDerivAt u (f - d • u t - p • ξ) t) :
    HasDerivAt u ((ℂ ∙ ξ)ᗮ.starProjection f - d • u t) t := by
  let P := (ℂ ∙ ξ)ᗮ.starProjection
  have hP : ∀ᶠ s in 𝓝 t, P (u s) = u s :=
    hdiv.mono fun _ hs => Submodule.starProjection_eq_self_iff.mpr hs
  have hξ : P ξ = 0 := Submodule.starProjection_orthogonalComplement_singleton_eq_zero ξ
  have hPu : P (u t) = u t := hP.self_of_nhds
  have hPraw := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hraw
  have hp : P (f - d • u t - p • ξ) = P f - d • u t := by
    rw [map_sub, map_sub, show P (p • ξ) = p • P ξ from map_smul P p ξ,
      hξ, smul_zero, sub_zero]
    change P f - (P.restrictScalars ℝ) (d • u t) = P f - d • u t
    rw [map_smul, show (P.restrictScalars ℝ) (u t) = u t from hPu]
  change HasDerivAt (fun s => P (u s)) (P (f - d • u t - p • ξ)) t at hPraw
  rw [hp] at hPraw
  exact hPraw.congr_of_eventuallyEq (hP.mono fun _ hs => hs.symm)

/-- The Fourier coefficient of the physical pressure gradient is
longitudinal. The factor (2π) is included in the frequency vector. -/
theorem cellSpectrum_pressureGradient {p : EPressureField} {t : ℝ}
    (hp : ContDiff ℝ ∞ (fun x => p (t, x)))
    (hper : UnitPeriods (fun x => p (t, x))) (k : Fin 3 → ℤ) :
    cellSpectrum (ProblemStatement.pressureGradient p t) k =
      (Complex.I * unitCellFourierCoeff (fun x => (p (t, x) : ℂ)) k) • cellFrequencyVector k := by
  have hpartial (j : Fin 3) : spatialPartial j (fun x => (p (t, x) : ℂ)) =
      fun x => (ProblemStatement.pressureGradient p t x j : ℂ) := by
    funext x
    have hd := Complex.ofRealCLM.hasFDerivAt.comp x
      ((hp.differentiable (by simp) x).hasFDerivAt)
    dsimp only [Function.comp_def] at hd
    change fderiv ℝ (fun y => Complex.ofRealCLM (p (t, y))) x _ = _
    rw [hd.fderiv]
    change ((spatialPartial j (fun y => p (t, y)) x : ℝ) : ℂ) = _
    congr 1
    symm
    change (EuclideanSpace.proj j : ESpace →L[ℝ] ℝ)
      (∑ i : Fin 3, spatialPartial i (fun y => p (t, y)) x •
        ProblemStatement.coordinateVector i) = _
    simp [map_sum, ProblemStatement.coordinateVector]
  rw [WithLp.ext_iff]
  funext j
  change unitCellFourierCoeff (fun x => (ProblemStatement.pressureGradient p t x j : ℂ)) k =
    (Complex.I * unitCellFourierCoeff (fun x => (p (t, x) : ℂ)) k) *
      ((2 * Real.pi * (k j : ℝ) : ℝ) : ℂ)
  have hcomplex : ContDiff ℝ 1 (fun x => (p (t, x) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hp).of_le (by simp)
  rw [← hpartial, unitCellFourierCoeff_spatialPartial hcomplex
    (fun x i => congrArg Complex.ofReal (hper x i)) j k]
  push_cast
  ring

/-- A divergence-free velocity has coefficients orthogonal to their
angular-frequency vector. -/
theorem cellSpectrum_transverse {v : ESpace → ESpace}
    (hv : ContDiff ℝ ∞ v) (hp : UnitPeriods v)
    (hd : ∀ x, (∑ i : Fin 3, spatialPartial i v x i) = 0)
    (k : Fin 3 → ℤ) :
    cellSpectrum v k ∈ (ℂ ∙ cellFrequencyVector k)ᗮ := by
  let f (i : Fin 3) (x : ESpace) := (spatialPartial i v x i : ℂ)
  have hf (i : Fin 3) : Continuous (f i) :=
    Complex.continuous_ofReal.comp
      (component_contDiff (spatial_partial_contDiff hv i) i).continuous
  have hz : (fun x => ∑ i : Fin 3, f i x) = (0 : ESpace → ℂ) := by
    funext x
    simp only [f, ← Complex.ofReal_sum, hd, Complex.ofReal_zero, Pi.zero_apply]
  have hsum := unitCellFourierCoeff_sum Finset.univ f (fun i _ => hf i) k
  rw [hz, show unitCellFourierCoeff (0 : ESpace → ℂ) k = 0 by
    simp [unitCellFourierCoeff, UnitAddTorus.mFourierCoeff]] at hsum
  have hi (i : Fin 3) : unitCellFourierCoeff (f i) k =
      Complex.I * (cellFrequencyVector k i * cellSpectrum v k i) := by
    change unitCellFourierCoeff (fun x => (spatialPartial i v x i : ℂ)) k = _
    rw [cellFourierCoeff_spatialPartial_component hv hp i i k]
    simp only [cellFrequencyVector, cellSpectrum, PiLp.toLp_apply]
    push_cast
    ring
  simp_rw [hi, ← Finset.mul_sum] at hsum
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  rw [PiLp.inner_apply]
  have he (i : Fin 3) : inner ℂ (cellFrequencyVector k i) (cellSpectrum v k i) =
      cellFrequencyVector k i * cellSpectrum v k i := by
    change inner ℂ (((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ)) (cellSpectrum v k i) =
      (((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ)) * cellSpectrum v k i
    rw [RCLike.inner_apply]
    rw [show (starRingEnd ℂ) (((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ)) =
        (((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ)) from Complex.conj_ofReal _]
    exact mul_comm _ _
  simp_rw [he]
  exact (mul_eq_zero.mp hsum.symm).resolve_left Complex.I_ne_zero

/-- The componentwise Euclidean Laplacian acts on each velocity
coefficient by minus its squared angular frequency. -/
theorem cellSpectrum_laplacian {v : ESpace → ESpace}
    (hv : ContDiff ℝ ∞ v) (hp : UnitPeriods v) (k : Fin 3 → ℤ) :
    cellSpectrum (fun x => ∑ i : Fin 3, spatialPartial i (spatialPartial i v) x) k =
      (-(cellFrequency k ^ 2) : ℝ) • cellSpectrum v k := by
  ext j
  let f (i : Fin 3) (x : ESpace) := (spatialPartial i (spatialPartial i v) x j : ℂ)
  have hc (i : Fin 3) : Continuous (f i) :=
    Complex.continuous_ofReal.comp
      (component_contDiff (spatial_partial_contDiff (spatial_partial_contDiff hv i) i) j).continuous
  have he :
      (fun x => (((∑ i : Fin 3, spatialPartial i (spatialPartial i v) x) : ESpace) j : ℂ)) =
        fun x => ∑ i : Fin 3, f i x := by
    funext x
    have hj := map_sum (EuclideanSpace.proj j)
      (fun i => spatialPartial i (spatialPartial i v) x) Finset.univ
    change ((∑ i : Fin 3, spatialPartial i (spatialPartial i v) x) : ESpace) j =
        ∑ i : Fin 3, spatialPartial i (spatialPartial i v) x j at hj
    unfold f
    rw [← Complex.ofReal_sum]
    exact congrArg Complex.ofReal hj
  change unitCellFourierCoeff (fun x =>
    (((∑ i : Fin 3, spatialPartial i (spatialPartial i v) x) : ESpace) j : ℂ)) k =
      ((-(cellFrequency k ^ 2) : ℝ) : ℂ) *
        unitCellFourierCoeff (fun x => (v x j : ℂ)) k
  rw [he, unitCellFourierCoeff_sum Finset.univ f (fun i _ => hc i) k]
  have hmode (i : Fin 3) : unitCellFourierCoeff (f i) k =
      (-((2 * Real.pi * (k i : ℝ)) ^ 2) : ℝ) *
        unitCellFourierCoeff (fun x => (v x j : ℂ)) k := by
    unfold f
    have hi : ContDiff ℝ ∞ (spatialPartial i v) := spatial_partial_contDiff hv i
    rw [cellFourierCoeff_spatialPartial_component hi (spatial_partial_periodic hp i) i j k,
      cellFourierCoeff_spatialPartial_component hv hp i j k]
    push_cast
    linear_combination
      (2 * (Real.pi : ℂ) * (k i : ℂ)) ^ 2 *
        unitCellFourierCoeff (fun x => (v x j : ℂ)) k * Complex.I_sq
  simp_rw [hmode]
  rw [cellFrequency_sq, ← Finset.sum_mul]
  push_cast
  rw [Finset.sum_neg_distrib]

/-- Orthogonal mode spaces for the unit torus. -/
def cellSolenoidal (k : Fin 3 → ℤ) := (ℂ ∙ cellFrequencyVector k)ᗮ

/-- The complete projected Fourier ODE, with its quadratic force computed
from the same physical velocity and vorticity and no pressure input. -/
theorem periodic_velocity_mode_ode
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) {t : ℝ} (ht : 0 < t)
    (k : Fin 3 → ℤ) :
    let U := fun r => cellSpectrum (fun x => euclideanVelocity u (r,x)) k
    HasDerivAt U (periodicLambForce cellSolenoidal u t k -
      (ν * cellFrequency k ^ 2) • U t) t := by
  intro U
  have hv := euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth
  have hvt := eFutureSpatialSlice_contDiff hv ht.le
  have hw := eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime
    (vorticity_smoothOnNonnegativeTime hs)) ht.le
  have hp := cellBernoulliPressure_contDiff hs ht.le
  have hU : ∀ᶠ r in 𝓝 t, U r ∈ (ℂ ∙ cellFrequencyVector k)ᗮ := by
    filter_upwards [lt_mem_nhds ht] with r hr
    exact cellSpectrum_transverse (eFutureSpatialSlice_contDiff hv hr.le)
      (euclideanVelocity_unitPeriods hs.velocity_periodic hr.le)
      (euclidean_spatialDivergence_zero hs hr.le) k
  have d := cellVelocitySpectrum_hasDerivAt hs.velocity_smooth ht k
  rw [show PTD (euclideanVelocity u) t = _ from funext (euclidean_momentum_lamb hs ht)] at d
  have cl : Continuous (PSL (euclideanVelocity u) t) := (spatialLaplacian_contDiff hvt).continuous
  have cp : Continuous (PPG (cellBernoulliPressure u p) t) := (pressureGradient_contDiff hp).continuous
  have eq : cellSpectrum (PSL (euclideanVelocity u) t) k =
      (-(cellFrequency k ^ 2) : ℝ) • U t :=
    cellSpectrum_laplacian hvt (euclideanVelocity_unitPeriods hs.velocity_periodic ht.le) k
  have hm : cellSpectrum (fun x => ν • PSL (euclideanVelocity u) t x +
        cellLamb (euclideanVelocity u (t, x)) (euclideanVorticity u (t, x)) -
        PPG (cellBernoulliPressure u p) t x) k =
      ν • cellSpectrum (PSL (euclideanVelocity u) t) k +
        cellSpectrum (fun x =>
          cellLamb (euclideanVelocity u (t, x)) (euclideanVorticity u (t, x))) k -
        cellSpectrum (PPG (cellBernoulliPressure u p) t) k :=
    cellSpectrum_momentum (v := PSL (euclideanVelocity u) t)
      (g := fun x => cellLamb (euclideanVelocity u (t, x)) (euclideanVorticity u (t, x)))
      (q := PPG (cellBernoulliPressure u p) t) ν cl
      (cellLamb_continuous hvt.continuous hw.continuous) cp k
  rw [hm, eq, cellSpectrum_pressureGradient hp (cellBernoulliPressure_unitPeriods hs ht.le),
    smul_smul, mul_neg, neg_smul, neg_add_eq_sub] at d
  exact hasDerivAt_leray_mode hU d
end Momentum
section Endpoints
open Navier.Construction.ProblemStatement

/-- Fourier coefficients are continuous up to both endpoints of a closed slab. -/
theorem unitCellFourierCoeff_continuousOn {v : EVelocityField}
    {a b : ℝ} (hv : ContinuousOn v (slab a b)) (i : Fin 3) (k : Fin 3 → ℤ) :
    ContinuousOn (fun s => unitCellFourierCoeff (fun x => (v (s, x) i : ℂ)) k)
      (Icc a b) := by
  simp_rw [unitCellFourierCoeff_eq_cubeIntegral]
  apply cubeIntegral_continuousOn_Icc (F := fun z : ℝ × ESpace =>
    Complex.exp (unitCellFourierPhase k z.2) * (v z i : ℂ))
  exact (Complex.continuous_exp.comp ((unitCellFourierPhase k).continuous.comp
    continuous_snd)).continuousOn.mul
    ((Complex.ofRealCLM.continuous.comp (EuclideanSpace.proj i).continuous).comp_continuousOn hv)

theorem cellSpectrum_continuousOn {v : EVelocityField} {a b : ℝ}
    (hv : ContinuousOn v (slab a b)) (k : Fin 3 → ℤ) :
    ContinuousOn (fun r => cellSpectrum (fun x => v (r,x)) k) (Icc a b) := by
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr fun i => unitCellFourierCoeff_continuousOn hv i k)
end Endpoints

/-- Smooth periodic velocity has summable Fourier energies through the
fourth power of angular frequency, by applying Parseval to the Laplacian. -/
theorem cellSpectrum_frequency_summable {v : ESpace → ESpace}
    (hv : ContDiff ℝ ∞ v) (hp : UnitPeriods v) {p : ℕ} (hp₄ : p ≤ 4) :
    Summable (fun k => cellFrequency k ^ p * ‖cellSpectrum v k‖ ^ 2) := by
  have hΔ : Continuous (fun x => ∑ i : Fin 3, spatialPartial i (spatialPartial i v) x) :=
    continuous_finsetSum _ fun i _ =>
      (spatial_partial_contDiff (spatial_partial_contDiff hv i) i).continuous
  have h₄ : Summable (fun k => cellFrequency k ^ 4 * ‖cellSpectrum v k‖ ^ 2) := by
    convert (cellSpectrum_parseval hΔ).summable using 1
    funext k
    rw [cellSpectrum_laplacian hv hp, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (sq_nonneg _), mul_pow]
    ring
  apply ((cellSpectrum_parseval hv.continuous).summable.add h₄).of_nonneg_of_le
  · exact fun k => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  · intro k
    have hnonneg : 0 ≤ cellFrequency k := norm_nonneg _
    have hp : cellFrequency k ^ p ≤ 1 + cellFrequency k ^ 4 := by
      rcases le_total (cellFrequency k) 1 with h | h
      · exact (pow_le_one₀ hnonneg h).trans (le_add_of_nonneg_right (pow_nonneg hnonneg _))
      · exact (pow_le_pow_right₀ h hp₄).trans (le_add_of_nonneg_left zero_le_one)
    simpa only [add_mul, one_mul] using
      mul_le_mul_of_nonneg_right hp (sq_nonneg ‖cellSpectrum v k‖)

/-- Pass from finite positive spectral sums to the integral of the full
square on a compact time slab. -/
theorem integral_sq_of_partial_sums {ι : Type*}
    {s t : ℝ} (f : ℝ → ι → ℝ) (Z : ℝ → ℝ)
    (hc : ∀ k, ContinuousOn (fun r => f r k) (Icc s t))
    (hz : ContinuousOn Z (Icc s t))
    (hp : ∀ r ∈ Icc s t, ∀ k, 0 ≤ f r k)
    (hs : ∀ r ∈ Icc s t, HasSum (f r) (Z r)) (hst : s ≤ t) :
    Tendsto (fun S : Finset ι => ∫ r in s..t, (∑ k ∈ S, f r k)^2)
      atTop (𝓝 (∫ r in s..t, Z r ^ 2)) := by
  let G := fun (S : Finset ι) r => (∑ k ∈ S, f r k)^2
  have hG (S : Finset ι) : ContinuousOn (G S) (Icc s t) :=
    (continuousOn_finsetSum S fun k _ => hc k).pow 2
  have hu : TendstoUniformlyOn G (fun r => Z r ^ 2) atTop (Icc s t) := by
    apply Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc hG
    · intro r hr A B hAB
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => hp r hr k)
        (Finset.sum_le_sum_of_subset_of_nonneg hAB fun k _ _ => hp r hr k) 2
    · exact hz.pow 2
    · exact fun r hr => (hs r hr).pow 2
  have hG' (S : Finset ι) : IntervalIntegrable (G S) volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hG S
  have hZ' : IntervalIntegrable (fun r => Z r ^ 2) volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hz.pow 2
  change Tendsto (fun S : Finset ι => ∫ r in s..t, G S r)
    atTop (𝓝 (∫ r in s..t, Z r ^ 2))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := ε / (|t - s| + 1)
  have hd : 0 < d := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu d hd] with S hS
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hG' S) hZ']
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (f := fun r => G S r - Z r ^ 2) (C := d) fun r hr =>
      le_of_lt (by
        have hr' := uIoc_subset_uIcc hr
        rw [uIcc_of_le hst] at hr'
        simpa only [dist_eq_norm, norm_sub_rev] using hS r hr')
  refine hb.trans_lt ?_
  dsimp [d]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (show 0 < |t - s| + 1 by positivity)]
  linarith

private theorem finite_cumulative_work {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Finset ι) (l : ι → ℝ) (hl : ∀ k ∈ S, 0 ≤ l k)
    (u f : ℝ → ι → E) {ν s t : ℝ} (hν : 0 < ν) {δ : ℝ} (hδ : 0 < δ) (hst : s ≤ t)
    (A a' : ℝ → ℝ) (hA : ContinuousOn A (Icc s t))
    (hu : ∀ k ∈ S, ContinuousOn (fun r => u r k) (Icc s t))
    (hstart : (∑ k ∈ S, l k * ‖u s k‖^2) ≤ A s)
    (ha : ∀ r ∈ Ioo s t, HasDerivAt A (a' r) r)
    (heq : ∀ r ∈ Ioo s t, ∀ k ∈ S, HasDerivAt (fun τ => u τ k)
      (f r k - (ν * l k^2) • u r k) r)
    (ha₀ : ∀ r ∈ Ioo s t, 0 ≤ a' r)
    (hwork : ∀ r ∈ Ioo s t,
      (∑ k ∈ S, 2 * l k * ⟪f r k - (ν * l k^2) • u r k, u r k⟫_ℝ) +
        δ * (∑ k ∈ S, l k^3 * ‖u r k‖^2) ≤ a' r) :
    2 * δ * (∫ r in s..t, (∑ k ∈ S, l k^2 * ‖u r k‖^2)^2) ≤
      (A t^2 - (∑ k ∈ S, l k * ‖u t k‖^2)^2) -
        (A s^2 - (∑ k ∈ S, l k * ‖u s k‖^2)^2) := by
  let Y (r : ℝ) := ∑ k ∈ S, l k * ‖u r k‖^2
  let Z (r : ℝ) := ∑ k ∈ S, l k^2 * ‖u r k‖^2
  let X (r : ℝ) := ∑ k ∈ S, l k^3 * ‖u r k‖^2
  let y' (r : ℝ) := ∑ k ∈ S, 2 * l k * ⟪f r k - (ν * l k^2) • u r k, u r k⟫_ℝ
  change 2 * δ * (∫ r in s..t, Z r ^ 2) ≤ (A t^2 - Y t^2) - (A s^2 - Y s^2)
  have hcont (w : ι → ℝ) :
      ContinuousOn (fun r => ∑ k ∈ S, w k * ‖u r k‖^2) (Icc s t) :=
    continuousOn_finsetSum S fun k hk => continuousOn_const.mul ((hu k hk).norm.pow 2)
  have hY : ContinuousOn Y (Icc s t) := hcont l
  have hZ : ContinuousOn Z (Icc s t) := hcont (fun k => l k^2)
  have Y₀ (r : ℝ) : 0 ≤ Y r :=
    Finset.sum_nonneg fun k hk => mul_nonneg (hl k hk) (sq_nonneg _)
  have X₀ (r : ℝ) : 0 ≤ X r :=
    Finset.sum_nonneg fun k hk => mul_nonneg (pow_nonneg (hl k hk) _) (sq_nonneg _)
  have hmode (r : ℝ) (hr : r ∈ Ioo s t) :
      HasDerivAt Y (y' r) r ∧ y' r + δ * X r ≤ a' r := by
    obtain ⟨hderiv, _⟩ := hasDerivAt_finite_fractional_heat S l hl u f hν (heq r hr)
    exact ⟨hderiv, hwork r hr⟩
  have hmono : MonotoneOn (fun r => A r - Y r) (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t) (hA.sub hY)
      (f' := fun r => a' r - y' r) ?_ ?_
    · rw [interior_Icc]
      exact fun r hr => ((ha r hr).sub (hmode r hr).1).hasDerivWithinAt
    · rw [interior_Icc]
      intro r hr
      linarith only [(hmode r hr).2, mul_nonneg hδ.le (X₀ r)]
  have hfit (r : ℝ) (hr : r ∈ Ioo s t) : Y r ≤ A r := by
    have h := hmono (left_mem_Icc.mpr hst) (Ioo_subset_Icc_self hr) hr.1.le
    dsimp only at h
    change Y s ≤ A s at hstart
    linarith only [h, hstart]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hst
    ((hA.pow 2).sub (hY.pow 2))
    (g' := fun r => 2 * A r * a' r - 2 * Y r * y' r)
  · intro r hr
    simpa using! (((ha r hr).pow 2).sub ((hmode r hr).1.pow 2)).hasDerivWithinAt
  · exact (continuousOn_const.mul (hZ.pow 2)).integrableOn_Icc
  · intro r hr
    have hi : Z r ^ 2 ≤ Y r * X r := finite_fractional_interpolation S l hl (u r)
    linarith only [mul_le_mul_of_nonneg_left (hmode r hr).2 (Y₀ r),
      mul_le_mul_of_nonneg_left hi hδ.le, mul_le_mul_of_nonneg_right (hfit r hr) (ha₀ r hr)]

/-- The squared budget controls cumulative order-one energy on every finite
set of modes, with the endpoint half-order energy retained. -/
theorem finite_fractional_cumulative_bound {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Finset ι) (l : ι → ℝ) (hl : ∀ k ∈ S, 0 ≤ l k)
    (u f : ℝ → ι → E) {ν s t : ℝ} (hν : 0 < ν) (hst : s ≤ t)
    (A a' : ℝ → ℝ) (hA : ContinuousOn A (Icc s t))
    (hu : ∀ k ∈ S, ContinuousOn (fun r => u r k) (Icc s t))
    (hstart : (∑ k ∈ S, l k * ‖u s k‖^2) ≤ A s)
    (ha : ∀ r ∈ Ioo s t, HasDerivAt A (a' r) r)
    (heq : ∀ r ∈ Ioo s t, ∀ k ∈ S, HasDerivAt (fun τ => u τ k)
      (f r k - (ν * l k^2) • u r k) r)
    (hforce : ∀ r ∈ Ioo s t, (∑ k ∈ S, (l k)⁻¹ * ‖f r k‖^2) / ν ≤ a' r) :
    2 * ν * (∫ r in s..t, (∑ k ∈ S, l k^2 * ‖u r k‖^2)^2) ≤
      (A t^2 - (∑ k ∈ S, l k * ‖u t k‖^2)^2) -
        (A s^2 - (∑ k ∈ S, l k * ‖u s k‖^2)^2) := by
  apply finite_cumulative_work S l hl u f hν hν hst A a' hA hu hstart ha heq
  · exact fun r hr => (div_nonneg (Finset.sum_nonneg fun k hk =>
      mul_nonneg (inv_nonneg.mpr (hl k hk)) (sq_nonneg _)) hν.le).trans (hforce r hr)
  · exact fun r hr => (hasDerivAt_finite_fractional_heat S l hl u f hν (heq r hr)).2.trans
      (hforce r hr)

/-- The transverse cap exists on every compact slab of a smooth trajectory.
Its dependence on the trajectory matters when taking a lifespan limit. -/
theorem periodic_transverse_cap
    {u : VelocityEvolution} (hu : SmoothVelocityOnNonnegativeTime u)
    {s t : ℝ} (hs : 0 ≤ s) :
    ∃ R : ℝ, ∀ r ∈ Icc s t, ∀ z ∈ cube, ∃ c : ℝ,
      ‖euclideanVelocity u (r,toSpace z) - c • euclideanVorticity u (r,toSpace z)‖^2 ≤ R := by
  have h : ContinuousOn (fun x : ℝ × (Fin 3 → ℝ) =>
      ‖euclideanVelocity u (x.1,toSpace x.2)‖^2) (Icc s t ×ˢ cube) := by
    apply ContinuousOn.pow
    exact ((euclideanVelocity_smoothOnNonnegativeTime hu).continuousOn.comp
      (continuous_fst.prodMk (toSpace.continuous.comp continuous_snd)).continuousOn
      (fun x (hx : x ∈ Icc s t ×ˢ cube) => ⟨hs.trans hx.1.1, Set.mem_univ _⟩)).norm
  obtain ⟨R,hR⟩ := (isCompact_Icc.prod (show IsCompact cube from isCompact_Icc)).exists_bound_of_continuousOn h
  refine ⟨R,fun r hr z hz => ⟨0, ?_⟩⟩
  simpa only [zero_smul, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖euclideanVelocity u (r,toSpace z)‖)]
    using hR (r,z) ⟨hr,hz⟩

/-- Half-order energy of the native velocity with the unit-torus normalization. -/
def cellHalfEnergy (u : VelocityEvolution) (r : ℝ) :=
  ∑' k, cellFrequency k * ‖cellSpectrum (fun x => euclideanVelocity u (r,x)) k‖^2

private theorem periodic_cumulative_work
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    {s t δ : ℝ} (hδ : 0 < δ) (hs₀ : 0 ≤ s) (hst : s ≤ t)
    (A rate : ℝ → ℝ) (hA : ContinuousOn A (Icc s t)) (hstart : A s = cellHalfEnergy u s)
    (ha : ∀ r ∈ Ioo s t, HasDerivAt A (rate r) r) (ha₀ : ∀ r ∈ Ioo s t, 0 ≤ rate r)
    (hwork : ∀ᶠ S : Finset (Fin 3 → ℤ) in atTop, ∀ r ∈ Ioo s t,
      let U := cellSpectrum (fun x => euclideanVelocity u (r,x))
      let f := periodicLambForce cellSolenoidal u r
      (∑ k ∈ S, 2 * cellFrequency k * ⟪f k - (ν * cellFrequency k^2) • U k, U k⟫_ℝ) +
        δ * (∑ k ∈ S, cellFrequency k^3 * ‖U k‖^2) ≤ rate r) :
    8 * δ * (∫ r in s..t, unitCellEnstrophy u r ^ 2) + cellHalfEnergy u t ^ 2 ≤ A t ^ 2 := by
  let U := fun r => cellSpectrum (fun x => euclideanVelocity u (r,x))
  let X := fun r k => cellFrequency k ^ 2 * ‖U r k‖^2
  let Y := fun r k => cellFrequency k * ‖U r k‖^2
  have hv := euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth
  have hslab : ContDiffOn ℝ ∞ (euclideanVelocity u) (slab s t) :=
    hv.mono (by intro z hz; exact ⟨hs₀.trans hz.1.1, Set.mem_univ _⟩)
  have hY (r : ℝ) (hr : 0 ≤ r) : HasSum (Y r) (cellHalfEnergy u r) := by
    have h := cellSpectrum_frequency_summable (eFutureSpatialSlice_contDiff hv hr)
      (euclideanVelocity_unitPeriods hs.velocity_periodic hr) (p := 1) (by decide)
    simp only [pow_one] at h
    exact h.hasSum
  have hu (k) : ContinuousOn (fun r => U r k) (Icc s t) :=
    cellSpectrum_continuousOn hslab.continuousOn k
  have hc (k) : ContinuousOn (fun r => X r k) (Icc s t) :=
    continuousOn_const.mul ((hu k).norm.pow 2)
  have hsum (r : ℝ) (hr : r ∈ Icc s t) : HasSum (X r) (2 * unitCellEnstrophy u r) :=
    unitCellEnstrophy_velocityFourier_hasSum u r (eFutureSpatialSlice_contDiff hv (hs₀.trans hr.1))
      (euclideanVelocity_unitPeriods hs.velocity_periodic (hs₀.trans hr.1))
      (euclidean_spatialDivergence_zero hs (hs₀.trans hr.1))
  have hZ : ContinuousOn (fun r => 2 * unitCellEnstrophy u r) (Icc s t) := by
    apply ((unitCellDissipation_continuousOn hs t).mono (Icc_subset_Icc_left hs₀)).congr
    intro r hr
    exact (unitCellDissipation_eq_twice_enstrophy u r (eFutureSpatialSlice_contDiff hv (hs₀.trans hr.1))
      (euclideanVelocity_unitPeriods hs.velocity_periodic (hs₀.trans hr.1))
      (euclidean_spatialDivergence_zero hs (hs₀.trans hr.1))).symm
  have lim := integral_sq_of_partial_sums X _ hc hZ
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hsum hst
  have fin : ∀ᶠ S : Finset (Fin 3 → ℤ) in atTop,
      2 * δ * (∫ r in s..t, (∑ k ∈ S, X r k)^2) ≤
        (A t^2 - (∑ k ∈ S, Y t k)^2) - (A s^2 - (∑ k ∈ S, Y s k)^2) := by
    filter_upwards [hwork] with S hS
    apply finite_cumulative_work S cellFrequency (fun _ _ => norm_nonneg _)
      U (periodicLambForce cellSolenoidal u) hn hδ hst A rate hA (fun k _ => hu k)
    · rw [hstart]
      exact Summable.sum_le_tsum S
        (fun k _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) (hY s hs₀).summable
    · exact ha
    · exact fun r hr k _ => periodic_velocity_mode_ode hs (hs₀.trans_lt hr.1) k
    · exact ha₀
    · exact hS
  have htlim : Tendsto (fun S : Finset (Fin 3 → ℤ) => ∑ k ∈ S, Y t k) atTop
      (𝓝 (cellHalfEnergy u t)) := hY t (hs₀.trans hst)
  have hslim : Tendsto (fun S : Finset (Fin 3 → ℤ) => ∑ k ∈ S, Y s k) atTop
      (𝓝 (cellHalfEnergy u s)) := hY s hs₀
  have bound := le_of_tendsto_of_tendsto (lim.const_mul (2 * δ))
    (((htlim.pow 2).const_sub (A t ^ 2)).sub ((hslim.pow 2).const_sub (A s ^ 2)))
    fin
  rw [hstart] at bound
  simp only [mul_pow, intervalIntegral.integral_const_mul] at bound
  linarith only [bound]

/-- Cumulative enstrophy square from the actual unforced periodic dynamics.
The right side depends on the transverse speed cap and energy lost in the slab.
No auxiliary forcing, spectral evolution, derivative majorant or cubic rate
is assumed. -/
theorem periodic_cumulative_from_dynamics
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    {s t R : ℝ} (hs₀ : 0 ≤ s) (hst : s ≤ t)
    (hR : ∀ r ∈ Icc s t, ∀ z ∈ cube, ∃ c : ℝ,
      ‖euclideanVelocity u (r,toSpace z) - c • euclideanVorticity u (r,toSpace z)‖^2 ≤ R) :
    8 * ν * (∫ r in s..t, unitCellEnstrophy u r ^ 2) + cellHalfEnergy u t ^ 2 ≤
      (cellHalfEnergy u s + (2 * Real.pi)⁻¹ * R / (ν * ν) *
        (unitCellKineticEnergy u s - unitCellKineticEnergy u t)) ^ 2 := by
  let b := (2 * Real.pi)⁻¹
  let A := fun r => cellHalfEnergy u s + b * R / (ν * ν) *
    (unitCellKineticEnergy u s - unitCellKineticEnergy u r)
  let rate := fun r => b * R * unitCellDissipation u r / ν
  have hv := euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth
  have hslab : ContDiffOn ℝ ∞ (euclideanVelocity u) (slab s t) :=
    hv.mono (by intro z hz; exact ⟨hs₀.trans hz.1.1, Set.mem_univ _⟩)
  have hzero : ContDiffOn ℝ ∞ (0 : EVelocityField) (slab s t) := contDiffOn_const
  have hE : ContinuousOn (unitCellKineticEnergy u) (Icc s t) :=
    (energy_continuousOn hslab hzero).const_mul (1 / 2 : ℝ)
  have hA : ContinuousOn A (Icc s t) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub hE))
  have hb : 0 ≤ b := by unfold b; positivity
  have budget (r) (hr : r ∈ Ioo s t) := periodicLamb_budget hs hn cellSolenoidal cellFrequency
    hb hn cellFrequency_inverse_bound s (cellHalfEnergy u s) (hs₀.trans_lt hr.1)
    (hR r (Ioo_subset_Icc_self hr))
  have hstart : A s = cellHalfEnergy u s := by simp [A]
  refine periodic_cumulative_work hs hn hn hs₀ hst A rate hA hstart
    (fun r hr => (budget r hr).2.2) ?_ ?_
  · intro r hr
    exact (div_nonneg (tsum_nonneg fun k =>
      mul_nonneg (cellFrequency_inverse_bound k).1 (sq_nonneg _)) hn.le).trans (budget r hr).2.1
  · apply Eventually.of_forall
    intro S r hr
    have H := (hasDerivAt_finite_fractional_heat S cellFrequency (fun _ _ => norm_nonneg _)
      (fun q => cellSpectrum (fun x => euclideanVelocity u (q,x)))
      (periodicLambForce cellSolenoidal u) hn
      (fun k _ => periodic_velocity_mode_ode hs (hs₀.trans_lt hr.1) k)).2
    refine H.trans ((div_le_div_of_nonneg_right ?_ hn.le).trans (budget r hr).2.1)
    exact Summable.sum_le_tsum S (fun k _ => mul_nonneg (cellFrequency_inverse_bound k).1
      (sq_nonneg _)) (budget r hr).1

/-- Actual inverse-frequency cost of the projected quadratic force. -/
def cellForceCost (u : VelocityEvolution) (r : ℝ) : ℝ :=
  ∑' k, (cellFrequency k)⁻¹ * ‖periodicLambForce cellSolenoidal u r k‖^2

private theorem cellLamb_continuousOn
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ContinuousOn (fun z => cellLamb (euclideanVelocity u z) (euclideanVorticity u z))
      (slab a b) := by
  have hv : ContinuousOn (euclideanVelocity u) (slab a b) :=
    (euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth).continuousOn.mono
      (fun _ (hz : _ ∈ slab a b) => ⟨ha.trans hz.1.1, hz.2⟩)
  have hw : ContinuousOn (euclideanVorticity u) (slab a b) :=
    (euclideanVelocity_smoothOnNonnegativeTime
      (vorticity_smoothOnNonnegativeTime hs)).continuousOn.mono
        (fun _ (hz : _ ∈ slab a b) => ⟨ha.trans hz.1.1, hz.2⟩)
  have h1 : ContinuousOn
      (fun z => (toNative (euclideanVelocity u z), toNative (euclideanVorticity u z)))
      (slab a b) :=
    (toNative.continuous.comp_continuousOn hv).prodMk (toNative.continuous.comp_continuousOn hw)
  have hb := IsModuleTopology.continuous_bilinear_of_pi_fintype (Fin 3)
    (crossProduct : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)
  have h2 := hb.comp_continuousOn h1
  exact toEuclidean.continuous.comp_continuousOn h2

/-- Continuous nonnegative terms have a continuous sum on a compact set
when dominated by continuous terms with a continuous sum. -/
theorem continuousOn_tsum_of_nonneg_dominated {α ι : Type*}
    [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    (f g : α → ι → ℝ) (G : α → ℝ)
    (hf : ∀ k, ContinuousOn (fun r => f r k) K)
    (hg : ∀ k, ContinuousOn (fun r => g r k) K)
    (hG : ContinuousOn G K)
    (hfg : ∀ r ∈ K, ∀ k, 0 ≤ f r k ∧ f r k ≤ g r k)
    (hs : ∀ r ∈ K, HasSum (g r) (G r)) :
    ContinuousOn (fun r => ∑' k, f r k) K := by
  classical
  have hsF (r : α) (hr : r ∈ K) : Summable (f r) :=
    Summable.of_nonneg_of_le (fun k => (hfg r hr k).1) (fun k => (hfg r hr k).2)
      (hs r hr).summable
  have hGnonneg (r : α) (hr : r ∈ K) (k : ι) : 0 ≤ g r k :=
    (hfg r hr k).1.trans (hfg r hr k).2
  have hGlim : TendstoUniformlyOn (fun (S : Finset ι) r => ∑ k ∈ S, g r k) G atTop K := by
    apply Monotone.tendstoUniformlyOn_of_forall_tendsto hK
    · exact fun S => continuousOn_finsetSum S fun k _ => hg k
    · exact fun r hr A B hAB => Finset.sum_le_sum_of_subset_of_nonneg hAB fun k _ _ =>
        hGnonneg r hr k
    · exact hG
    · exact hs
  have htail (r : α) (hr : r ∈ K) (S : Finset ι) :
      (∑' k, f r k) - (∑ k ∈ S, f r k) ≤ G r - (∑ k ∈ S, g r k) := by
    have hfl : Tendsto (fun T : Finset ι => ∑ k ∈ T, f r k) atTop
        (𝓝 (∑' k, f r k)) := (hsF r hr).hasSum
    have hgl : Tendsto (fun T : Finset ι => ∑ k ∈ T, g r k) atTop
        (𝓝 (G r)) := hs r hr
    apply le_of_tendsto_of_tendsto
      (hfl.sub (tendsto_const_nhds (x := ∑ k ∈ S, f r k)))
      (hgl.sub (tendsto_const_nhds (x := ∑ k ∈ S, g r k)))
    filter_upwards [eventually_ge_atTop S] with T hST
    change (∑ k ∈ T, f r k) - (∑ k ∈ S, f r k) ≤
      (∑ k ∈ T, g r k) - (∑ k ∈ S, g r k)
    rw [← Finset.sum_sdiff hST (f := f r), ← Finset.sum_sdiff hST (f := g r),
      add_sub_cancel_right, add_sub_cancel_right]
    exact Finset.sum_le_sum fun k _ => (hfg r hr k).2
  have hFlim : TendstoUniformlyOn (fun (S : Finset ι) r => ∑ k ∈ S, f r k)
      (fun r => ∑' k, f r k) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hGlim ε hε] with S hS r hr
    have h₁ : (∑ k ∈ S, f r k) ≤ ∑' k, f r k :=
      (hsF r hr).sum_le_tsum S fun k _ => (hfg r hr k).1
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact (htail r hr S).trans_lt ((le_abs_self _).trans_lt (hS r hr))
  exact hFlim.continuousOn ((Eventually.of_forall fun S =>
    continuousOn_finsetSum S fun k _ => hf k).frequently)

/-- The exact projected force cost is continuous up to both endpoints of
every closed slab of a classical periodic solution. -/
theorem cellForceCost_continuousOn
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ContinuousOn (cellForceCost u) (Icc a b) := by
  let w := fun z => cellLamb (euclideanVelocity u z) (euclideanVorticity u z)
  let C : ℝ := (2 * Real.pi)⁻¹
  let F := fun r k => (cellFrequency k)⁻¹ * ‖periodicLambForce cellSolenoidal u r k‖^2
  let G := fun r k => C * ‖cellSpectrum (fun x => w (r, x)) k‖^2
  have hW : ContinuousOn w (slab a b) := cellLamb_continuousOn hs ha b
  have hS (k : Fin 3 → ℤ) := cellSpectrum_continuousOn hW k
  change ContinuousOn (fun r => ∑' k, F r k) (Icc a b)
  refine continuousOn_tsum_of_nonneg_dominated isCompact_Icc F G
    (fun r => C * cubeIntegral (fun x => ‖w (r, x)‖^2)) ?_ ?_ ?_ ?_ ?_
  · intro k
    have h := (cellSolenoidal k).starProjection.continuous.comp_continuousOn (hS k)
    exact continuousOn_const.mul (h.norm.pow 2)
  · exact fun k => continuousOn_const.mul ((hS k).norm.pow 2)
  · have h1 : ContinuousOn (fun r => cubeIntegral (fun x => ‖w (r, x)‖ ^ 2)) (Icc a b) :=
      cubeIntegral_continuousOn_Icc (F := fun z => ‖w z‖ ^ 2) (hW.norm.pow 2)
    exact ContinuousOn.mul (f := fun _ => C) continuousOn_const h1
  · intro r _ k
    have hl := cellFrequency_inverse_bound k
    have hp := (cellSolenoidal k).starProjection.le_of_opNorm_le
      (cellSolenoidal k).starProjection_norm_le (cellSpectrum (fun x => w (r,x)) k)
    rw [one_mul] at hp
    exact ⟨mul_nonneg hl.1 (sq_nonneg _),
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) hl.1).trans
        (mul_le_mul_of_nonneg_right hl.2 (sq_nonneg _))⟩
  · intro r hr
    have hm : MapsTo (fun x : ESpace => (r, x)) univ (slab a b) :=
      fun x _ => ⟨hr, mem_univ x⟩
    have h := hW.comp (continuous_const.prodMk continuous_id).continuousOn hm
    exact (cellSpectrum_parseval (continuousOn_univ.mp h)).mul_left C

/-- Integrated projected force budget. The right side uses actual energy
lost, so any terminal kinetic energy is retained. -/
theorem periodic_force_integral
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    {T R : ℝ} (ht : 0 ≤ T)
    (hR : ∀ r ∈ Ioc (0:ℝ) T, ∀ z ∈ cube, ∃ c : ℝ,
      ‖euclideanVelocity u (r,toSpace z) - c • euclideanVorticity u (r,toSpace z)‖^2 ≤ R) :
    IntervalIntegrable (cellForceCost u) volume 0 T ∧
    ν * (∫ r in (0:ℝ)..T, cellForceCost u r) ≤ (2 * Real.pi)⁻¹ * R *
      (unitCellKineticEnergy u 0 - unitCellKineticEnergy u T) := by
  let b := (2 * Real.pi)⁻¹ * R
  have hle (r) (hr : r ∈ Ioc (0:ℝ) T) : cellForceCost u r ≤ b * unitCellDissipation u r := by
    simpa only [cellForceCost, b, div_one] using
      (periodicLamb_budget hs hn cellSolenoidal cellFrequency (by positivity) zero_lt_one
        cellFrequency_inverse_bound 0 0 hr.1 (hR r hr)).2.1
  have hi : IntervalIntegrable (fun r => b * unitCellDissipation u r) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul (unitCellDissipation_continuousOn hs T)
  have hf : IntervalIntegrable (cellForceCost u) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact cellForceCost_continuousOn hs le_rfl T
  refine ⟨hf, ?_⟩
  have h := intervalIntegral.integral_mono_on_of_le_Ioo ht hf hi
    (fun r hr => hle r (Ioo_subset_Ioc_self hr))
  rw [intervalIntegral.integral_const_mul] at h
  rw [← unitCell_energy_dissipation_identity hs ht, add_sub_cancel_left]
  exact (mul_le_mul_of_nonneg_left h hn.le).trans_eq (mul_left_comm _ _ _)

/-- The cumulative periodic estimate sums over a finite nondecreasing time
partition. Each cap is weighted by the kinetic energy lost on its own
interval. The terminal half-order energy is retained. -/
theorem periodic_cumulative_from_partition
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    (n : ℕ) (τ R : ℕ → ℝ) (hτ₀ : 0 ≤ τ 0)
    (hτ : ∀ j < n, τ j ≤ τ (j + 1))
    (hR : ∀ j < n, ∀ r ∈ Icc (τ j) (τ (j + 1)), ∀ z ∈ cube, ∃ c : ℝ,
      ‖euclideanVelocity u (r,toSpace z) - c • euclideanVorticity u (r,toSpace z)‖^2 ≤ R j) :
    (∀ j < n, 0 ≤ unitCellKineticEnergy u (τ j) - unitCellKineticEnergy u (τ (j + 1))) ∧
    8 * ν * (∫ r in τ 0..τ n, unitCellEnstrophy u r ^ 2) + cellHalfEnergy u (τ n) ^ 2 ≤
      (cellHalfEnergy u (τ 0) + ∑ j ∈ Finset.range n,
        (2 * Real.pi)⁻¹ * R j / (ν * ν) *
          (unitCellKineticEnergy u (τ j) - unitCellKineticEnergy u (τ (j + 1)))) ^ 2 := by
  have hmono : Monotone (fun j => τ (min j n)) := by
    apply monotone_nat_of_le_succ
    intro j
    by_cases hj : j < n
    · simpa only [Nat.min_eq_left hj.le, Nat.min_eq_left (Nat.succ_le_of_lt hj)] using hτ j hj
    · have hnj : n ≤ j := Nat.le_of_not_gt hj
      simp only [Nat.min_eq_right hnj, Nat.min_eq_right (hnj.trans (Nat.le_succ _)), le_refl]
  have horder {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) : τ i ≤ τ j := by
    simpa only [Nat.min_eq_left (hij.trans hjn), Nat.min_eq_left hjn] using hmono hij
  have hτpos {j : ℕ} (hj : j ≤ n) : 0 ≤ τ j := hτ₀.trans (horder (Nat.zero_le j) hj)
  let E := unitCellKineticEnergy u
  let Y := cellHalfEnergy u
  let Z := unitCellEnstrophy u
  let M (j : ℕ) := (2 * Real.pi)⁻¹ * R j / (ν * ν) * (E (τ j) - E (τ (j + 1)))
  let B (m : ℕ) := Y (τ 0) + ∑ j ∈ Finset.range m, M j
  have hD {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (unitCellDissipation u) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (unitCellDissipation_continuousOn hs b).mono (Icc_subset_Icc_left ha)
  have hLoss (j : ℕ) (hj : j < n) : 0 ≤ E (τ j) - E (τ (j + 1)) := by
    have hj₀ := hτpos hj.le
    have he₁ := unitCell_energy_dissipation_identity hs hj₀
    have he₂ := unitCell_energy_dissipation_identity hs (hj₀.trans (hτ j hj))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hD le_rfl hj₀)
      (hD hj₀ (hτ j hj))] at he₂
    have hd := intervalIntegral.integral_nonneg (μ := volume) (hτ j hj) (fun r _ => unitCellDissipation_nonneg u r)
    dsimp only [E]
    linarith only [he₁, he₂, mul_nonneg hn.le hd]
  have hM (j : ℕ) (hj : j < n) : 0 ≤ M j := by
    have hz : (0 : Fin 3 → ℝ) ∈ cube := left_mem_Icc.mpr (fun _ => zero_le_one)
    obtain ⟨c, hc⟩ := hR j hj (τ j) (left_mem_Icc.mpr (hτ j hj)) 0 hz
    have hcap : 0 ≤ R j := (sq_nonneg _).trans hc
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) hcap) (mul_nonneg hn.le hn.le)) (hLoss j hj)
  have hY (r : ℝ) : 0 ≤ Y r :=
    tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hB (m : ℕ) (hm : m ≤ n) : 0 ≤ B m := by
    exact add_nonneg (hY _) (Finset.sum_nonneg fun j hj => hM j ((Finset.mem_range.mp hj).trans_le hm))
  have hv := euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth
  have hZ₂ : ContinuousOn (fun r => 2 * Z r) (Icc 0 (τ n)) := by
    refine (unitCellDissipation_continuousOn hs (τ n)).congr (fun r hr => ?_)
    exact (unitCellDissipation_eq_twice_enstrophy u r (eFutureSpatialSlice_contDiff hv hr.1)
      (euclideanVelocity_unitPeriods hs.velocity_periodic hr.1)
      (euclidean_spatialDivergence_zero hs hr.1)).symm
  have hZ : ContinuousOn Z (Icc 0 (τ n)) := by
    convert hZ₂.const_mul (1 / 2 : ℝ) using 1
    ext r
    ring
  have hI {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ τ n) :
      IntervalIntegrable (fun r => Z r^2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hZ.pow 2).mono (Icc_subset_Icc ha hb)
  have aux (m : ℕ) (hm : m ≤ n) :
      8 * ν * (∫ r in τ 0..τ m, Z r ^ 2) + Y (τ m)^2 ≤ B m^2 := by
    induction m with
    | zero => simp [B]
    | succ m ih =>
      have hmn : m < n := hm
      have hm₀ := hτpos hmn.le
      have h0m := horder (Nat.zero_le m) hmn.le
      have hmend := horder hm (le_refl n)
      have hmnext := hτ m hmn
      have hstep : 8 * ν * (∫ r in τ m..τ (m + 1), Z r ^ 2) +
          Y (τ (m + 1))^2 ≤ (Y (τ m) + M m)^2 :=
        periodic_cumulative_from_dynamics hs hn hm₀ hmnext (hR m hmn)
      have prev := ih hmn.le
      have hprev₀ := intervalIntegral.integral_nonneg (μ := volume) h0m (fun r _ => sq_nonneg (Z r))
      have hYle : Y (τ m) ≤ B m := by
        apply (sq_le_sq₀ (hY _) (hB m hmn.le)).mp
        linarith only [prev, mul_nonneg (show 0 ≤ 8 * ν by positivity) hprev₀]
      have cross := mul_le_mul_of_nonneg_right hYle (hM m hmn)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hI hτ₀ h0m (hmnext.trans hmend)) (hI hm₀ hmnext hmend)]
      change 8 * ν * _ + _ ≤ B (m + 1)^2
      have hsum : B (m + 1) = B m + M m := by simp [B, Finset.sum_range_succ, add_assoc]
      rw [hsum]
      nlinarith only [prev, hstep, cross]
  exact ⟨hLoss, aux n le_rfl⟩

/-- The inverse-frequency force estimate separates the cost discarded by
orthogonal projection from the reduced weight on the retained component.
Their sum, together with the projected cost, recovers the physical energy
with the maximal inverse-frequency weight. -/
theorem cellSpectrum_force_loss
    (P : (Fin 3 → ℤ) → Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
    {g : ESpace → ESpace} (hg : Continuous g) :
    let b := (2 * Real.pi)⁻¹
    let projectionLoss := fun k => b * ‖(P k)ᗮ.starProjection (cellSpectrum g k)‖^2
    let frequencyLoss := fun k =>
      (b - (cellFrequency k)⁻¹) * ‖(P k).starProjection (cellSpectrum g k)‖^2
    let cost := fun k => (cellFrequency k)⁻¹ * ‖(P k).starProjection (cellSpectrum g k)‖^2
    (∀ k, 0 ≤ projectionLoss k ∧ 0 ≤ frequencyLoss k) ∧
      Summable projectionLoss ∧ Summable frequencyLoss ∧ Summable cost ∧
      (∑' k, cost k) + (∑' k, projectionLoss k) + (∑' k, frequencyLoss k) =
        b * cubeIntegral (fun x => ‖g x‖^2) := by
  intro b projectionLoss frequencyLoss cost
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hn (k : Fin 3 → ℤ) : 0 ≤ projectionLoss k ∧ 0 ≤ frequencyLoss k :=
    ⟨mul_nonneg hb (sq_nonneg _),
      mul_nonneg (sub_nonneg.mpr (cellFrequency_inverse_bound k).2) (sq_nonneg _)⟩
  have hc₀ (k : Fin 3 → ℤ) : 0 ≤ cost k :=
    mul_nonneg (cellFrequency_inverse_bound k).1 (sq_nonneg _)
  have hsum (k : Fin 3 → ℤ) :
      cost k + projectionLoss k + frequencyLoss k = b * ‖cellSpectrum g k‖^2 := by
    have h := (P k).norm_sq_eq_add_norm_sq_starProjection (cellSpectrum g k)
    dsimp only [cost, projectionLoss, frequencyLoss]
    rw [h]
    ring
  have hPhysical := (cellSpectrum_parseval hg).mul_left b
  have hp := Summable.of_nonneg_of_le (fun k => (hn k).1) (fun k => by
    linarith only [hsum k, hc₀ k, (hn k).2]) hPhysical.summable
  have hf := Summable.of_nonneg_of_le (fun k => (hn k).2) (fun k => by
    linarith only [hsum k, hc₀ k, (hn k).1]) hPhysical.summable
  have hc := (projected_cell_force P cellFrequency cellFrequency_inverse_bound hg).1
  have hid : HasSum (fun k => cost k + projectionLoss k + frequencyLoss k)
      (b * cubeIntegral fun x => ‖g x‖^2) := by
    rw [show (fun k => cost k + projectionLoss k + frequencyLoss k) =
      (fun k => b * ‖cellSpectrum g k‖^2) from funext hsum]
    exact hPhysical
  refine ⟨hn, hp, hf, hc, ?_⟩
  rw [← hc.tsum_add hp, ← (hc.add hp).tsum_add hf]
  exact hid.tsum_eq

/-- High modes of a projected cell force cost at most the inverse cube
of the frequency cutoff times the Dirichlet energy of the unprojected field. -/
theorem projected_cell_force_tail
    (P : (Fin 3 → ℤ) → Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
    {K : ℝ} (hK : 0 < K) {g : ESpace → ESpace}
    (hg : ContDiff ℝ ∞ g) (hgp : UnitPeriods g) :
    let cost := fun k => if K ≤ cellFrequency k then
      (cellFrequency k)⁻¹ * ‖(P k).starProjection (cellSpectrum g k)‖ ^ 2 else 0
    Summable cost ∧ (∑' k, cost k) ≤ (K ^ 3)⁻¹ *
      ∑ i : Fin 3, cubeIntegral (fun x => ‖spatialPartial i g x‖ ^ 2) := by
  classical
  intro cost
  have hs := (cellSpectrum_gradient_hasSum hg hgp).mul_left (K ^ 3)⁻¹
  have hn (k : Fin 3 → ℤ) : 0 ≤ cellFrequency k := norm_nonneg _
  have hb (k : Fin 3 → ℤ) : cost k ≤
      (K ^ 3)⁻¹ * (cellFrequency k ^ 2 * ‖cellSpectrum g k‖ ^ 2) := by
    by_cases hk : K ≤ cellFrequency k
    · have hFreq : 0 < cellFrequency k := hK.trans_le hk
      have hratio : (cellFrequency k)⁻¹ ≤ (K ^ 3)⁻¹ * cellFrequency k ^ 2 := by
        apply (mul_le_mul_iff_of_pos_right hFreq).mp
        rw [inv_mul_cancel₀ hFreq.ne', mul_assoc, ← pow_succ]
        simpa only [inv_mul_cancel₀ (pow_ne_zero 3 hK.ne')] using
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK.le hk 3)
            (inv_nonneg.mpr (pow_nonneg hK.le 3))
      have hp := (P k).starProjection.le_of_opNorm_le (P k).starProjection_norm_le (cellSpectrum g k)
      rw [one_mul] at hp
      simp only [cost, ite_eq_left hk]
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2)
        (inv_nonneg.mpr (hn k))).trans
        (mul_le_mul_of_nonneg_right hratio (sq_nonneg _))
    · simpa only [cost, ite_eq_right hk] using
        mul_nonneg (inv_nonneg.mpr (pow_nonneg hK.le 3))
          (mul_nonneg (sq_nonneg (cellFrequency k)) (sq_nonneg ‖cellSpectrum g k‖))
  have hc : Summable cost := Summable.of_nonneg_of_le
    (fun k => by
      by_cases hk : K ≤ cellFrequency k
      · simpa only [cost, ite_eq_left hk] using
          mul_nonneg (inv_nonneg.mpr (hn k)) (sq_nonneg ‖(P k).starProjection (cellSpectrum g k)‖)
      · simp only [cost, ite_eq_right hk, le_refl])
    hb hs.summable
  exact ⟨hc, (hc.tsum_le_tsum hb hs.summable).trans_eq hs.tsum_eq⟩

private theorem cellLamb_contDiff {v w : ESpace → ESpace}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x => cellLamb (v x) (w x)) := by
  let V := fun x => toNative (v x)
  let W := fun x => toNative (w x)
  have hV : ContDiff ℝ ∞ V := toNative.contDiff.comp hv
  have hW : ContDiff ℝ ∞ W := toNative.contDiff.comp hw
  have he : (fun x => crossProduct (V x) (W x)) =
      fun x => ∑ j : Fin 3, V x j • crossProduct (basisVector j) (W x) := by
    funext x
    conv_lhs => rw [space_eq_sum_basis (V x)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  change ContDiff ℝ ∞ (fun x => EuclideanPDETransport.toEuclidean (crossProduct (V x) (W x)))
  apply EuclideanPDETransport.toEuclidean.contDiff.comp
  rw [he]
  apply ContDiff.sum
  intro j _
  exact (((LinearMap.proj j).toContinuousLinearMap).contDiff.comp hV).smul
    ((crossProduct (basisVector j)).toContinuousLinearMap.contDiff.comp hW)

/-- The high-frequency projected Lamb force of a classical periodic
solution is controlled by the physical gradient energy of its Lamb vector. -/
theorem periodicLamb_force_tail
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) {t K : ℝ}
    (ht : 0 ≤ t) (hK : 0 < K) :
    let g := fun x => cellLamb (euclideanVelocity u (t,x)) (euclideanVorticity u (t,x))
    let cost := fun k => if K ≤ cellFrequency k then
      (cellFrequency k)⁻¹ * ‖periodicLambForce cellSolenoidal u t k‖ ^ 2 else 0
    Summable cost ∧ (∑' k, cost k) ≤ (K ^ 3)⁻¹ *
      ∑ i : Fin 3, cubeIntegral (fun x => ‖spatialPartial i g x‖ ^ 2) := by
  intro g cost
  have hv := eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime
    hs.velocity_smooth) ht
  have hw := eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime
    (vorticity_smoothOnNonnegativeTime hs)) ht
  have hpv := euclideanVelocity_unitPeriods hs.velocity_periodic ht
  have hpw : UnitPeriods (fun x => euclideanVorticity u (t,x)) := euclideanVelocity_unitPeriods (vorticity_periodic hs.velocity_periodic) ht
  have hg : UnitPeriods g := fun x i => by simp only [g, hpv x i, hpw x i]
  exact projected_cell_force_tail cellSolenoidal hK (cellLamb_contDiff hv hw) hg

/-- Continuity of a primitive on its closed integration slab and differentiation
at every interior time. -/
theorem slab_primitive {f : ℝ → ℝ} {s t : ℝ} (h : ContinuousOn f (Icc s t)) (y : ℝ) :
    ContinuousOn (fun r => y + ∫ x in s..r, f x) (Icc s t) ∧
      ∀ r ∈ Ioo s t, HasDerivAt (fun z => y + ∫ x in s..z, f x) (f r) r := by
  by_cases hst : s ≤ t
  · have hi : IntegrableOn f (Icc s t) := h.integrableOn_Icc
    have hc : ContinuousOn (fun r => ∫ x in s..r, f x) (Icc s t) :=
      uIcc_of_le hst ▸ intervalIntegral.continuousOn_primitive_interval ((uIcc_of_le hst).symm ▸ hi)
    refine ⟨continuousOn_const.add hc, ?_⟩
    intro r hr
    have hmem : Icc s t ∈ 𝓝 r :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Icc_self
    have hisr : IntervalIntegrable f volume s r :=
      (h.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le
    exact (intervalIntegral.integral_hasDerivAt_right hisr
      ⟨Icc s t, hmem, hi.aestronglyMeasurable⟩
      ((h r (Ioo_subset_Icc_self hr)).continuousAt hmem)).const_add y
  · refine ⟨fun r hr => (hst (hr.1.trans hr.2)).elim, fun r hr => ?_⟩
    exact (hst (hr.1.le.trans hr.2.le)).elim

/-- Any finite observation set D gives a lower bound on heat loss.
The truncation S only needs to contain D. -/
private theorem finite_mode_net_work {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D S : Finset ι} (hDS : D ⊆ S) (l : ι → ℝ) (hl : ∀ k, 0 ≤ l k)
    (u f : ι → E) {ν δ : ℝ} (hσ : 0 < 2 * ν - δ)
    (hf : Summable fun k => (l k)⁻¹ * ‖f k‖^2) :
    (∑ k ∈ S, 2 * l k * ⟪f k - (ν * l k^2) • u k, u k⟫_ℝ) +
      δ * (∑ k ∈ S, l k^3 * ‖u k‖^2) ≤
      ((∑' k, (l k)⁻¹ * ‖f k‖^2) -
        ∑ k ∈ D, heatRemainder (2 * ν - δ) (l k) (u k) (f k)) / (2 * ν - δ) := by
  rw [le_div_iff₀ hσ, mul_comm _ (2 * ν - δ), Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  simp_rw [mode_heat_identity, Finset.sum_sub_distrib]
  exact sub_le_sub (Summable.sum_le_tsum S (fun k _ =>
    mul_nonneg (inv_nonneg.mpr (hl k)) (sq_nonneg _)) hf)
    (Finset.sum_le_sum_of_subset_of_nonneg hDS (fun k _ _ =>
      mul_nonneg (inv_nonneg.mpr (hl k)) (sq_nonneg _)))

/-- Positive part after subtracting the measured mode losses from the
projected force. The clipping happens after the modes have been combined. -/
def cellNetRate (u : VelocityEvolution) (σ : ℝ) (D : Finset (Fin 3 → ℤ)) (r : ℝ) : ℝ :=
  max 0 ((cellForceCost u r - ∑ k ∈ D, heatRemainder σ (cellFrequency k)
    (cellSpectrum (fun x => euclideanVelocity u (r,x)) k)
    (periodicLambForce cellSolenoidal u r k)) / σ)

theorem cellNetRate_antitone (u : VelocityEvolution) {σ : ℝ} (hσ : 0 < σ) (r : ℝ) :
    Antitone (fun D => cellNetRate u σ D r) := by
  intro D S hDS
  exact max_le_max le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg hDS
      (fun k _ _ => mul_nonneg (cellFrequency_inverse_bound k).1 (sq_nonneg _))) _) hσ.le)

theorem cellNetRate_continuousOn
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {s : ℝ} (hs₀ : 0 ≤ s) (t σ : ℝ) (D : Finset (Fin 3 → ℤ)) :
    ContinuousOn (cellNetRate u σ D) (Icc s t) := by
  have hv : ContinuousOn (euclideanVelocity u) (slab s t) :=
    (euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth).continuousOn.mono
      (fun _ hz => ⟨hs₀.trans hz.1.1, hz.2⟩)
  have hW := cellLamb_continuousOn hs hs₀ t
  have hm (k : Fin 3 → ℤ) : ContinuousOn (fun r => heatRemainder σ (cellFrequency k)
      (cellSpectrum (fun x => euclideanVelocity u (r,x)) k)
      (periodicLambForce cellSolenoidal u r k)) (Icc s t) := by
    have hf : ContinuousOn (fun r => periodicLambForce cellSolenoidal u r k) (Icc s t) :=
      (cellSolenoidal k).starProjection.continuous.comp_continuousOn
        (cellSpectrum_continuousOn hW k)
    have hd := (continuousOn_const (c := σ * cellFrequency k^2)).smul
      (cellSpectrum_continuousOn hv k)
    exact (continuousOn_const (c := (cellFrequency k)⁻¹)).mul ((hf.sub hd).norm.pow 2)
  exact (continuousOn_const (c := (0:ℝ))).sup (((cellForceCost_continuousOn hs hs₀ t).sub
    (continuousOn_finsetSum D fun k _ => hm k)).div_const σ)

/-- A bound from the actual projected cost, with any finite set of
measured losses removed. No transverse cap or uniform series majorant
is required. Increasing D only decreases the budget. -/
theorem periodic_cumulative_net
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    {s t δ : ℝ} (hδ : 0 < δ) (hσ : 0 < 2 * ν - δ) (hs₀ : 0 ≤ s) (hst : s ≤ t)
    (D : Finset (Fin 3 → ℤ)) :
    8 * δ * (∫ r in s..t, unitCellEnstrophy u r ^ 2) + cellHalfEnergy u t ^ 2 ≤
      (cellHalfEnergy u s + ∫ r in s..t, cellNetRate u (2 * ν - δ) D r) ^ 2 := by
  have hW := cellLamb_continuousOn hs hs₀ t
  have hc := cellNetRate_continuousOn hs hs₀ t (2 * ν - δ) D
  obtain ⟨ha, hd⟩ := slab_primitive hc (cellHalfEnergy u s)
  refine periodic_cumulative_work hs hn hδ hs₀ hst _ (cellNetRate u (2 * ν - δ) D) ha (by simp) hd
    (fun _ _ => le_max_left _ _) ?_
  filter_upwards [eventually_ge_atTop D] with S hDS
  intro r hr
  have hm : MapsTo (fun x : ESpace => (r,x)) univ (slab s t) :=
    fun x _ => ⟨Ioo_subset_Icc_self hr, mem_univ x⟩
  have hcont := hW.comp (continuous_const.prodMk continuous_id).continuousOn hm
  have hf := (projected_cell_force cellSolenoidal cellFrequency cellFrequency_inverse_bound
    (continuousOn_univ.mp hcont)).1
  exact (finite_mode_net_work hDS cellFrequency (fun _ => norm_nonneg _)
    (cellSpectrum (fun x => euclideanVelocity u (r,x))) (periodicLambForce cellSolenoidal u r)
    hσ hf).trans (le_max_right _ _)

/-- The infimum subtracts the losses of all modes before clipping.
It is also the decreasing limit along every cofinal exhaustion. -/
def cellNetCost (u : VelocityEvolution) (σ r : ℝ) : ℝ :=
  ⨅ D : Finset (Fin 3 → ℤ), cellNetRate u σ D r

theorem cellNetCost_bounds (u : VelocityEvolution) {σ : ℝ} (hσ : 0 < σ) (r : ℝ) :
    0 ≤ cellNetCost u σ r ∧ cellNetCost u σ r ≤ cellForceCost u r / σ := by
  have hp (D : Finset (Fin 3 → ℤ)) : 0 ≤ cellNetRate u σ D r := le_max_left _ _
  have hf : 0 ≤ cellForceCost u r := tsum_nonneg fun k =>
    mul_nonneg (cellFrequency_inverse_bound k).1 (sq_nonneg _)
  refine ⟨le_ciInf hp, (ciInf_le (f := fun D => cellNetRate u σ D r)
    ⟨0, forall_mem_range.mpr hp⟩ ∅).trans ?_⟩
  simp only [cellNetRate, Finset.sum_empty, sub_zero, max_eq_right (div_nonneg hf hσ.le)]
  exact le_rfl

/-- Full nonlinear comparison on each compact slab of the physical solution.
The input is the positive net rate after every frequency has been accounted for.
The parameter δ can be chosen anywhere between 0 and 2ν. -/
theorem periodic_cumulative_all_modes
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    {s t δ : ℝ} (hδ : 0 < δ) (hσ : 0 < 2 * ν - δ) (hs₀ : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (cellNetCost u (2 * ν - δ)) volume s t ∧
    8 * δ * (∫ r in s..t, unitCellEnstrophy u r ^ 2) + cellHalfEnergy u t ^ 2 ≤
      (cellHalfEnergy u s + ∫ r in s..t, cellNetCost u (2 * ν - δ) r) ^ 2 := by
  let σ := 2 * ν - δ
  let G := cellNetRate u σ
  have hc (D) : ContinuousOn (G D) (Icc s t) := cellNetRate_continuousOn hs hs₀ t σ D
  have hp (r : ℝ) (D) : 0 ≤ G D r := le_max_left _ _
  have htend (r : ℝ) : Tendsto (fun D => G D r) atTop (𝓝 (cellNetCost u σ r)) :=
    tendsto_atTop_ciInf (cellNetRate_antitone u hσ r) ⟨0, forall_mem_range.mpr (hp r)⟩
  have hsub : uIoc s t ⊆ Icc s t := by
    rw [← uIcc_of_le hst]
    exact uIoc_subset_uIcc
  have hi : IntervalIntegrable (G ∅) volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hc ∅
  have hdom (D) (r) : ‖G D r‖ ≤ G ∅ r := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hp r D)]
    exact cellNetRate_antitone u hσ r (Finset.empty_subset D)
  have lim : Tendsto (fun D => ∫ r in s..t, G D r) atTop
      (𝓝 (∫ r in s..t, cellNetCost u σ r)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := G ∅)
    · exact Eventually.of_forall fun D => ((hc D).mono hsub).aestronglyMeasurable measurableSet_uIoc
    · exact Eventually.of_forall fun D => Eventually.of_forall fun r _ => hdom D r
    · exact hi
    · exact Eventually.of_forall fun r _ => htend r
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at hi ⊢
    refine hi.mono' ?_ (Eventually.of_forall fun r =>
      le_of_tendsto (htend r).norm (Eventually.of_forall fun D => hdom D r))
    exact (AEMeasurable.iInf (fun D =>
      ((hc D).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc)).aestronglyMeasurable
  · exact ge_of_tendsto ((lim.const_add (cellHalfEnergy u s)).pow 2)
      (Eventually.of_forall fun D => periodic_cumulative_net hs hn hδ hσ hs₀ hst D)

/-- The all-mode infimum is the actual projected cost minus the
inverse-frequency residual, clipped only after summation. -/
theorem cellNetCost_eq
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {r σ : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ) :
    let U := cellSpectrum (fun x => euclideanVelocity u (r,x))
    let F := periodicLambForce cellSolenoidal u r
    let H := fun k => heatRemainder σ (cellFrequency k) (U k) (F k)
    Summable H ∧ cellNetCost u σ r = max 0 ((cellForceCost u r - ∑' k, H k) / σ) := by
  intro U F H
  have hv := eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime
    hs.velocity_smooth) hr
  have hw := eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime
    (vorticity_smoothOnNonnegativeTime hs)) hr
  have hf : Summable fun k => (cellFrequency k)⁻¹ * ‖F k‖^2 :=
    (projected_cell_force cellSolenoidal cellFrequency cellFrequency_inverse_bound
      (cellLamb_continuous hv.continuous hw.continuous)).1
  have h₃ := cellSpectrum_frequency_summable hv
    (euclideanVelocity_unitPeriods hs.velocity_periodic hr) (p := 3) (by decide)
  have hH : Summable H := by
    apply ((hf.mul_left 2).add (h₃.mul_left (2 * σ^2))).of_nonneg_of_le
    · exact fun k => mul_nonneg (cellFrequency_inverse_bound k).1 (sq_nonneg _)
    · intro k
      let l := cellFrequency k
      change l⁻¹ * ‖F k - (σ * l^2) • U k‖^2 ≤
        2 * (l⁻¹ * ‖F k‖^2) + 2 * σ^2 * (l^3 * ‖U k‖^2)
      have hl : 0 ≤ l := norm_nonneg _
      rcases hl.eq_or_lt with e|h
      · simp [← e]
      have h1 := norm_sub_le (F k) ((σ * l^2) • U k)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ σ * l^2)] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      field_simp
      rw [mul_comm σ (l^2)] at h2
      nlinarith only [h2, sq_nonneg (‖F k‖ - σ * l^2 * ‖U k‖)]
  refine ⟨hH, ?_⟩
  have lim : Tendsto (fun D => cellNetRate u σ D r) atTop (𝓝 (cellNetCost u σ r)) :=
    tendsto_atTop_ciInf (cellNetRate_antitone u hσ r)
      ⟨0, forall_mem_range.mpr (fun _ => le_max_left _ _)⟩
  have ls : Tendsto (fun D : Finset (Fin 3 → ℤ) => ∑ k ∈ D, H k)
      atTop (𝓝 (∑' k, H k)) := hH.hasSum
  exact tendsto_nhds_unique lim (tendsto_const_nhds.max
    ((ls.const_sub (cellForceCost u r)).div_const σ))


/-- Positive net work from the modes outside the chosen finite set. -/
def cellTailNetCost (u : VelocityEvolution) (σ : ℝ)
    (S : Finset (Fin 3 → ℤ)) (r : ℝ) : ℝ :=
  max 0 ((∑' k, if k ∈ S then 0 else
    (cellFrequency k)⁻¹ * ‖periodicLambForce cellSolenoidal u r k‖^2 -
      heatRemainder σ (cellFrequency k)
        (cellSpectrum (fun x => euclideanVelocity u (r,x)) k)
        (periodicLambForce cellSolenoidal u r k)) / σ)

theorem cellTailNetCost_aemeasurable
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    (σ : ℝ) (S : Finset (Fin 3 → ℤ)) {T : ℝ} :
    AEMeasurable (cellTailNetCost u σ S) (volume.restrict (Icc 0 T)) := by
  unfold cellTailNetCost
  refine aemeasurable_const.max ((AEMeasurable.tsum ?_).div_const σ)
  intro k
  by_cases hk : k ∈ S
  · simp only [ite_eq_left hk]
    exact aemeasurable_const
  · simp only [ite_eq_right hk]
    have hv : ContinuousOn (euclideanVelocity u) (slab 0 T) :=
      (euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth).continuousOn.mono
        (fun _ hz => ⟨hz.1.1, hz.2⟩)
    have hf : ContinuousOn (fun r => periodicLambForce cellSolenoidal u r k) (Icc 0 T) :=
      (cellSolenoidal k).starProjection.continuous.comp_continuousOn
        (cellSpectrum_continuousOn (cellLamb_continuousOn hs (le_refl (0 : ℝ)) T) k)
    have hd := (continuousOn_const (c := σ * cellFrequency k^2)).smul
      (cellSpectrum_continuousOn hv k)
    have hχ : ContinuousOn (fun _ : ℝ => (cellFrequency k)⁻¹) (Icc 0 T) := continuousOn_const
    exact ((hχ.mul (hf.norm.pow 2)).sub (hχ.mul ((hf.sub hd).norm.pow 2))).aemeasurable
      measurableSet_Icc

/-- A pointwise upper bound on the squared heat remainder at any frequency. -/
theorem heatRemainder_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ l : ℝ) (hl : 0 ≤ l) (u f : E) :
    heatRemainder σ l u f ≤ 2 * (l⁻¹ * ‖f‖^2) + 2 * σ^2 * (l^3 * ‖u‖^2) := by
  have hsq : ‖f - (σ * l^2) • u‖^2 ≤ 2 * ‖f‖^2 + 2 * ‖(σ * l^2) • u‖^2 := by
    have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le f ((σ * l^2) • u)) 2
    have hn := sq_nonneg (‖f‖ - ‖(σ * l^2) • u‖)
    nlinarith only [ht, hn]
  have hw := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hl)
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hw
  by_cases hz : l = 0
  · simp [hz, heatRemainder]
  have he : l⁻¹ * (2 * ‖f‖^2 + 2 * ((σ * l^2)^2 * ‖u‖^2)) =
      2 * (l⁻¹ * ‖f‖^2) + 2 * σ^2 * (l^3 * ‖u‖^2) := by
    field_simp
  exact hw.trans_eq he

/-- The signed heat cost has a sharper absolute bound since its positive
part never exceeds the weighted force. -/
theorem abs_heatCost_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ l : ℝ) (hl : 0 ≤ l) (u f : E) :
    |l⁻¹ * ‖f‖^2 - heatRemainder σ l u f| ≤
      l⁻¹ * ‖f‖^2 + 2 * σ^2 * (l^3 * ‖u‖^2) := by
  have h := heatRemainder_le σ l hl u f
  have h₀ : 0 ≤ heatRemainder σ l u f :=
    mul_nonneg (inv_nonneg.mpr hl) (sq_nonneg _)
  have hδ : 0 ≤ 2 * σ^2 * (l^3 * ‖u‖^2) := by positivity
  exact abs_le.mpr ⟨by linarith only [h], by linarith only [h₀, hδ]⟩

private theorem cellEnergy_continuousOn
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (T : ℝ) :
    ContinuousOn (unitCellKineticEnergy u) (Icc 0 T) := by
  have hu := euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth
  have hslab : ContDiffOn ℝ ∞ (euclideanVelocity u) (slab 0 T) :=
    hu.mono (fun _ hx => ⟨hx.1.1, hx.2⟩)
  have hzero : ContDiffOn ℝ ∞ (0 : EVelocityField) (slab 0 T) := contDiffOn_const
  exact (energy_continuousOn hslab hzero).const_mul (1 / 2 : ℝ)

/-- Exact time budget for dissipation weighted by kinetic energy. -/
theorem unitCell_energy_square_dissipation_identity
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    {T : ℝ} (ht : 0 ≤ T) :
    (∫ r in (0 : ℝ)..T, 2 * unitCellKineticEnergy u r * unitCellDissipation u r) =
      (unitCellKineticEnergy u 0 ^ 2 - unitCellKineticEnergy u T ^ 2) / ν := by
  let E := unitCellKineticEnergy u
  let D := unitCellDissipation u
  have hE : ContinuousOn E (Icc 0 T) := cellEnergy_continuousOn hs T
  have hd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) T) :
      HasDerivWithinAt (fun q => E q ^ 2) (-ν * (2 * E r * D r)) (Ioi r) r := by
    have h := ((unitCellKineticEnergy_hasDerivAt hs hr.1).pow 2).hasDerivWithinAt (s := Ioi r)
    convert h using 1
    dsimp only [E, D]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hint : IntervalIntegrable (fun r => -ν * (2 * E r * D r)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul ((hE.const_mul 2).mul (unitCellDissipation_continuousOn hs T))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht (hE.pow 2) hd hint
  rw [intervalIntegral.integral_const_mul] at hftc
  change -ν * (∫ r in (0 : ℝ)..T, 2 * E r * D r) = E T ^ 2 - E 0 ^ 2 at hftc
  apply (eq_div_iff hn.ne').mpr
  change (∫ r in (0 : ℝ)..T, 2 * E r * D r) * ν = E 0 ^ 2 - E T ^ 2
  linarith only [hftc]

/-- A vector Fourier coefficient has norm at most the physical integral
of the vector norm. The phase has unit modulus in every mode. -/
theorem norm_cellSpectrum_le_cubeIntegral_norm {g : ESpace → ESpace}
    (hg : Continuous g) (k : Fin 3 → ℤ) :
    ‖cellSpectrum g k‖ ≤ cubeIntegral (fun x => ‖g x‖) := by
  let a := fun x : ESpace => (WithLp.toLp 2 (fun i => (g x i : ℂ)) :
    EuclideanSpace ℂ (Fin 3))
  let c := fun x => Complex.exp (unitCellFourierPhase k x)
  have ha : Continuous a := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp hg))
  have hc : Continuous c := Complex.continuous_exp.comp (unitCellFourierPhase k).continuous
  have hca : Continuous (fun x => c x • a x) := hc.smul ha
  have he : cellSpectrum g k = cubeIntegral (fun x => c x • a x) := by
    ext i
    have hi := (EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm
      (integrable_cube hca)
    change unitCellFourierCoeff (fun x => (g x i : ℂ)) k = _
    rw [unitCellFourierCoeff_eq_cubeIntegral]
    exact hi
  have hnorm (x : ESpace) : ‖a x‖ = ‖g x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2, a, Complex.norm_real]
  have hphase (x : ESpace) : (unitCellFourierPhase k x).re = 0 := by
    simp only [unitCellFourierPhase, sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
      Complex.intCast_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
      Complex.im_ofNat, mul_zero, zero_mul, sub_zero, neg_zero,
      add_zero, zero_add, Finset.sum_const_zero]
  calc
    ‖cellSpectrum g k‖ = ‖cubeIntegral (fun x => c x • a x)‖ := congrArg norm he
    _ ≤ cubeIntegral (fun x => ‖c x • a x‖) := norm_integral_le_integral_norm _
    _ = cubeIntegral (fun x => ‖g x‖) := by
      congr 1
      funext x
      rw [norm_smul, show ‖c x‖ = 1 by simp [c, Complex.norm_exp, hphase], one_mul, hnorm]

/-- Cauchy–Schwarz for the physical cube, using its finite restricted measure. -/
private theorem cubeIntegral_norm_mul_le {v w : ESpace → ESpace}
    (hv : Continuous v) (hw : Continuous w) :
    cubeIntegral (fun x => ‖v x‖ * ‖w x‖) ≤
      Real.sqrt (cubeIntegral (fun x => ‖v x‖ ^ 2)) *
      Real.sqrt (cubeIntegral (fun x => ‖w x‖ ^ 2)) := by
  let f := fun y => ‖v (toSpace y)‖
  let g := fun y => ‖w (toSpace y)‖
  have hfm : AEStronglyMeasurable f cubeMeasure :=
    (hv.comp toSpace.continuous).norm.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g cubeMeasure :=
    (hw.comp toSpace.continuous).norm.aestronglyMeasurable
  have hf2 : Integrable (fun y => f y ^ 2) cubeMeasure := integrable_cube (hv.norm.pow 2)
  have hg2 : Integrable (fun y => g y ^ 2) cubeMeasure := integrable_cube (hw.norm.pow 2)
  have hpq : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have hmemf : MemLp f 2 cubeMeasure := (memLp_two_iff_integrable_sq hfm).mpr hf2
  have hmemg : MemLp g 2 cubeMeasure := (memLp_two_iff_integrable_sq hgm).mpr hg2
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := cubeMeasure) hpq
    (f := f) (g := g) (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa using hmemf) (by simpa using hmemg)
  simpa only [cubeIntegral, Real.sqrt_eq_rpow, Real.rpow_two, one_div, f, g] using key

/-- Each projected Lamb mode is bounded by the kinetic and enstrophy
energies with the full vector norm on the physical cube. -/
theorem periodicLamb_mode_square_le_energy_dissipation
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin 3 → ℤ) :
    ‖periodicLambForce cellSolenoidal u t k‖ ^ 2 ≤
      2 * unitCellKineticEnergy u t * unitCellDissipation u t := by
  let v := fun x => euclideanVelocity u (t,x)
  let w := fun x => euclideanVorticity u (t,x)
  let g := fun x => cellLamb (v x) (w x)
  have hv : ContDiff ℝ ∞ v := eFutureSpatialSlice_contDiff
    (euclideanVelocity_smoothOnNonnegativeTime hs.velocity_smooth) ht
  have hw : ContDiff ℝ ∞ w := eFutureSpatialSlice_contDiff
    (euclideanVelocity_smoothOnNonnegativeTime (vorticity_smoothOnNonnegativeTime hs)) ht
  have hg : Continuous g := cellLamb_continuous hv.continuous hw.continuous
  have hprod : cubeIntegral (fun x => ‖g x‖) ≤ cubeIntegral (fun x => ‖v x‖ * ‖w x‖) := by
    apply cubeIntegral_mono hg.norm (hv.continuous.norm.mul hw.continuous.norm)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    change ‖cellLamb (v x) (w x)‖ ^ 2 ≤ (‖v x‖ * ‖w x‖) ^ 2
    rw [cellLamb_square, mul_pow]
    exact sub_le_self _ (sq_nonneg _)
  have hP : ‖periodicLambForce cellSolenoidal u t k‖ ≤ ‖cellSpectrum g k‖ := by
    simpa only [periodicLambForce, g, v, w, one_mul] using
      (cellSolenoidal k).starProjection.le_of_opNorm_le
        (cellSolenoidal k).starProjection_norm_le (cellSpectrum g k)
  have hcs := cubeIntegral_norm_mul_le hv.continuous hw.continuous
  have h := hP.trans ((norm_cellSpectrum_le_cubeIntegral_norm hg k).trans (hprod.trans hcs))
  have he : cubeIntegral (fun x => ‖v x‖ ^ 2) = 2 * unitCellKineticEnergy u t := by
    simp [unitCellKineticEnergy, energy, v]
  have hd : cubeIntegral (fun x => ‖w x‖ ^ 2) = unitCellDissipation u t := by
    rw [unitCellDissipation_eq_twice_enstrophy u t hv
      (euclideanVelocity_unitPeriods hs.velocity_periodic ht)
      (euclidean_spatialDivergence_zero hs ht)]
    simp [unitCellEnstrophy, energy, w]
  have he₀ : 0 ≤ cubeIntegral (fun x => ‖v x‖ ^ 2) := cubeIntegral_nonneg fun _ => sq_nonneg _
  have hd₀ : 0 ≤ cubeIntegral (fun x => ‖w x‖ ^ 2) := cubeIntegral_nonneg fun _ => sq_nonneg _
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt he₀, Real.sq_sqrt hd₀, he, hd] at h'
  exact h'

private theorem signed_tail_split {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (q : ι → ℝ) (hq : Summable q) :
    Summable (fun k => if k ∈ S then 0 else q k) ∧
    (∑' k, if k ∈ S then 0 else q k) = (∑' k, q k) - ∑ k ∈ S, q k := by
  let a := fun k => if k ∈ S then q k else 0
  have ha : HasSum a (∑ k ∈ S, q k) := by
    have h : HasSum a (∑ k ∈ S, a k) :=
      hasSum_sum_of_ne_finset_zero (fun k hk => by simp [a,hk])
    simpa only [Finset.sum_congr rfl (show ∀ k ∈ S, a k = q k from
      fun k hk => ite_eq_left hk)] using h
  have h : HasSum (fun k => if k ∈ S then 0 else q k) ((∑' k, q k) - ∑ k ∈ S, q k) := by
    convert hq.hasSum.sub ha using 1
    funext k
    by_cases hk : k ∈ S <;> simp [a,hk]
  exact ⟨h.summable,h.tsum_eq⟩

/-- ReLU is firmly nonexpansive. The squared discrepancy actually
discarded is the square of the difference of negative parts. -/
theorem relu_error_budget (x y : ℝ) :
    (max 0 x - max 0 y)^2 + (max 0 (-x) - max 0 (-y))^2 ≤ (x-y)^2 := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · simp [max_eq_right hx,max_eq_right hy,max_eq_left (neg_nonpos.mpr hx),
      max_eq_left (neg_nonpos.mpr hy)]
  · rw [max_eq_right hx,max_eq_left hy,max_eq_left (neg_nonpos.mpr hx),
      max_eq_right (neg_nonneg.mpr hy)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx hy]
  · rw [max_eq_left hx,max_eq_right hy,max_eq_right (neg_nonneg.mpr hx),
      max_eq_left (neg_nonpos.mpr hy)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hy]
  · rw [max_eq_left hx,max_eq_left hy,max_eq_right (neg_nonneg.mpr hx),
      max_eq_right (neg_nonneg.mpr hy)]
    ring_nf
    exact le_rfl

private theorem clipped_tail_diff {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (q : ι → ℝ) (hq : Summable q) {σ : ℝ} (hσ : 0 < σ) :
    |max 0 ((∑' k, q k) / σ) -
     max 0 ((∑' k, if k ∈ S then 0 else q k) / σ)| ≤
      (∑ k ∈ S, |q k|) / σ := by
  have he := (signed_tail_split S q hq).2
  rw [he, sub_div]
  have hb : |(∑ k ∈ S, q k) / σ| ≤ (∑ k ∈ S, |q k|) / σ := by
    rw [abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hσ.le
  apply le_trans _ hb
  generalize (∑' k, q k) / σ = x
  generalize (∑ k ∈ S, q k) / σ = y
  have h := relu_error_budget x (x - y)
  rw [sub_sub_cancel] at h
  exact sq_le_sq.mp ((le_add_of_nonneg_right (sq_nonneg _)).trans h)

private theorem tail_point
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {r σ K : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ) (hK : 0 ≤ K)
    (S : Finset (Fin 3 → ℤ)) (hS : ∀ k ∈ S, cellFrequency k ≤ K)
    (hlow : ∀ k, ‖periodicLambForce cellSolenoidal u r k‖^2 ≤
        2 * unitCellKineticEnergy u r * unitCellDissipation u r) :
    |cellNetCost u σ r - cellTailNetCost u σ S r| ≤
      ((∑ k ∈ S, (cellFrequency k)⁻¹) / σ) *
        (2 * unitCellKineticEnergy u r * unitCellDissipation u r) +
        (2 * σ * K) * unitCellDissipation u r := by
  let U := cellSpectrum (fun x => euclideanVelocity u (r,x))
  let F := periodicLambForce cellSolenoidal u r
  let H := fun k => heatRemainder σ (cellFrequency k) (U k) (F k)
  let f := fun k => (cellFrequency k)⁻¹ * ‖F k‖^2
  have hv := eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime
    hs.velocity_smooth) hr
  have hw := eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime
    (vorticity_smoothOnNonnegativeTime hs)) hr
  have hf : Summable f :=
    (projected_cell_force cellSolenoidal cellFrequency cellFrequency_inverse_bound
      (cellLamb_continuous hv.continuous hw.continuous)).1
  obtain ⟨hH,he⟩ := cellNetCost_eq hs hr hσ
  have hgrad : HasSum (fun k => cellFrequency k ^ 2 * ‖U k‖^2) (unitCellDissipation u r) :=
    cellSpectrum_gradient_hasSum hv (euclideanVelocity_unitPeriods hs.velocity_periodic hr)
  have hg := (hgrad.summable.sum_le_tsum S
    (fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq hgrad.tsum_eq
  rw [he]
  change |max 0 (((∑' k, f k) - ∑' k, H k) / σ) - _| ≤ _
  rw [← hf.tsum_sub hH]
  refine (clipped_tail_diff S (fun k => f k - H k) (hf.sub hH) hσ).trans ?_
  let M := 2 * unitCellKineticEnergy u r * unitCellDissipation u r
  have h : (∑ k ∈ S, |f k - H k|) ≤ ∑ k ∈ S,
      ((cellFrequency k)⁻¹ * M + (2 * σ^2 * K) * (cellFrequency k^2 * ‖U k‖^2)) := by
    apply Finset.sum_le_sum
    intro k hk
    refine (abs_heatCost_le σ (cellFrequency k) (norm_nonneg _) (U k) (F k)).trans ?_
    apply add_le_add (mul_le_mul_of_nonneg_left (hlow k) (cellFrequency_inverse_bound k).1)
    rw [pow_succ (cellFrequency k) 2]
    linarith only [mul_le_mul_of_nonneg_left (hS k hk)
      (show 0 ≤ 2 * σ^2 * cellFrequency k^2 * ‖U k‖^2 by positivity)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h
  apply (div_le_iff₀ hσ).mpr
  rw [div_mul_eq_mul_div, add_mul, div_mul_cancel₀ _ hσ.ne']
  unfold M at h
  linarith only [h, mul_le_mul_of_nonneg_left hg (show 0 ≤ 2 * σ^2 * K by positivity)]

/-- Integrated comparison with the independently defined signed tail.
The error is bounded uniformly in the horizon, with terminal energy credit. -/
theorem cumulative_tail_comparison
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    {T σ K : ℝ} (ht : 0 ≤ T) (hσ : 0 < σ) (hδ : 0 < 2 * ν - σ)
    (hK : 0 ≤ K) (S : Finset (Fin 3 → ℤ)) (hS : ∀ k ∈ S, cellFrequency k ≤ K) :
    let E := unitCellKineticEnergy u
    IntervalIntegrable (cellTailNetCost u σ S) volume 0 T ∧
    |(∫ r in (0:ℝ)..T, cellNetCost u σ r) -
      (∫ r in (0:ℝ)..T, cellTailNetCost u σ S r)| ≤
      ((∑ k ∈ S, (cellFrequency k)⁻¹) / σ) * ((E 0 ^ 2 - E T ^ 2) / ν) +
        (2 * σ * K) * ((E 0 - E T) / ν) := by
  intro E
  let D := unitCellDissipation u
  let W := (∑ k ∈ S, (cellFrequency k)⁻¹) / σ
  let B := cellNetCost u σ
  let G := cellTailNetCost u σ S
  let A := fun r => W * (2 * E r * D r) + (2 * σ * K) * D r
  have hp (r) (hr : r ∈ Icc (0:ℝ) T) : |B r - G r| ≤ A r :=
    tail_point hs hr.1 hσ hK S hS (periodicLamb_mode_square_le_energy_dissipation hs hr.1)
  have hB : IntervalIntegrable B volume 0 T := by
    have h := (periodic_cumulative_all_modes hs hn hδ
      (by linarith : 0 < 2 * ν - (2 * ν - σ)) le_rfl ht).1
    rwa [show 2 * ν - (2 * ν - σ) = σ by ring] at h
  have hE : ContinuousOn E (Icc 0 T) := cellEnergy_continuousOn hs T
  have hD : ContinuousOn D (Icc 0 T) := unitCellDissipation_continuousOn hs T
  have hi : IntervalIntegrable (fun r => W * (2 * E r * D r)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul ((continuousOn_const.mul hE).mul hD)
  have hj : IntervalIntegrable (fun r => (2 * σ * K) * D r) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul hD
  have hA : IntervalIntegrable A volume 0 T := hi.add hj
  have hG : IntervalIntegrable G volume 0 T := by
    have h := hB.add hA
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht] at h ⊢
    refine h.mono' (cellTailNetCost_aemeasurable hs σ S).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ G r from le_max_left _ _)]
    change G r ≤ B r + A r
    linarith only [(abs_le.mp (hp r hr)).1]
  refine ⟨hG, ?_⟩
  have hb : |(∫ r in (0:ℝ)..T, B r) - (∫ r in (0:ℝ)..T, G r)| ≤
      ∫ r in (0:ℝ)..T, A r := by
    apply abs_le.mpr
    have h₁ := intervalIntegral.integral_mono_on_of_le_Ioo ht hG (hB.add hA)
      (fun r hr => show G r ≤ B r + A r by
        linarith only [(abs_le.mp (hp r (Ioo_subset_Icc_self hr))).1])
    have h₂ := intervalIntegral.integral_mono_on_of_le_Ioo ht hB (hG.add hA)
      (fun r hr => show B r ≤ G r + A r by
        linarith only [(abs_le.mp (hp r (Ioo_subset_Icc_self hr))).2])
    rw [intervalIntegral.integral_add hB hA] at h₁
    rw [intervalIntegral.integral_add hG hA] at h₂
    constructor <;> linarith only [h₁,h₂]
  have he : (∫ r in (0:ℝ)..T, D r) = (E 0 - E T) / ν := by
    rw [eq_div_iff hn.ne']
    unfold E D
    linarith only [unitCell_energy_dissipation_identity hs ht]
  unfold A at hb
  rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, he] at hb
  have hm : (∫ r in (0:ℝ)..T, 2 * E r * D r) = (E 0^2 - E T^2) / ν :=
    unitCell_energy_square_dissipation_identity hs hn ht
  rw [hm] at hb
  exact hb

/-- A one-sided high-frequency work condition. A mode may have arbitrarily
large forcing orthogonal to its velocity. Only the parallel work enters. -/
def highModeWorkBound (u : VelocityEvolution) (σ C : ℝ)
    (S : Finset (Fin 3 → ℤ)) (r : ℝ) : Prop :=
  ∀ k ∉ S, let U := cellSpectrum (fun x => euclideanVelocity u (r,x)) k
           2 * ⟪periodicLambForce cellSolenoidal u r k, U⟫_ℝ ≤
             (σ * cellFrequency k ^ 2 + C * cellFrequency k) * ‖U‖^2

private theorem high_work_mode {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u f : E) {σ C l : ℝ} (hl : 0 ≤ l)
    (hw : 2 * ⟪f,u⟫_ℝ ≤ (σ * l^2 + C * l) * ‖u‖^2) (hσ : 0 < σ) :
    l⁻¹ * ‖f‖^2 - heatRemainder σ l u f ≤ σ * C * (l^2 * ‖u‖^2) := by
  have h := mode_heat_identity σ σ l u f
  rw [show 2 * σ - σ = σ by ring, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h
  linarith only [h, mul_le_mul_of_nonneg_left hw (mul_nonneg hσ.le hl)]

private theorem cellNetCost_of_high_work
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {r σ C : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ) (hC : 0 ≤ C)
    (S : Finset (Fin 3 → ℤ)) (hw : highModeWorkBound u σ C S r) :
    cellNetCost u σ r ≤ ((∑ k ∈ S, (cellFrequency k)⁻¹) / σ) *
        (2 * unitCellKineticEnergy u r * unitCellDissipation u r) +
        C * unitCellDissipation u r := by
  let U := cellSpectrum (fun x => euclideanVelocity u (r,x))
  let F := periodicLambForce cellSolenoidal u r
  let H := fun k => heatRemainder σ (cellFrequency k) (U k) (F k)
  let f := fun k => (cellFrequency k)⁻¹ * ‖F k‖^2
  let D := unitCellDissipation u r
  let M := 2 * unitCellKineticEnergy u r * D
  let a := fun k => if k ∈ S then (cellFrequency k)⁻¹ * M else 0
  have ha : HasSum a ((∑ k ∈ S, (cellFrequency k)⁻¹) * M) := by
    have h : HasSum a (∑ k ∈ S, a k) := hasSum_sum_of_ne_finset_zero (fun k hk => by simp [a,hk])
    rw [Finset.sum_mul]
    simpa only [Finset.sum_congr rfl (show ∀ k ∈ S, a k = (cellFrequency k)⁻¹ * M from
      fun k hk => ite_eq_left hk)] using h
  have hv := eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime
    hs.velocity_smooth) hr
  have hω := eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime
    (vorticity_smoothOnNonnegativeTime hs)) hr
  have hf : Summable f :=
    (projected_cell_force cellSolenoidal cellFrequency cellFrequency_inverse_bound
      (cellLamb_continuous hv.continuous hω.continuous)).1
  have hgrad : HasSum (fun k => cellFrequency k ^ 2 * ‖U k‖^2) D :=
    cellSpectrum_gradient_hasSum hv (euclideanVelocity_unitPeriods hs.velocity_periodic hr)
  obtain ⟨hH,he⟩ := cellNetCost_eq hs hr hσ
  have hbound : (∑' k, f k) - ∑' k, H k ≤ (∑ k ∈ S, (cellFrequency k)⁻¹) * M + σ * C * D := by
    refine hasSum_le ?_ (hf.hasSum.sub hH.hasSum) (ha.add (hgrad.mul_left (σ * C)))
    intro k
    change f k - H k ≤ a k + σ * C * (cellFrequency k ^ 2 * ‖U k‖^2)
    by_cases hk : k ∈ S
    · rw [show a k = _ from ite_eq_left hk]
      have h₀ : 0 ≤ H k := mul_nonneg (cellFrequency_inverse_bound k).1 (sq_nonneg _)
      exact le_trans (sub_le_self _ h₀) (le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left (periodicLamb_mode_square_le_energy_dissipation hs hr k)
          (cellFrequency_inverse_bound k).1) (by positivity))
    · simp only [a, ite_eq_right hk, zero_add]
      exact high_work_mode (U k) (F k) (norm_nonneg _) (hw k hk) hσ
  rw [he]
  apply max_le
  · exact add_nonneg (mul_nonneg (div_nonneg (Finset.sum_nonneg fun k _ =>
      (cellFrequency_inverse_bound k).1) hσ.le) (mul_nonneg
      (mul_nonneg (by norm_num) (unitCellKineticEnergy_nonneg _ _)) (unitCellDissipation_nonneg _ _)))
      (mul_nonneg hC (unitCellDissipation_nonneg _ _))
  · rw [div_le_iff₀ hσ, div_mul_eq_mul_div, add_mul, div_mul_cancel₀ _ hσ.ne']
    exact hbound.trans_eq (by unfold M D; ring)

/-- A horizon-independent budget. The high-mode hypothesis only restricts
instantaneous signed work outside a finite exceptional set. -/
theorem uniform_cumulative_net_of_high_work
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    {σ C : ℝ} (hσ : 0 < σ) (hδ : 0 < 2 * ν - σ) (hC : 0 ≤ C)
    (S : Finset (Fin 3 → ℤ)) {T : ℝ} (ht : 0 ≤ T)
    (hw : ∀ r ∈ Ioo (0:ℝ) T, highModeWorkBound u σ C S r) :
    let E := unitCellKineticEnergy u
    let W := (∑ k ∈ S, (cellFrequency k)⁻¹) / σ
    (∫ r in (0:ℝ)..T, cellNetCost u σ r) ≤
      W * ((E 0 ^ 2 - E T ^ 2) / ν) + C * ((E 0 - E T) / ν) ∧
    (∫ r in (0:ℝ)..T, cellNetCost u σ r) ≤ W * (E 0 ^ 2 / ν) + C * (E 0 / ν) := by
  intro E W
  let D := unitCellDissipation u
  have hB := (periodic_cumulative_all_modes hs hn hδ
    (by linarith : 0 < 2 * ν - (2 * ν - σ)) le_rfl ht).1
  rw [show 2 * ν - (2 * ν - σ) = σ by ring] at hB
  have hc := cellEnergy_continuousOn hs T
  have hd : ContinuousOn D (Icc 0 T) := unitCellDissipation_continuousOn hs T
  have hi : IntervalIntegrable (fun r => W * (2 * E r * D r)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul ((continuousOn_const.mul hc).mul hd)
  have hj : IntervalIntegrable (fun r => C * D r) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul hd
  have h := intervalIntegral.integral_mono_on_of_le_Ioo ht hB (hi.add hj)
    (fun r hr => cellNetCost_of_high_work hs hr.1.le hσ hC S (hw r hr))
  have hm : (∫ r in (0:ℝ)..T, 2 * E r * D r) = (E 0^2 - E T^2) / ν :=
    unitCell_energy_square_dissipation_identity hs hn ht
  have he : (∫ r in (0:ℝ)..T, D r) = (E 0 - E T) / ν := by
    rw [eq_div_iff hn.ne']
    unfold E D
    linarith only [unitCell_energy_dissipation_identity hs ht]
  rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hm, he] at h
  have hW : 0 ≤ W := div_nonneg (Finset.sum_nonneg fun k _ =>
    (cellFrequency_inverse_bound k).1) hσ.le
  exact ⟨h,h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sub_le_self _ (sq_nonneg _)) hn.le) hW)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sub_le_self _ (unitCellKineticEnergy_nonneg u T)) hn.le) hC))⟩

/-- Uniform cumulative control is equivalent to control of the signed
tail after deleting any fixed finite set of frequencies. -/
theorem uniform_cumulative_net_iff_tail
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    {σ K : ℝ} (hσ : 0 < σ) (hδ : 0 < 2 * ν - σ)
    (hK : 0 ≤ K) (S : Finset (Fin 3 → ℤ)) (hS : ∀ k ∈ S, cellFrequency k ≤ K)
    (horizons : Set ℝ) :
    (∃ M : ℝ, ∀ T ∈ horizons, 0 ≤ T → (∫ r in (0:ℝ)..T, cellNetCost u σ r) ≤ M) ↔
    (∃ M : ℝ, ∀ T ∈ horizons, 0 ≤ T → (∫ r in (0:ℝ)..T, cellTailNetCost u σ S r) ≤ M) := by
  let E := unitCellKineticEnergy u
  let W := (∑ k ∈ S, (cellFrequency k)⁻¹) / σ
  let A := W * (E 0 ^ 2 / ν) + 2 * σ * K * (E 0 / ν)
  have hW : 0 ≤ W := div_nonneg (Finset.sum_nonneg fun k _ =>
    (cellFrequency_inverse_bound k).1) hσ.le
  have h (T) (ht : 0 ≤ T) :
      |(∫ r in (0:ℝ)..T, cellNetCost u σ r) -
       (∫ r in (0:ℝ)..T, cellTailNetCost u σ S r)| ≤ A := by
    refine (cumulative_tail_comparison hs hn ht hσ hδ hK S hS).2.trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sub_le_self _ (sq_nonneg _)) hn.le) hW)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (sub_le_self _ (unitCellKineticEnergy_nonneg u T)) hn.le) (by positivity))
  constructor
  · rintro ⟨M,hM⟩
    exact ⟨M+A,fun T hT ht => by linarith only [hM T hT ht, (abs_le.mp (h T ht)).1]⟩
  · rintro ⟨M,hM⟩
    exact ⟨M+A,fun T hT ht => by linarith only [hM T hT ht, (abs_le.mp (h T ht)).2]⟩


/-- Price a cubic growth envelope in dissipated energy. The error q can
be signed. Only its running integral, including earlier savings, matters.
The logarithm controls the squared enstrophy up to the first exhausted
budget, without requiring a positive lower bound on Z. -/
theorem transient_log_budget {Z P q : ℝ → ℝ} {T a C R : ℝ}
    (ht : 0 ≤ T) (ha : 0 < a) (hC : 0 < C)
    (hc : ContinuousOn Z (Icc 0 T)) (hz : ∀ t, 0 ≤ Z t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt Z (P t) t)
    (hi : IntegrableOn q (Icc 0 T))
    (hp : ∀ t ∈ Ioo 0 T, P t ≤ (C * Z t + q t) * (a + Z t)^2)
    (hq : ∀ t ∈ Icc 0 T, (∫ r in (0:ℝ)..t, q r) ≤ R)
    (hgap : C * (∫ r in (0:ℝ)..T, Z r) < (a + Z 0)⁻¹ - R ∨
      (0 < (a + Z 0)⁻¹ - R ∧ 2 * C * T < ((a + Z 0)⁻¹ - R)^2)) :
    let b := (a + Z 0)⁻¹ - R
    let g := fun t => b - C * (∫ r in (0:ℝ)..t, Z r)
    (∀ t ∈ Icc 0 T, a + Z t ≤ (g t)⁻¹) ∧
    C * (∫ r in (0:ℝ)..T, Z r ^ 2 + a * Z r) ≤ Real.log b - Real.log (g T) := by
  intro b g
  have hv (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun y => -(a+y)⁻¹) (((a + x)^2)⁻¹) x := by
    have d := (((hasDerivAt_id' x).const_add a).inv (by linarith : a+x ≠ 0)).neg
    rw [neg_div, neg_neg, one_div] at d
    exact d
  have recip (t) (h : t ∈ Icc 0 T) : g t ≤ (a + Z t)⁻¹ := by
    have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right h.2
    have H := transformed_growth_le (w := fun x => (a+x)^2)
      h.1 (hc.mono sub) hz (fun r hr => hd r ⟨hr.1, hr.2.trans_le h.2⟩)
      (fun x hx => by positivity) hv
      (((hc.const_mul C).integrableOn_Icc.add hi).mono_set sub)
      (fun r hr => hp r ⟨hr.1, hr.2.trans_le h.2⟩)
    have hq' : IntervalIntegrable q volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h.1]
      exact hi.mono_set (Ioc_subset_Icc_self.trans sub)
    dsimp only [Pi.add_apply] at H
    rw [intervalIntegral.integral_add (((hc.const_mul C).mono sub).intervalIntegrable_of_Icc h.1)
      hq', intervalIntegral.integral_const_mul] at H
    unfold g b
    linarith only [H, hq t h]
  have prim : ContinuousOn (fun r => ∫ x in (0:ℝ)..r, Z x) (Icc 0 T) ∧
      ∀ r ∈ Ioo 0 T, HasDerivAt (fun t => ∫ x in (0:ℝ)..t, Z x) (Z r) r := by
    simpa only [zero_add] using slab_primitive hc 0
  have cg : ContinuousOn g (Icc 0 T) := continuousOn_const.sub (prim.1.const_mul C)
  have gapT : 0 < g T := by
    rcases hgap with h|⟨hb,htime⟩
    · exact sub_pos.mpr h
    have g0 : g 0 = b := by simp [g]
    by_contra! hn
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht cg
      (show (0:ℝ) ∈ Icc (g T) (g 0) from ⟨hn, g0.symm ▸ hb.le⟩)
    have cgn : ContinuousOn (fun t => -(g t)^2) (Icc 0 s) :=
      (ContinuousOn.neg (f := fun t => g t ^ 2) (ContinuousOn.pow (f := g) cg 2)).mono
        (Icc_subset_Icc_right hs.2)
    have boundSq := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
      (g := fun t => -(g t)^2) (g' := fun r => -(2 * g r * -(C * Z r)))
      (φ := fun _ => 2 * C) hs.1 cgn
      (fun r hr => by
        have dg : HasDerivAt g (-(C * Z r)) r :=
          ((prim.2 r ⟨hr.1,hr.2.trans_le hs.2⟩).const_mul C).const_sub b
        have d := (dg.pow 2).neg.hasDerivWithinAt (s := Ioi r)
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at d
        exact d)
      (continuousOn_const.integrableOn_Icc)
      (fun r hr => by
        have z := hz r
        have hz' : g r * Z r ≤ 1 := by
          refine (mul_le_mul_of_nonneg_right (recip r ⟨hr.1.le, hr.2.le.trans hs.2⟩) z).trans ?_
          rw [inv_mul_le_iff₀ (by positivity : 0 < a + Z r)]
          linarith
        linarith only [mul_le_mul_of_nonneg_left hz' hC.le])
    rw [he, g0, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at boundSq
    change 2 * C * T < b ^ 2 at htime
    linarith only [boundSq, htime, mul_le_mul_of_nonneg_left hs.2 hC.le]
  have gi (t) (h : t ∈ Icc 0 T) : 0 < g t := by
    have hm := intervalIntegral.integral_mono_interval (μ := volume) (f := Z)
      (a := 0) (b := t) (c := 0) (d := T) le_rfl h.1 h.2
      (Filter.Eventually.of_forall fun r => hz r) (hc.intervalIntegrable_of_Icc ht)
    exact lt_of_lt_of_le gapT (sub_le_sub_left (mul_le_mul_of_nonneg_left hm hC.le) b)
  have bound (t) (h : t ∈ Icc 0 T) : a + Z t ≤ (g t)⁻¹ :=
    (le_inv_comm₀ (by have := hz t; positivity : 0 < a + Z t) (gi t h)).mpr (recip t h)
  refine ⟨bound, ?_⟩
  have cl := cg.log (fun t h => (gi t h).ne')
  have hl := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (φ := fun r => -C * (Z r ^ 2 + a * Z r)) (g' := fun r => -(C * Z r) / g r) ht cl
    (fun r hr => ((((prim.2 r hr).const_mul C).const_sub b).log
      (gi r (Ioo_subset_Icc_self hr)).ne').hasDerivWithinAt)
    (((hc.pow 2).add (hc.const_mul a)).const_mul (-C)).integrableOn_Icc
    (fun r hr => by
      rw [div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_left (bound r (Ioo_subset_Icc_self hr))
        (mul_nonneg hC.le (hz r))
      linarith only [this])
  rw [intervalIntegral.integral_const_mul, show g 0 = b by simp [g]] at hl
  linarith only [hl]

private theorem cellEnstrophy_continuousOn
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (T : ℝ) :
    ContinuousOn (unitCellEnstrophy u) (Icc 0 T) := by
  have hew := euclideanVelocity_smoothOnNonnegativeTime (vorticity_smoothOnNonnegativeTime hs)
  have hws : ContinuousOn (euclideanVorticity u) (Icc 0 T ×ˢ (univ : Set ESpace)) :=
    hew.continuousOn.mono (by intro z hz; exact ⟨hz.1.1, Set.mem_univ _⟩)
  unfold unitCellEnstrophy energy
  simp only [sub_zero]
  have h1 : ContinuousOn (fun t => cubeIntegral (fun x => ‖euclideanVorticity u (t, x)‖ ^ 2))
      (Icc 0 T) :=
    cubeIntegral_continuousOn_Icc (F := fun z => ‖euclideanVorticity u z‖ ^ 2) (hws.norm.pow 2)
  exact ContinuousOn.mul (f := fun _ => (1 / 2 : ℝ)) continuousOn_const h1

/-- A transient estimate for actual periodic dynamics. The cubic comparison
is charged to measured energy loss. Both the signed strain defect q and
the net work defect f can include cancellations. No smallness of the
initial enstrophy is imposed. -/
theorem periodic_transient_net_budget
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    {T a C R A σ : ℝ} (ht : 0 ≤ T) (ha : 0 < a) (hC : 0 < C)
    (hA : 0 ≤ A) (hσ : 0 < σ) (hδ : 0 < 2 * ν - σ)
    {q f : ℝ → ℝ} (hi : IntegrableOn q (Icc 0 T)) (hf : IntegrableOn f (Icc 0 T))
    (hp : ∀ t ∈ Ioo 0 T,
      -4 * cubeIntegral (fun x => (strainAt (u t) (toNative x)).det) -
        ν * unitCellVorticityDissipation u t ≤
        (C * unitCellEnstrophy u t + q t) * (a + unitCellEnstrophy u t)^2)
    (hq : ∀ t ∈ Icc 0 T, (∫ r in (0:ℝ)..t, q r) ≤ R)
    (hw : ∀ t ∈ Ioo 0 T, cellNetCost u σ t ≤ A * unitCellEnstrophy u t ^ 2 + f t)
    (hgap : C * ((unitCellKineticEnergy u 0 - unitCellKineticEnergy u T) / (2 * ν)) <
      (a + unitCellEnstrophy u 0)⁻¹ - R ∨
      (0 < (a + unitCellEnstrophy u 0)⁻¹ - R ∧
       2 * C * T < ((a + unitCellEnstrophy u 0)⁻¹ - R)^2)) :
    let m := (unitCellKineticEnergy u 0 - unitCellKineticEnergy u T) / (2 * ν)
    let b := (a + unitCellEnstrophy u 0)⁻¹ - R
    a + unitCellEnstrophy u T ≤ (b - C * m)⁻¹ ∧
    (∫ r in (0:ℝ)..T, cellNetCost u σ r) ≤
      A * ((Real.log b - Real.log (b - C * m)) / C - a * m) +
        ∫ r in (0:ℝ)..T, f r := by
  intro m b
  let Z := unitCellEnstrophy u
  have hm : (∫ r in (0:ℝ)..T, Z r) = m := by
    unfold m Z
    rw [eq_div_iff (by positivity : 2 * ν ≠ 0)]
    linarith only [unitCellEnstrophy_integral_identity hs ht]
  have hc : ContinuousOn Z (Icc 0 T) := cellEnstrophy_continuousOn hs T
  have H := transient_log_budget ht ha hC hc (unitCellEnstrophy_nonneg u)
    (fun t h => unitCellEnstrophy_strain_hasDerivAt hs h.1) hi hp hq
    (by rw [hm]; exact hgap)
  have H₁ := H.1 T ⟨ht,le_rfl⟩
  have H₂ := H.2
  have iz : IntervalIntegrable (fun r => Z r ^ 2) volume 0 T := (hc.pow 2).intervalIntegrable_of_Icc ht
  have ia : IntervalIntegrable (fun r => a * Z r) volume 0 T := (hc.const_mul a).intervalIntegrable_of_Icc ht
  dsimp only at H₁ H₂
  rw [hm] at H₁
  rw [intervalIntegral.integral_add iz ia, intervalIntegral.integral_const_mul, hm] at H₂
  refine ⟨H₁, ?_⟩
  have hB := (periodic_cumulative_all_modes hs hn hδ
    (by linarith : 0 < 2 * ν - (2 * ν - σ)) le_rfl ht).1
  rw [show 2 * ν - (2 * ν - σ) = σ by ring] at hB
  have jf : IntervalIntegrable f volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact hf.mono_set Ioc_subset_Icc_self
  have ja : IntervalIntegrable (fun r => A * Z r ^ 2) volume 0 T := ((hc.pow 2).const_mul A).intervalIntegrable_of_Icc ht
  have hw' := intervalIntegral.integral_mono_on_of_le_Ioo ht hB (ja.add jf) hw
  rw [intervalIntegral.integral_add ja jf, intervalIntegral.integral_const_mul] at hw'
  refine hw'.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hA) le_rfl)
  rw [le_sub_iff_add_le, le_div_iff₀ hC, mul_comm]
  exact H₂


/-- The stronger of two lower bounds for exp(-C ∫ Z²). H is accumulated
damping. The time integral discounts twice as fast as the energy integral. -/
def transientMargin (Z H : ℝ → ℝ) (C T : ℝ) : ℝ :=
  max (1 - C * Z 0 * ∫ t in (0:ℝ)..T, Z t * Real.exp (-H t))
    (Real.sqrt (1 - 2 * C * (Z 0)^2 * ∫ t in (0:ℝ)..T, Real.exp (-H t) ^ 2))

/-- No shift or division by enstrophy. Both estimates retain the full
time profile of signed damping and apply also when the initial value vanishes. -/
theorem transient_discounted_clocks {Z P H h : ℝ → ℝ} {C T : ℝ}
    (ht : 0 ≤ T) (hC : 0 < C)
    (hc : ContinuousOn Z (Icc 0 T)) (hz : ∀ t, 0 ≤ Z t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt Z (P t) t)
    (hH : ContinuousOn H (Icc 0 T)) (h0 : H 0 = 0)
    (dh : ∀ t ∈ Ioo 0 T, HasDerivAt H (h t) t)
    (hp : ∀ t ∈ Ioo 0 T, P t + h t * Z t ≤ C * Z t ^ 3) :
    let G := transientMargin Z H C T
    G ≤ Real.exp (-C * ∫ t in (0:ℝ)..T, Z t ^ 2) ∧
      Z T * G ≤ Z 0 * Real.exp (-H T) ∧
      (0 < G → (∫ t in (0:ℝ)..T, Z t ^ 2) ≤ -Real.log G / C) := by
  intro G
  let I := fun t => ∫ r in (0:ℝ)..t, Z r ^ 2
  let W := fun t => Real.exp (-C * I t)
  let w := fun t => Real.exp (-H t)
  have prim : ContinuousOn I (Icc 0 T) ∧ ∀ r ∈ Ioo 0 T, HasDerivAt I (Z r ^ 2) r := by
    simpa only [zero_add, Pi.pow_apply] using slab_primitive (f := fun r => Z r ^ 2) (hc.pow 2) 0
  have cw : ContinuousOn w (Icc 0 T) := Real.continuous_exp.comp_continuousOn hH.neg
  have cW : ContinuousOn W (Icc 0 T) := Real.continuous_exp.comp_continuousOn (prim.1.const_mul (-C))
  have dW (r) (hr : r ∈ Ioo 0 T) : HasDerivAt W (W r * (-C * Z r ^ 2)) r :=
    ((prim.2 r hr).const_mul (-C)).exp
  have W0 : W 0 = 1 := by simp [W,I]
  have control (t) (ht' : t ∈ Icc 0 T) : Z t * W t ≤ Z 0 * w t := by
    let F := fun r => Z r * W r * Real.exp (H r)
    have dF (r) (hr : r ∈ Ioo 0 T) := ((hd r hr).mul (dW r hr)).mul (dh r hr).exp
    have anti : AntitoneOn F (Icc 0 T) := by
      have cF : ContinuousOn F (Icc 0 T) :=
        ContinuousOn.mul (f := fun r => Z r * W r) (g := fun r => Real.exp (H r))
          (ContinuousOn.mul (f := Z) (g := W) hc cW)
          (Real.continuous_exp.comp_continuousOn hH)
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) cF
      · rw [interior_Icc]
        exact fun r hr => (dF r hr).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro r hr
        have A : deriv F r = _ := (dF r hr).deriv
        change deriv F r ≤ 0
        rw [A]
        simp only [Pi.mul_apply]
        have hw : 0 < W r := Real.exp_pos _
        linarith only [mul_le_mul_of_nonneg_right (hp r hr)
          (mul_nonneg hw.le (Real.exp_pos (H r)).le)]
    have a := anti (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,ht⟩) ht' ht'.1
    unfold F at a
    rw [W0,h0,Real.exp_zero,mul_one,mul_one] at a
    unfold w
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact a
  have m := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g := fun r => -W r) (g' := fun r => -(W r * (-C * Z r ^ 2)))
    (φ := fun r => C * Z 0 * (Z r * w r)) ht (ContinuousOn.neg (f := W) cW)
    (fun r hr => (dW r hr).neg.hasDerivWithinAt)
    (((hc.mul cw).const_mul (C * Z 0)).integrableOn_Icc)
    (fun r hr => by
      linarith only [mul_le_mul_of_nonneg_left (control r (Ioo_subset_Icc_self hr))
        (mul_nonneg hC.le (hz r))])
  have cWn : ContinuousOn (fun r => -(W r)^2) (Icc 0 T) :=
    ContinuousOn.neg (f := fun r => W r ^ 2) (ContinuousOn.pow (f := W) cW 2)
  have cw2 : ContinuousOn (fun r => (w r)^2) (Icc 0 T) := ContinuousOn.pow (f := w) cw 2
  have cw3 : ContinuousOn (fun r => 2 * C * (Z 0)^2 * (w r)^2) (Icc 0 T) :=
    cw2.const_mul (2 * C * (Z 0)^2)
  have iw : IntegrableOn (fun r => 2 * C * (Z 0)^2 * (w r)^2) (Icc 0 T) :=
    cw3.integrableOn_Icc
  have dWsq (r) (hr : r ∈ Ioo 0 T) : HasDerivWithinAt (fun r => -(W r)^2)
      (-(2 * W r * (W r * (-C * Z r ^ 2)))) (Ioi r) r := by
    have d := ((dW r hr).pow 2).neg.hasDerivWithinAt (s := Ioi r)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at d
    exact d
  have bnd (r) (hr : r ∈ Ioo 0 T) :
      -(2 * W r * (W r * (-C * Z r ^ 2))) ≤ 2 * C * (Z 0)^2 * (w r)^2 := by
    have hW : 0 ≤ W r := (Real.exp_pos _).le
    have sq := pow_le_pow_left₀ (mul_nonneg (hz r) hW) (control r (Ioo_subset_Icc_self hr)) 2
    linarith only [mul_le_mul_of_nonneg_left sq hC.le]
  have time := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g := fun r => -(W r)^2)
    (g' := fun r => -(2 * W r * (W r * (-C * Z r ^ 2))))
    (φ := fun r => 2 * C * (Z 0)^2 * (w r)^2) ht cWn dWsq iw bnd
  rw [W0, intervalIntegral.integral_const_mul] at m time
  have lower : G ≤ W T := by
    change max (1 - C * Z 0 * ∫ r in (0:ℝ)..T, Z r * w r)
      (Real.sqrt (1 - 2 * C * (Z 0)^2 * ∫ r in (0:ℝ)..T, (w r)^2)) ≤ W T
    exact max_le (by linarith only [m])
      (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, by linarith only [time]⟩)
  refine ⟨lower,(mul_le_mul_of_nonneg_left lower (hz T)).trans (control T ⟨ht,le_rfl⟩), ?_⟩
  intro pos
  have L := Real.log_le_log pos lower
  unfold W I at L
  rw [Real.log_exp] at L
  rw [le_div_iff₀ hC]
  linarith only [L]

/-- A time budget forces a cap on the weighted energy loss. Apply the
endpoint estimate on each prefix before integrating the remaining margin. -/
theorem transient_loss_cap {Z P H h : ℝ → ℝ} {C T : ℝ}
    (ht : 0 ≤ T) (hC : 0 < C)
    (hc : ContinuousOn Z (Icc 0 T)) (hz : ∀ t, 0 ≤ Z t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt Z (P t) t)
    (hH : ContinuousOn H (Icc 0 T)) (h0 : H 0 = 0)
    (dh : ∀ t ∈ Ioo 0 T, HasDerivAt H (h t) t)
    (hp : ∀ t ∈ Ioo 0 T, P t + h t * Z t ≤ C * Z t ^ 3)
    (time : 2 * C * (Z 0)^2 * (∫ r in (0:ℝ)..T, Real.exp (-H r)^2) < 1) :
    C * Z 0 * (∫ r in (0:ℝ)..T, Z r * Real.exp (-H r)) ≤
      1 - Real.sqrt (1 - 2 * C * (Z 0)^2 * ∫ r in (0:ℝ)..T, Real.exp (-H r)^2) := by
  let w := fun r => Real.exp (-H r)
  let m := fun t => ∫ r in (0:ℝ)..t, Z r * w r
  let g := fun t => 1 - C * Z 0 * m t
  have cw : ContinuousOn w (Icc 0 T) := Real.continuous_exp.comp_continuousOn hH.neg
  have prim : ContinuousOn m (Icc 0 T) ∧ ∀ r ∈ Ioo 0 T, HasDerivAt m (Z r * w r) r := by
    simpa only [zero_add] using slab_primitive (f := fun r => Z r * w r) (hc.mul cw) 0
  have cg : ContinuousOn g (Icc 0 T) := continuousOn_const.sub (prim.1.const_mul _)
  have g0 : g 0 = 1 := by simp [g,m]
  have grad (r) (hr : r ∈ Ioo 0 T) : Z r * g r ≤ Z 0 * w r := by
    have sub : Icc (0:ℝ) r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2.le
    have sub' : Ioo (0:ℝ) r ⊆ Ioo 0 T := Ioo_subset_Ioo_right hr.2.le
    have B := transient_discounted_clocks hr.1.le hC (hc.mono sub) hz
      (fun t h => hd t (sub' h)) (hH.mono sub) h0 (fun t h => dh t (sub' h))
      (fun t h => hp t (sub' h))
    exact (mul_le_mul_of_nonneg_left (show g r ≤ transientMargin Z H C r from
      le_max_left _ _) (hz r)).trans B.2.1
  have sq (s) (hs : s ∈ Icc 0 T) :
      1 - 2 * C * (Z 0)^2 * (∫ r in (0:ℝ)..T, (w r)^2) ≤ (g s)^2 := by
    have sub : Icc (0:ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have cgn : ContinuousOn (fun r => -(g r)^2) (Icc 0 s) :=
      (ContinuousOn.neg (f := fun r => g r ^ 2) (ContinuousOn.pow (f := g) cg 2)).mono sub
    have B := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
      (g := fun r => -(g r)^2) (g' := fun r => -(2 * g r * -(C * Z 0 * (Z r * w r))))
      (φ := fun r => 2 * C * (Z 0)^2 * (w r)^2) hs.1 cgn
      (fun r hr => by
        have dg : HasDerivAt g (-(C * Z 0 * (Z r * w r))) r :=
          ((prim.2 r ⟨hr.1,hr.2.trans_le hs.2⟩).const_mul (C * Z 0)).const_sub 1
        have d := (dg.pow 2).neg.hasDerivWithinAt (s := Ioi r)
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at d
        exact d)
      ((((cw.pow 2).const_mul (2 * C * (Z 0)^2)).mono sub).integrableOn_Icc)
      (fun r hr => by
        have hw : 0 < w r := Real.exp_pos _
        linarith only [mul_le_mul_of_nonneg_left (grad r ⟨hr.1,hr.2.trans_le hs.2⟩)
          (mul_nonneg (mul_nonneg hC.le (hz 0)) hw.le)])
    rw [g0, intervalIntegral.integral_const_mul] at B
    have mono := intervalIntegral.integral_mono_interval (μ := volume) (f := fun r => (w r)^2)
      (a := 0) (b := s) (c := 0) (d := T) le_rfl hs.1 hs.2
      (Filter.Eventually.of_forall fun r => sq_nonneg (w r)) ((cw.pow 2).intervalIntegrable_of_Icc ht)
    linarith only [B, mul_le_mul_of_nonneg_left mono (by positivity : 0 ≤ 2 * C * (Z 0)^2)]
  have gn : 0 ≤ g T := by
    by_contra! hneg
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht cg
      (show (0:ℝ) ∈ Icc (g T) (g 0) from ⟨hneg.le,by rw [g0]; norm_num⟩)
    have B := sq s hs
    rw [he] at B
    unfold w at B
    linarith only [time,B]
  have result := Real.sqrt_le_iff.mpr ⟨gn, sq T ⟨ht,le_rfl⟩⟩
  unfold g m w at result
  linarith only [result]

/-- Optimal scalar elimination of palinstrophy under the strain-moment
estimate. Equality in the polynomial step occurs at 3 A = 4 μ P. -/
theorem strain_viscous_envelope {Z P S μ M : ℝ}
    (hz : 0 ≤ Z) (hp : 0 ≤ P) (hm : 0 < μ)
    (hi : 8 * M^4 ≤ S^6 * Z^3 * P^3) :
    4 / Real.sqrt 54 * M - μ * P ≤ S^6 / (864 * μ^3) * Z^3 := by
  let A := 4 / Real.sqrt 54 * M
  have k : (4 / Real.sqrt 54)^4 = (64:ℝ)/729 := by
    rw [div_pow, show Real.sqrt 54 ^ 4 = (Real.sqrt 54 ^ 2)^2 by ring,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 54)]
    norm_num
  have h4 : 729 * A^4 ≤ 8 * S^6 * Z^3 * P^3 := by
    unfold A
    rw [mul_pow,k]
    linarith only [hi]
  change A - μ * P ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 864 * μ^3)]
  rcases hp.eq_or_lt with h|p
  · subst P
    have ha : A ≤ 0 := by
      by_contra! hpos
      have : 0 < A^4 := by positivity
      linarith only [h4,this]
    rw [mul_zero, sub_zero]
    exact (mul_nonpos_of_nonpos_of_nonneg ha (by positivity)).trans (by positivity)
  have poly : 0 ≤ (3 * A - 4 * μ * P)^2 * ((A + 4 * μ * P)^2 + 2 * A^2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < P^3 by positivity)
  linarith only [poly,h4]

/-- The portion of viscosity not used in the cubic estimate remains
available for damping, including on time-dependent spectral windows. -/
theorem periodic_strain_damped_rate
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {t μ S h : ℝ} (ht : 0 < t) (hm : 0 < μ)
    (hi : 8 * strainCubic u t ^ 4 ≤
      S^6 * unitCellEnstrophy u t ^ 3 * unitCellVorticityDissipation u t ^ 3)
    (hd : h * unitCellEnstrophy u t ≤ (ν - μ) * unitCellVorticityDissipation u t) :
    deriv (unitCellEnstrophy u) t + h * unitCellEnstrophy u t ≤
      S^6 / (864 * μ^3) * unitCellEnstrophy u t ^ 3 := by
  have sharp := strain_viscous_envelope (unitCellEnstrophy_nonneg u t)
    (unitCellVorticityDissipation_nonneg u t) hm hi
  linarith only [sharp, hd, unitCellEnstrophy_rate_le_strainCubic hs ht]

/-- In physical variables, the elapsed-time test bounds the energy
actually lost. Either positive margin controls enstrophy and its square
integral. The spatial strain interpolation is an explicit hypothesis. -/
theorem periodic_transient_loss_cap
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    {S T : ℝ} (ht : 0 ≤ T) (hS : 0 < S)
    (hi : ∀ t ∈ Ioo 0 T, 8 * strainCubic u t ^ 4 ≤
      S^6 * unitCellEnstrophy u t ^ 3 * unitCellVorticityDissipation u t ^ 3) :
    let C := S^6 / (864 * ν^3)
    let Z := unitCellEnstrophy u
    let m := (unitCellKineticEnergy u 0 - unitCellKineticEnergy u T) / (2 * ν)
    let d := 1 - 2 * C * (Z 0)^2 * T
    let G := max (1 - C * Z 0 * m) (Real.sqrt d)
    (0 < d → C * Z 0 * m ≤ 1 - Real.sqrt d) ∧
      Z T * G ≤ Z 0 ∧ (0 < G → (∫ r in (0:ℝ)..T, Z r ^ 2) ≤ -Real.log G / C) := by
  intro C Z m d G
  have hC : 0 < C := by unfold C; positivity
  have hm : (∫ r in (0:ℝ)..T, Z r) = m := by
    unfold m Z
    rw [eq_div_iff (by positivity : 2 * ν ≠ 0)]
    linarith only [unitCellEnstrophy_integral_identity hs ht]
  have hc : ContinuousOn Z (Icc 0 T) := cellEnstrophy_continuousOn hs T
  let P := fun t => -4 * cubeIntegral (fun x => (strainAt (u t) (toNative x)).det) -
    ν * unitCellVorticityDissipation u t
  have hd (t) (h : t ∈ Ioo 0 T) : HasDerivAt Z (P t) t :=
    unitCellEnstrophy_strain_hasDerivAt hs h.1
  have dh (t) (_ : t ∈ Ioo 0 T) : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 t :=
    hasDerivAt_const t 0
  have he (t) (h : t ∈ Ioo 0 T) : P t + 0 * Z t ≤ C * Z t ^ 3 := by
    rw [zero_mul, add_zero]
    have k := periodic_strain_damped_rate (h := 0) hs h.1 hn (hi t h) (by simp)
    rw [(unitCellEnstrophy_strain_hasDerivAt hs h.1).deriv,zero_mul,add_zero] at k
    exact k
  have B := transient_discounted_clocks ht hC hc (unitCellEnstrophy_nonneg u)
    hd continuousOn_const rfl dh he
  have eq : transientMargin Z (fun _ => 0) C T = G := by
    simp [transientMargin, G, d, hm]
  refine ⟨?_, ?_⟩
  · intro pos
    have cap := transient_loss_cap ht hC hc (unitCellEnstrophy_nonneg u)
      hd continuousOn_const rfl dh he (by simpa [d,sub_pos] using pos)
    simpa [hm,d] using cap
  · simpa only [eq,neg_zero,Real.exp_zero,mul_one] using B.2


/-- Compact dominated convergence upgraded to one cutoff for every
horizon, even when the set has no largest member. -/
theorem uniform_prefix_integrals {ι : Type*} [Countable ι]
    (F : ℝ → ℝ) (G : Finset ι → ℝ → ℝ)
    (hi : ∀ T, 0 ≤ T → IntervalIntegrable F volume 0 T)
    (hg : ∀ S T, 0 ≤ T → IntervalIntegrable (G S) volume 0 T)
    (hb : ∀ S t, 0 ≤ t → 0 ≤ G S t ∧ G S t ≤ F t)
    (hl : ∀ t, 0 ≤ t → Tendsto (fun S => G S t) atTop (𝓝 0))
    (D : Set ℝ) {M : ℝ} (hM : ∀ T ∈ D, 0 ≤ T → (∫ t in (0:ℝ)..T, F t) ≤ M)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ S in atTop, ∀ T ∈ D, 0 ≤ T → (∫ t in (0:ℝ)..T, G S t) < ε := by
  let J := fun T => ∫ t in (0:ℝ)..T, F t
  let A := J '' (D ∩ Ici 0)
  have ba : BddAbove A := by
    refine ⟨M, ?_⟩
    rintro _ ⟨T,⟨hT,ht⟩,rfl⟩
    exact hM T hT ht
  by_cases ne : A.Nonempty
  · obtain ⟨_,⟨R,⟨_,hr⟩,rfl⟩,hR⟩ := exists_lt_of_lt_csSup ne
      (show sSup A - ε / 2 < sSup A by linarith)
    change 0 ≤ R at hr
    have sub : uIoc 0 R ⊆ Icc 0 R := by rw [uIoc_of_le hr]; exact Ioc_subset_Icc_self
    have conv : Tendsto (fun S => ∫ t in (0:ℝ)..R, G S t) atTop (𝓝 0) := by
      have H : Tendsto (fun S => ∫ t in (0:ℝ)..R, G S t) atTop
          (𝓝 (∫ _ in (0:ℝ)..R, (0:ℝ))) := by
        apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := F)
        · exact Eventually.of_forall fun S => (hg S R hr).aestronglyMeasurable_restrict_uIoc
        · exact Eventually.of_forall fun S => Eventually.of_forall fun t ht => by
            have b := hb S t (sub ht).1
            rw [Real.norm_eq_abs,abs_of_nonneg b.1]
            exact b.2
        · exact hi R hr
        · exact Eventually.of_forall fun t ht => hl t (sub ht).1
      simpa using H
    filter_upwards [conv.eventually (gt_mem_nhds (half_pos he))] with S hs
    intro T hT ht
    rcases le_total T R with le|le
    · exact (intervalIntegral.integral_mono_interval le_rfl ht le
        ((ae_restrict_mem measurableSet_Ioc).mono fun t h => (hb S t h.1.le).1)
        (hg S R hr)).trans_lt (hs.trans (half_lt_self he))
    · have mono := intervalIntegral.integral_mono_interval (μ := volume)
        (f := fun t => F t - G S t) (a := 0) (c := 0) le_rfl hr le
        ((ae_restrict_mem measurableSet_Ioc).mono fun t h => sub_nonneg.mpr (hb S t h.1.le).2)
        ((hi T ht).sub (hg S T ht))
      rw [intervalIntegral.integral_sub (hi R hr) (hg S R hr),
        intervalIntegral.integral_sub (hi T ht) (hg S T ht)] at mono
      have hsup : J T ≤ sSup A := le_csSup ba ⟨T,⟨hT,ht⟩,rfl⟩
      unfold J at hsup hR
      linarith only [hs,hsup,hR,mono]
  · exact Eventually.of_forall fun _ T hT ht => (ne ⟨J T,T,⟨hT,ht⟩,rfl⟩).elim
private theorem periodic_work_summable
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {r σ : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ) :
    let U := cellSpectrum (fun x => euclideanVelocity u (r,x))
    let F := periodicLambForce cellSolenoidal u r
    let f := fun k => (cellFrequency k)⁻¹ * ‖F k‖^2
    Summable f ∧ Summable (fun k => f k - heatRemainder σ (cellFrequency k) (U k) (F k)) := by
  intro U F f
  have hv := eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime
    hs.velocity_smooth) hr
  have hw := eFutureSpatialSlice_contDiff (euclideanVelocity_smoothOnNonnegativeTime
    (vorticity_smoothOnNonnegativeTime hs)) hr
  have hf : Summable f :=
    (projected_cell_force cellSolenoidal cellFrequency cellFrequency_inverse_bound
      (cellLamb_continuous hv.continuous hw.continuous)).1
  exact ⟨hf,hf.sub (cellNetCost_eq hs hr hσ).1⟩


/-- The clipped ultraviolet tail vanishes pointwise and has a common
majorant independent of the finite set. No monotonicity of clipped
signed sums under deletion is assumed. -/
theorem periodic_tail_limit
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {r σ : ℝ} (hr : 0 ≤ r) (hσ : 0 < σ) :
    Tendsto (fun S => cellTailNetCost u σ S r) atTop (𝓝 0) ∧
    ∀ S, 0 ≤ cellTailNetCost u σ S r ∧ cellTailNetCost u σ S r ≤ cellForceCost u r / σ := by
  let U := cellSpectrum (fun x => euclideanVelocity u (r,x))
  let F := periodicLambForce cellSolenoidal u r
  let H := fun k => heatRemainder σ (cellFrequency k) (U k) (F k)
  let f := fun k => (cellFrequency k)⁻¹ * ‖F k‖^2
  let q := fun k => f k - H k
  have hf : Summable f := (periodic_work_summable hs hr hσ).1
  have hq : Summable q := (periodic_work_summable hs hr hσ).2
  constructor
  · have h : Tendsto (fun S : Finset (Fin 3 → ℤ) =>
        (∑' k, if k ∈ S then 0 else q k)) atTop (𝓝 0) := by
      simp_rw [fun S => (signed_tail_split S q hq).2]
      have a := (tendsto_const_nhds (x := ∑' k, q k)).sub hq.hasSum
      rw [sub_self] at a
      exact a
    have b :=
      (tendsto_const_nhds (x := (0:ℝ))).max (h.div_const σ)
    rw [zero_div,max_self] at b
    exact b
  · intro S
    have nn (k) : 0 ≤ f k := mul_nonneg (cellFrequency_inverse_bound k).1 (sq_nonneg _)
    refine ⟨le_max_left _ _, max_le (div_nonneg (tsum_nonneg nn) hσ.le)
      (div_le_div_of_nonneg_right ?_ hσ.le)⟩
    refine Summable.tsum_le_tsum ?_ (signed_tail_split S q hq).1 hf
    intro k
    split
    · exact nn k
    · exact sub_le_self _ (mul_nonneg (cellFrequency_inverse_bound k).1 (sq_nonneg _))

/-- One cutoff suffices over the entire family of horizons whenever
the positive tail admits an integrable majorant with bounded mass.
In particular the force cost divided by σ works on every compact slab. -/
theorem periodic_uniform_tail
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {σ : ℝ} (hσ : 0 < σ) (D : Set ℝ) {F : ℝ → ℝ}
    (hi : ∀ T, 0 ≤ T → IntervalIntegrable F volume 0 T)
    (hb : ∀ S t, 0 ≤ t → cellTailNetCost u σ S t ≤ F t)
    {M : ℝ} (hM : ∀ T ∈ D, 0 ≤ T → (∫ r in (0:ℝ)..T, F r) ≤ M)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ S in atTop, ∀ T ∈ D, 0 ≤ T →
      (∫ r in (0:ℝ)..T, cellTailNetCost u σ S r) < ε := by
  refine uniform_prefix_integrals F (cellTailNetCost u σ) hi ?_
    (fun S t ht => ⟨le_max_left _ _,hb S t ht⟩)
    (fun t ht => (periodic_tail_limit hs ht hσ).1) D hM he
  intro S T ht
  have h := hi T ht
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht] at h ⊢
  refine h.mono' (cellTailNetCost_aemeasurable hs σ S).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cellTailNetCost u σ S t from le_max_left _ _)]
  exact hb S t ht'.1

/-- Uniform vanishing needs no additional spatial comparison on a fixed
compact interval. The cutoff is independent of the endpoint in that interval. -/
theorem periodic_compact_tail
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {σ T ε : ℝ} (hσ : 0 < σ) (ht : 0 ≤ T) (he : 0 < ε) :
    ∀ᶠ S in atTop, ∀ s ∈ Icc (0:ℝ) T,
      (∫ r in (0:ℝ)..s, cellTailNetCost u σ S r) < ε := by
  let F := fun r => cellForceCost u r / σ
  have hi (s) (h : 0 ≤ s) : IntervalIntegrable F volume 0 s :=
    ((cellForceCost_continuousOn hs le_rfl s).div_const σ).intervalIntegrable_of_Icc h
  have hb (S t) (h : 0 ≤ t) : cellTailNetCost u σ S t ≤ F t :=
    ((periodic_tail_limit hs h hσ).2 S).2
  have hM (s) (h : s ∈ Icc (0:ℝ) T) (_ : 0 ≤ s) :
      (∫ r in (0:ℝ)..s, F r) ≤ ∫ r in (0:ℝ)..T, F r :=
    intervalIntegral.integral_mono_interval le_rfl h.1 h.2
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
        (show 0 ≤ cellTailNetCost u σ ∅ r from le_max_left _ _).trans (hb ∅ r hr.1.le))
      (hi T ht)
  filter_upwards [periodic_uniform_tail hs hσ (Icc 0 T) hi hb hM he] with S h
  exact fun s h' => h s h' h'.1

/-- Backward comparison integrated over all restart times. Equality holds
for the growing cubic ODE. No lower bound on Z and no small initial
value are needed. -/
theorem cubic_terminal_mass {Z P : ℝ → ℝ} {C T : ℝ}
    (ht : 0 ≤ T) (hC : 0 ≤ C)
    (hc : ContinuousOn Z (Icc 0 T)) (hz : ∀ t, 0 ≤ Z t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt Z (P t) t)
    (hp : ∀ t ∈ Ioo 0 T, P t ≤ C * Z t ^ 3) :
    let M := ∫ t in (0:ℝ)..T, Z t
    (T - C / 2 * M ^ 2) * Z T ≤ M := by
  intro M
  let m := fun s => ∫ t in (0:ℝ)..s, Z t
  have prim : ContinuousOn m (Icc 0 T) ∧ ∀ s ∈ Ioo 0 T, HasDerivAt m (Z s) s := by
    simpa only [zero_add] using slab_primitive hc 0
  let D := fun s => 1 + C * m s * Z s
  have pos (s) (hs : s ∈ Icc 0 T) : 0 < D s := by
    have hm : 0 ≤ m s := intervalIntegral.integral_nonneg hs.1 (fun t _ => hz t)
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg hC hm) (hz s))
  have dD (s) (hs : s ∈ Ioo 0 T) : HasDerivAt D
      (C * Z s * Z s + C * m s * P s) s :=
    (((prim.2 s hs).const_mul C).mul (hd s hs)).const_add 1
  have anti : AntitoneOn (fun s => Z s / D s) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (hc.div (continuousOn_const.add ((prim.1.const_mul C).mul hc)) (fun s hs => (pos s hs).ne'))
    · rw [interior_Icc]
      exact fun s hs => ((hd s hs).div (dD s hs) (pos s (Ioo_subset_Icc_self hs)).ne').differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have d := (hd s hs).div (dD s hs) (pos s (Ioo_subset_Icc_self hs)).ne'
      change deriv (Z / D) s ≤ 0
      rw [d.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      unfold D
      linarith only [hp s hs]
  let L := fun s => Z T * (s + C / 2 * (M - m s)^2) - m s
  have dL (s) (hs : s ∈ Ioo 0 T) := (((hasDerivAt_id' s).add
    ((((prim.2 s hs).const_sub M).pow 2).const_mul (C / 2))).const_mul (Z T)).sub (prim.2 s hs)
  have dec : AntitoneOn L (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      ((continuousOn_const.mul (continuousOn_id.add
        (((continuousOn_const.sub prim.1).pow 2).const_mul (C/2)))).sub prim.1)
    · rw [interior_Icc]
      exact fun s hs => (dL s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have a := (div_le_div_iff₀ (pos T ⟨ht,le_rfl⟩) (pos s (Ioo_subset_Icc_self hs))).mp
        (anti (Ioo_subset_Icc_self hs) ⟨ht,le_rfl⟩ hs.2.le)
      have eq : deriv L s = _ := (dL s hs).deriv
      change deriv L s ≤ 0
      rw [eq]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      unfold D at a
      change Z T * (1 + C * m s * Z s) ≤ Z s * (1 + C * M * Z T) at a
      linarith only [a]
  have b := dec ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  unfold L at b
  rw [show m 0 = 0 by simp [m], show m T = M from rfl] at b
  linarith only [b]

/-- On an already global trajectory, a cubic growth estimate and a
finite mass budget imply a uniform height bound, with a quantitative
decay estimate past the initial interval. -/
theorem cubic_finite_mass_decay {Z P : ℝ → ℝ} {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hc : ∀ T, ContinuousOn Z (Icc 0 T)) (hz : ∀ t, 0 ≤ Z t)
    (hd : ∀ t, 0 < t → HasDerivAt Z (P t) t)
    (hp : ∀ t, 0 < t → P t ≤ C * Z t ^ 3)
    (hm : ∀ T, 0 ≤ T → (∫ t in (0:ℝ)..T, Z t) ≤ M) :
    (∀ T, C / 2 * M ^ 2 < T → Z T ≤ M / (T - C / 2 * M ^ 2)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, 0 ≤ t → Z t ≤ K := by
  have rate (T) (ht : C / 2 * M ^ 2 < T) : Z T ≤ M / (T - C / 2 * M ^ 2) := by
    have hT : 0 ≤ T := (by positivity : 0 ≤ C / 2 * M ^ 2).trans ht.le
    have lo := cubic_terminal_mass hT hC (hc T) hz
      (fun t h => hd t h.1) (fun t h => hp t h.1)
    have h := hm T hT
    have h₂ := pow_le_pow_left₀ (intervalIntegral.integral_nonneg hT (fun t _ => hz t)) h 2
    rw [le_div_iff₀ (sub_pos.mpr ht)]
    linarith only [lo,h,mul_le_mul_of_nonneg_right h₂
      (mul_nonneg hC (hz T))]
  refine ⟨rate,?_⟩
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc (C / 2 * M ^ 2 + 1))
  refine ⟨max R M,hM.trans (le_max_right _ _),fun t ht => ?_⟩
  rcases le_total t (C / 2 * M ^ 2 + 1) with h|h
  · exact (le_abs_self _).trans ((hR t ⟨ht,h⟩).trans (le_max_left _ _))
  · exact (rate t (by linarith)).trans ((div_le_self hM (by linarith)).trans (le_max_right _ _))

/-- A single finite set works for every future endpoint, conditional
only on spatial bounds along the given global classical trajectory.
The time-integrated force budget is derived, not supplied. -/
theorem periodic_lifetime_uv
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p) (hn : 0 < ν)
    {σ S A B : ℝ} (hσ : 0 < σ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hi : ∀ t, 0 < t → 8 * strainCubic u t ^ 4 ≤
      S^6 * unitCellEnstrophy u t ^ 3 * unitCellVorticityDissipation u t ^ 3)
    (hf : ∀ t, 0 ≤ t → cellForceCost u t ≤
      A * unitCellEnstrophy u t ^ 2 + B * unitCellEnstrophy u t)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ D in atTop, ∀ T, 0 ≤ T →
      (∫ r in (0:ℝ)..T, cellTailNetCost u σ D r) < ε := by
  let Z := unitCellEnstrophy u
  let C := S^6 / (864 * ν^3)
  let M := unitCellKineticEnergy u 0 / (2 * ν)
  have hm : 0 ≤ M := div_nonneg (unitCellKineticEnergy_nonneg u 0) (by positivity)
  have hc : ∀ T, ContinuousOn Z (Icc 0 T) := cellEnstrophy_continuousOn hs
  have hd (t) (ht : 0 < t) : HasDerivAt Z (deriv Z t) t := by
    rw [(unitCellEnstrophy_hasDerivAt hs ht).deriv]
    exact unitCellEnstrophy_hasDerivAt hs ht
  have hp (t) (ht : 0 < t) : deriv Z t ≤ C * Z t ^ 3 := by
    have h := periodic_strain_damped_rate (h := 0) hs ht hn (hi t ht) (by simp)
    rwa [zero_mul,add_zero] at h
  have mass (T) (ht : 0 ≤ T) : (∫ r in (0:ℝ)..T, Z r) ≤ M :=
    unitCellEnstrophy_integral_le hs hn ht
  obtain ⟨K,hK,bound⟩ := (cubic_finite_mass_decay (by unfold C; positivity : 0 ≤ C)
    hm hc (unitCellEnstrophy_nonneg u) hd hp mass).2
  let L := (A * K + B) / σ
  have hL : 0 ≤ L := by unfold L; positivity
  have maj (D t) (ht : 0 ≤ t) : cellTailNetCost u σ D t ≤ L * Z t := by
    refine ((periodic_tail_limit hs ht hσ).2 D).2.trans ?_
    unfold L
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hσ.le
    refine (hf t ht).trans ?_
    have hz : 0 ≤ Z t := unitCellEnstrophy_nonneg u t
    change A * Z t ^ 2 + B * Z t ≤ _
    linarith only [mul_le_mul_of_nonneg_left (bound t ht) (mul_nonneg hA hz)]
  have integr (T) (ht : 0 ≤ T) : IntervalIntegrable (fun t => L * Z t) volume 0 T :=
    ((hc T).const_mul L).intervalIntegrable_of_Icc ht
  have tot (T) (_ : T ∈ (univ : Set ℝ)) (ht : 0 ≤ T) :
      (∫ t in (0:ℝ)..T, L * Z t) ≤ L * M := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mass T ht) hL
  filter_upwards [periodic_uniform_tail hs hσ univ integr maj tot he] with D h
  exact fun T => h T (mem_univ T)


/-- A product with input bandwidths A,B cannot alias into a retained
box of radius R when each grid length strictly exceeds A+B+R. Set
B=0 for linear sampling. The bounds can vary by coordinate. -/
theorem retained_product_no_alias {ι : Type*} {p q k A B R N : ι → ℤ}
    (hp : ∀ i, |p i| ≤ A i) (hq : ∀ i, |q i| ≤ B i) (hk : ∀ i, |k i| ≤ R i)
    (grid : ∀ i, A i + B i + R i < N i)
    (hwrap : ∀ i, N i ∣ p i + q i - k i) : p + q = k := by
  funext i
  have a := abs_le.mp (hp i)
  have b := abs_le.mp (hq i)
  have c := abs_le.mp (hk i)
  have n := grid i
  have h : (p i + q i - k i).natAbs < (N i).natAbs := by omega
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hwrap i) h)

/-- At the exact boundary the two positive input endpoints collide
with the negative retained endpoint. -/
theorem retained_product_boundary {A B R : ℤ} (h : 0 < A+B+R) :
    (A+B+R ∣ A+B-(-R)) ∧ A+B ≠ -R := by
  rw [sub_neg_eq_add]
  exact ⟨dvd_refl _, by omega⟩

/-- Clipping after fusion removes exactly the matched positive and
negative work. This applies to any finite Fourier block. -/
theorem relu_fusion_loss {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ S, max 0 (f i)) - max 0 (∑ i ∈ S, f i) =
      min (∑ i ∈ S, max 0 (f i)) (∑ i ∈ S, max 0 (-f i)) := by
  have e : (∑ i ∈ S, f i) = (∑ i ∈ S, max 0 (f i)) - ∑ i ∈ S, max 0 (-f i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total 0 (f i) with h|h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg]
  rw [e]
  simp only [max_def,min_def]
  split_ifs <;> linarith

/-- One real alias class, including a nonlinear output map. Coherent
amplitudes add before the nonlinearity. The factor on the right is
attained by the identity map and a proportional residual. -/
theorem contractive_alias_bound {ι : Type*} (S : Finset ι) (x : ℝ)
    (a w : ι → ℝ) (hw : ∀ i ∈ S, w i ≠ 0) (φ : ℝ → ℝ)
    (hc : ∀ r s, (φ r - φ s)^2 ≤ (r-s)^2) :
    (φ (x + ∑ i ∈ S, a i) - φ x)^2 ≤
      (∑ i ∈ S, ((w i)⁻¹)^2) * ∑ i ∈ S, (w i * a i)^2 := by
  refine (hc _ _).trans ?_
  rw [add_sub_cancel_left]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => (w i)⁻¹) (fun i => w i * a i)
  have eq : (∑ i ∈ S, (w i)⁻¹ * (w i * a i)) = ∑ i ∈ S, a i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, inv_mul_cancel₀ (hw i hi),one_mul]
  rwa [eq] at cs

/-- Any nonnegative kernel on pairs, including a discrete fractional
Sobolev kernel, contracts under a ReLU layer. -/
theorem relu_increment_energy {ι : Type*} (S : Finset (ι × ι))
    (v : ι → ℝ) (w : ι × ι → ℝ) (hw : ∀ e ∈ S, 0 ≤ w e) :
    (∑ e ∈ S, w e * (max 0 (v e.1) - max 0 (v e.2))^2) ≤
    ∑ e ∈ S, w e * (v e.1 - v e.2)^2 := by
  apply Finset.sum_le_sum
  intro e he
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (relu_error_budget _ _)) (hw e he)
/-- Only omitted modes need to be covered. This allows spectral or information-based budgets. -/
theorem periodic_uv_majorant
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {σ K T : ℝ} (hσ : 0 < σ) (hK : 0 < K) (ht : 0 ≤ T)
    (S : Finset (Fin 3 → ℤ)) (cut : ∀ k ∉ S, K ≤ cellFrequency k)
    {W : ℝ → (Fin 3 → ℤ) → ℝ}
    (wn : ∀ r ∈ Icc 0 T, ∀ k, 0 ≤ W r k)
    (cover : ∀ r ∈ Icc 0 T, ∀ k ∉ S, cellFrequency k *
      ‖periodicLambForce cellSolenoidal u r k‖ ^ 2 ≤ W r k)
    {J : ℝ → ℝ} (hi : IntervalIntegrable J volume 0 T)
    (hf : ∀ r ∈ Icc 0 T, HasSum (W r) (J r)) :
    (∫ r in (0:ℝ)..T, cellTailNetCost u σ S r) ≤
      (∫ r in (0:ℝ)..T, J r) / (σ * K^2) := by
  have hj : IntervalIntegrable (fun r => J r / (σ * K^2)) volume 0 T :=
    hi.div_const _
  have bound (r) (hr : r ∈ Icc (0:ℝ) T) : cellTailNetCost u σ S r ≤ J r / (σ * K^2) := by
    let F := periodicLambForce cellSolenoidal u r
    let U := cellSpectrum (fun x => euclideanVelocity u (r,x))
    let q := fun k => if k ∈ S then 0 else (cellFrequency k)⁻¹ * ‖F k‖^2 -
      heatRemainder σ (cellFrequency k) (U k) (F k)
    have m := (hf r hr).mul_left (K^2)⁻¹
    have hp : 0 ≤ (K^2)⁻¹ * J r := by
      rw [← m.tsum_eq]
      exact tsum_nonneg fun k => mul_nonneg (by positivity) (wn r hr k)
    have h : (∑' k, q k) ≤ (K^2)⁻¹ * J r := by
      have hq : Summable q := (signed_tail_split S _ (periodic_work_summable hs hr.1 hσ).2).1
      rw [← m.tsum_eq]
      refine Summable.tsum_le_tsum ?_ hq m.summable
      intro k
      unfold q
      split
      · exact mul_nonneg (by positivity) (wn r hr k)
      next hk =>
        have hl := hK.trans_le (cut k hk)
        have hratio : (cellFrequency k)⁻¹ ≤ (K^2)⁻¹ * cellFrequency k := by
          field_simp
          exact pow_le_pow_left₀ hK.le (cut k hk) 2
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (cover r hr k hk)
          (by positivity : 0 ≤ (K^2)⁻¹))
        rw [← mul_assoc]
        exact (sub_le_self _ (mul_nonneg (inv_nonneg.mpr hl.le) (sq_nonneg _))).trans
          (mul_le_mul_of_nonneg_right hratio (sq_nonneg _))
    rw [show J r / (σ * K^2) = ((K^2)⁻¹ * J r) / σ by ring]
    exact max_le (div_nonneg hp hσ.le) (div_le_div_of_nonneg_right h hσ.le)
  have hg : IntervalIntegrable (cellTailNetCost u σ S) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht] at hj ⊢
    refine hj.mono' (cellTailNetCost_aemeasurable hs σ S).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cellTailNetCost u σ S r from le_max_left _ _)]
    exact bound r hr
  simpa only [intervalIntegral.integral_div] using
    intervalIntegral.integral_mono_on ht hg hj bound

/-- Quantitative resolution test. A half-derivative force budget controls
the positive net work above frequency K with a two-power gain. -/
theorem periodic_uv_resolution
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {σ K T : ℝ} (hσ : 0 < σ) (hK : 0 < K) (ht : 0 ≤ T)
    (S : Finset (Fin 3 → ℤ)) (cut : ∀ k ∉ S, K ≤ cellFrequency k)
    {J : ℝ → ℝ} (hi : IntervalIntegrable J volume 0 T)
    (hf : ∀ r ∈ Icc 0 T, HasSum (fun k => cellFrequency k *
      ‖periodicLambForce cellSolenoidal u r k‖ ^ 2) (J r)) :
    (∫ r in (0:ℝ)..T, cellTailNetCost u σ S r) ≤
      (∫ r in (0:ℝ)..T, J r) / (σ * K^2) := by
  exact periodic_uv_majorant hs hσ hK ht S cut
    (fun _ _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
    (fun _ _ _ _ => le_rfl) hi hf

/-- If all unresolved atoms carry at least b nats of information each,
their total Shannon contribution pays for their mass. Zero total weight
and zero atoms need no positivity convention for the logarithm. -/
theorem shannon_atom_charge {x J b : ℝ} (hx : 0 ≤ x) (hj : 0 ≤ J) (hb : 0 < b)
    (cap : x ≤ J * Real.exp (-b)) :
    x ≤ J / b * (-(x / J) * Real.log (x / J)) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have pos : 0 < J := by
    by_contra! hn
    rw [le_antisymm hn hj, zero_mul] at cap
    exact h.not_ge cap
  have l := Real.log_le_log (div_pos h pos) ((div_le_iff₀ pos).mpr (by rwa [mul_comm]))
  rw [Real.log_exp] at l
  field_simp
  linarith only [l]

/-- Hybrid spectral and Shannon certificate. H counts only the omitted
atoms of the normalized half-derivative force spectrum, in nats.
The finite set can include heavy outliers above the radial cutoff. -/
theorem periodic_uv_shannon
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hs : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {σ K T b : ℝ} (hσ : 0 < σ) (hK : 0 < K) (ht : 0 ≤ T) (hb : 0 < b)
    (S : Finset (Fin 3 → ℤ)) (cut : ∀ k ∉ S, K ≤ cellFrequency k)
    {J H : ℝ → ℝ}
    (hf : ∀ r ∈ Icc 0 T, HasSum (fun k => cellFrequency k *
      ‖periodicLambForce cellSolenoidal u r k‖ ^ 2) (J r))
    (cap : ∀ r ∈ Icc 0 T, ∀ k ∉ S, cellFrequency k *
      ‖periodicLambForce cellSolenoidal u r k‖ ^ 2 ≤ J r * Real.exp (-b))
    (hh : ∀ r ∈ Icc 0 T, HasSum (fun k => if k ∈ S then 0 else
      let x := cellFrequency k * ‖periodicLambForce cellSolenoidal u r k‖ ^ 2 / J r;
      -x * Real.log x) (H r))
    (hi : IntervalIntegrable (fun r => J r / b * H r) volume 0 T) :
    (∫ r in (0:ℝ)..T, cellTailNetCost u σ S r) ≤
      (∫ r in (0:ℝ)..T, J r / b * H r) / (σ * K^2) := by
  let f := fun r k => cellFrequency k * ‖periodicLambForce cellSolenoidal u r k‖ ^ 2
  let W := fun r k => J r / b * (if k ∈ S then 0 else
    -(f r k / J r) * Real.log (f r k / J r))
  have nn (r k) : 0 ≤ f r k := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have pay (r) (hr : r ∈ Icc 0 T) (k) (hk : k ∉ S) : f r k ≤ W r k := by
    have pos : 0 ≤ J r := (tsum_nonneg (nn r)).trans_eq (hf r hr).tsum_eq
    unfold W
    rw [ite_eq_right hk]
    exact shannon_atom_charge (nn r k) pos hb (cap r hr k hk)
  refine periodic_uv_majorant hs hσ hK ht S cut (W := W) ?_ pay hi
    (fun r hr => (hh r hr).mul_left (J r / b))
  intro r hr k
  by_cases hk : k ∈ S
  · simp [W,hk]
  · exact (nn r k).trans (pay r hr k hk)


/-- A signed local linear envelope gives a precise multiplicative bound.
Only the closed subinterval under consideration is used. -/
theorem signed_linear_growth {Z P c : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hz : ContinuousOn Z (Icc s t)) (hc : ContinuousOn c (Icc s t))
    (hd : ∀ r ∈ Ioo s t, HasDerivAt Z (P r) r)
    (hp : ∀ r ∈ Ioo s t, P r ≤ c r * Z r) :
    Z t ≤ Z s * Real.exp (∫ r in s..t, c r) := by
  let m := fun x => ∫ r in s..x, c r
  have prim : ContinuousOn m (Icc s t) ∧
      ∀ r ∈ Ioo s t, HasDerivAt m (c r) r := by
    simpa only [zero_add] using slab_primitive (f := fun r => c r)
      hc 0
  let F := fun r => Z r * Real.exp (-m r)
  have d (r) (h : r ∈ Ioo s t) := (hd r h).mul (prim.2 r h).neg.exp
  have anti : AntitoneOn F (Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (hz.mul (Real.continuous_exp.comp_continuousOn prim.1.neg))
    · rw [interior_Icc]
      exact fun r h => (d r h).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      change deriv F r ≤ 0
      have eq : deriv F r = _ := (d r hr).deriv
      rw [eq]
      simp only [Pi.neg_apply]
      linarith only [mul_le_mul_of_nonneg_right (hp r hr) (Real.exp_pos (-m r)).le]
  have a := anti ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst
  unfold F at a
  rw [show m s = 0 by simp [m],neg_zero,Real.exp_zero,mul_one,Real.exp_neg,
    ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at a
  exact a

/-- A signed local cubic envelope gives a precise multiplicative bound.
Only the closed subinterval under consideration is used. -/
theorem signed_cubic_growth {Z P c : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hz : ContinuousOn Z (Icc s t)) (hc : ContinuousOn c (Icc s t))
    (hd : ∀ r ∈ Ioo s t, HasDerivAt Z (P r) r)
    (hp : ∀ r ∈ Ioo s t, P r ≤ c r * Z r ^ 3) :
    Z t ≤ Z s * Real.exp (∫ r in s..t, c r * Z r ^ 2) := by
  refine signed_linear_growth (c := fun r => c r * Z r ^ 2) hst hz (hc.mul (hz.pow 2)) hd ?_
  intro r hr
  linarith only [hp r hr]

/-- Choose the smaller rate before integrating. This also works through
zeros and switches between the two comparisons without differentiating them. -/
theorem signed_mixed_growth {Z P G c : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hz : ContinuousOn Z (Icc s t)) (hG : ContinuousOn G (Icc s t))
    (hc : ContinuousOn c (Icc s t)) (hd : ∀ r ∈ Ioo s t, HasDerivAt Z (P r) r)
    (hg : ∀ r ∈ Ioo s t, P r ≤ G r * Z r)
    (hp : ∀ r ∈ Ioo s t, P r ≤ c r * Z r ^ 3) :
    Z t ≤ Z s * Real.exp (∫ r in s..t, min (G r) (c r * Z r ^ 2)) := by
  refine signed_linear_growth (c := fun r => min (G r) (c r * Z r ^ 2)) hst hz
    (hG.inf (hc.mul (hz.pow 2))) hd ?_
  intro r hr
  rcases le_total (G r) (c r * Z r ^ 2) with h|h
  · rw [min_eq_left h]
    exact hg r hr
  · rw [min_eq_right h]
    linarith only [hp r hr]

/-- Backward time and dissipation tests for the same signed envelope.
The positivity needed to divide is recovered from the terminal height. -/
theorem signed_cubic_inverse {Z P c : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hz : ContinuousOn Z (Icc s t)) (hc : ContinuousOn c (Icc s t))
    (hd : ∀ r ∈ Ioo s t, HasDerivAt Z (P r) r)
    (hp : ∀ r ∈ Ioo s t, P r ≤ c r * Z r ^ 3) (ht : 0 < Z t) :
    0 < Z s ∧
    (Z s)⁻¹ - (Z t)⁻¹ ≤ (∫ r in s..t, c r * Z r) ∧
    ((Z s)^2)⁻¹ - ((Z t)^2)⁻¹ ≤ 2 * ∫ r in s..t, c r := by
  have pos (r) (hr : r ∈ Icc s t) : 0 < Z r := by
    have sub : Icc r t ⊆ Icc s t := Icc_subset_Icc_left hr.1
    have h := signed_cubic_growth hr.2 (hz.mono sub) (hc.mono sub)
      (fun x hx => hd x ⟨hr.1.trans_lt hx.1,hx.2⟩)
      (fun x hx => hp x ⟨hr.1.trans_lt hx.1,hx.2⟩)
    by_contra! hn
    exact ht.not_ge (h.trans (mul_nonpos_of_nonpos_of_nonneg hn (Real.exp_pos _).le))
  refine ⟨pos s ⟨le_rfl,hst⟩,?_,?_⟩
  · have H := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
      (g := fun r => -(Z r)⁻¹) (g' := fun r => -(-P r / (Z r)^2))
      (φ := fun r => c r * Z r) hst (hz.inv₀ (fun r h => (pos r h).ne')).neg
      (fun r h => ((hd r h).inv (pos r (Ioo_subset_Icc_self h)).ne').neg.hasDerivWithinAt)
      (hc.mul hz).integrableOn_Icc (fun r h => by
        have hr := pos r (Ioo_subset_Icc_self h)
        rw [neg_div,neg_neg,div_le_iff₀ (by positivity : 0 < (Z r)^2)]
        linarith only [hp r h])
    linarith only [H]
  · have hzn : ContinuousOn (fun r => -((Z r)^2)⁻¹) (Icc s t) :=
      ContinuousOn.neg (f := fun r => ((Z r)^2)⁻¹)
        (ContinuousOn.inv₀ (f := fun r => Z r ^ 2) (ContinuousOn.pow (f := Z) hz 2)
          (fun r h => pow_ne_zero _ (pos r h).ne'))
    have H := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
      (g := fun r => -((Z r)^2)⁻¹) (g' := fun r => -(-(2 * Z r * P r) / ((Z r)^2)^2))
      (φ := fun r => 2 * c r) hst hzn
      (fun r h => by
        have d := (((hd r h).pow 2).inv
          (pow_ne_zero _ (pos r (Ioo_subset_Icc_self h)).ne')).neg.hasDerivWithinAt (s := Ioi r)
        simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at d
        exact d)
      (hc.const_mul 2).integrableOn_Icc (fun r h => by
        have hr := pos r (Ioo_subset_Icc_self h)
        rw [neg_div,neg_neg,div_le_iff₀ (by positivity : 0 < ((Z r)^2)^2)]
        linarith only [mul_le_mul_of_nonneg_left (hp r h) hr.le])
    rw [intervalIntegral.integral_const_mul] at H
    linarith only [H]

/-- Necessary simultaneous tests at a finite singular endpoint.
No solution or continuity is required at T. The coefficient may be
negative, so all three integrals retain cancellation. -/
theorem signed_concentration_cone {Z P c : ℝ → ℝ} {s T : ℝ}
    (hz : ContinuousOn Z (Ico s T)) (hc : ContinuousOn c (Ico s T))
    (hd : ∀ r ∈ Ioo s T, HasDerivAt Z (P r) r)
    (hp : ∀ r ∈ Ioo s T, P r ≤ c r * Z r ^ 3)
    (hu : ∀ R : ℝ, ∃ t ∈ Ioo s T, R < Z t) :
    0 < Z s ∧ ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, ∃ t ∈ Ioo s T,
      R < Z t ∧
      ((Z s)^2)⁻¹ - ε < 2 * (∫ r in s..t, c r) ∧
      (Z s)⁻¹ - ε < (∫ r in s..t, c r * Z r) ∧
      R < ∫ r in s..t, c r * Z r ^ 2 := by
  have sub (t) (ht : t ∈ Ioo s T) : Icc s t ⊆ Ico s T :=
    fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have inn (t) (ht : t ∈ Ioo s T) : Ioo s t ⊆ Ioo s T :=
    fun _ h => ⟨h.1,h.2.trans ht.2⟩
  have back (t) (ht : t ∈ Ioo s T) (h : 0 < Z t) :=
    signed_cubic_inverse ht.1.le (hz.mono (sub t ht)) (hc.mono (sub t ht))
      (fun r hr => hd r (inn t ht hr)) (fun r hr => hp r (inn t ht hr)) h
  obtain ⟨u,hu₁,hu₂⟩ := hu 0
  have hs := (back u hu₁ hu₂).1
  refine ⟨hs,?_⟩
  intro ε he R
  obtain ⟨t,ht,large⟩ := hu (max (max R (Z s * Real.exp R)) (max 1 ε⁻¹))
  obtain ⟨⟨hr,hg⟩,h1,hi⟩ := And.intro (max_lt_iff.mp (max_lt_iff.mp large).1)
    (max_lt_iff.mp (max_lt_iff.mp large).2)
  have ht₀ : 0 < Z t := by linarith only [h1]
  have small : (Z t)⁻¹ < ε := by
    rw [inv_lt_comm₀ ht₀ he]
    exact hi
  have small₂ : ((Z t)^2)⁻¹ < ε := by
    refine lt_of_le_of_lt ?_ small
    exact (inv_le_inv₀ (by positivity) ht₀).mpr (by nlinarith only [h1])
  have b := back t ht ht₀
  refine ⟨t,ht,hr,by linarith only [b.2.2,small₂],by linarith only [b.2.1,small],?_⟩
  have grow := signed_cubic_growth ht.1.le (hz.mono (sub t ht)) (hc.mono (sub t ht))
    (fun r h => hd r (inn t ht h)) (fun r h => hp r (inn t ht h))
  exact Real.exp_lt_exp.mp ((mul_lt_mul_iff_right₀ hs).mp (hg.trans_le grow))

/-- A target height can be certified by a different test at each endpoint.
The three thresholds are attained together along Z' = c Z³. -/
theorem signed_cubic_height {Z P c : ℝ → ℝ} {s t L : ℝ}
    (hst : s ≤ t) (hL : 0 < L)
    (hz : ContinuousOn Z (Icc s t)) (hc : ContinuousOn c (Icc s t))
    (hd : ∀ r ∈ Ioo s t, HasDerivAt Z (P r) r)
    (hp : ∀ r ∈ Ioo s t, P r ≤ c r * Z r ^ 3)
    (budget : 2 * (∫ r in s..t, c r) ≤ ((Z s)^2)⁻¹ - (L^2)⁻¹ ∨
      (∫ r in s..t, c r * Z r) ≤ (Z s)⁻¹ - L⁻¹ ∨
      Z s * Real.exp (∫ r in s..t, c r * Z r ^ 2) ≤ L) :
    Z t ≤ L := by
  by_contra! large
  have pos := hL.trans large
  have b := signed_cubic_inverse hst hz hc hd hp pos
  rcases budget with time|mass|critical
  · have h := (inv_lt_inv₀ (pow_pos pos 2) (pow_pos hL 2)).mpr
      (show L^2 < Z t ^2 by nlinarith only [large,hL])
    linarith only [h,b.2.2,time]
  · have h := (inv_lt_inv₀ pos hL).mpr large
    linarith only [h,b.2.1,mass]
  · exact large.not_ge ((signed_cubic_growth hst hz hc hd hp).trans critical)

/-- A local strain comparison for either geometry. D is the squared
vorticity gradient and M bounds the cubic strain moment. A signed
saving q Z³ accounts for orientation or a cutoff remainder. -/
theorem strain_window_height {Z P D M S q : ℝ → ℝ} {ν s t L : ℝ}
    (hn : 0 < ν) (hst : s ≤ t) (hL : 0 < L)
    (hz : ContinuousOn Z (Icc s t)) (hz₀ : ∀ r ∈ Ioo s t, 0 ≤ Z r)
    (hd : ∀ r ∈ Ioo s t, HasDerivAt Z (P r) r)
    (hD : ∀ r ∈ Ioo s t, 0 ≤ D r)
    (hi : ∀ r ∈ Ioo s t, 8 * M r ^ 4 ≤ S r ^ 6 * Z r ^ 3 * D r ^ 3)
    (ha : ∀ r ∈ Ioo s t, P r + ν * D r + q r * Z r ^ 3 ≤ 4 / Real.sqrt 54 * M r)
    (hS : ContinuousOn S (Icc s t)) (hq : ContinuousOn q (Icc s t))
    (budget : let c := fun r => S r ^ 6 / (864 * ν^3) - q r
      2 * (∫ r in s..t, c r) ≤ ((Z s)^2)⁻¹ - (L^2)⁻¹ ∨
      (∫ r in s..t, c r * Z r) ≤ (Z s)⁻¹ - L⁻¹ ∨
      Z s * Real.exp (∫ r in s..t, c r * Z r ^ 2) ≤ L) :
    Z t ≤ L := by
  let c := fun r => S r ^ 6 / (864 * ν^3) - q r
  have hc : ContinuousOn c (Icc s t) := ((hS.pow 6).div_const _).sub hq
  refine signed_cubic_height hst hL hz hc hd ?_ budget
  intro r hr
  have e := strain_viscous_envelope (hz₀ r hr) (hD r hr) hn (hi r hr)
  unfold c
  linarith only [e,ha r hr]


/-- A one-sided bound restricted to sufficiently high peaks suffices.
The height threshold and time window may depend on the start and slack. -/
theorem peak_terminal_profile {Z P c C : ℝ → ℝ} {s T : ℝ}
    (hz : ContinuousOn Z (Ico s T)) (hc : ContinuousOn c (Ico s T))
    (hd : ∀ r ∈ Ioo s T, HasDerivAt Z (P r) r)
    (hp : ∀ r ∈ Ioo s T, P r ≤ c r * Z r ^ 3)
    (hu : ∀ R : ℝ, ∃ t ∈ Ioo s T, R < Z t)
    (htail : ∀ r ∈ Ico s T, ∀ m : ℝ, C r < m → ∃ B : ℝ,
      ∀ᶠ t in 𝓝[<] T, B < Z t → 2 * (∫ x in r..t, c x) < m) :
    ∀ r ∈ Ico s T, 0 < C r ∧ (Real.sqrt (C r))⁻¹ ≤ Z r := by
  intro r hr
  have later (a : ℝ) (ha : a ∈ Ico s T) (R : ℝ) : ∃ t ∈ Ioo a T, R < Z t := by
    obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
      (hz.mono (show Icc s a ⊆ Ico s T from fun _ h => ⟨h.1,h.2.trans_lt ha.2⟩))
    obtain ⟨t,ht,h⟩ := hu (max R B)
    refine ⟨t,⟨?_,ht.2⟩,(max_lt_iff.mp h).1⟩
    exact lt_of_not_ge fun hta => (max_lt_iff.mp h).2.not_ge (hB ⟨t,⟨ht.1.le,hta⟩,rfl⟩)
  have sub : Ico r T ⊆ Ico s T := fun _ h => ⟨hr.1.trans h.1,h.2⟩
  have inn : Ioo r T ⊆ Ioo s T := fun _ h => ⟨hr.1.trans_lt h.1,h.2⟩
  have b := signed_concentration_cone (hz.mono sub) (hc.mono sub)
    (fun x h => hd x (inn h)) (fun x h => hp x (inn h)) (later r hr)
  have pos := b.1
  have key : ((Z r)^2)⁻¹ ≤ C r := by
    by_contra! h
    let m := (C r + ((Z r)^2)⁻¹) / 2
    obtain ⟨H,ev⟩ := htail r hr m (by unfold m; linarith)
    obtain ⟨a,ha,small⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hr.2).mp ev
    obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
      (hz.mono (show Icc r a ⊆ Ico s T from fun _ hx => ⟨hr.1.trans hx.1,hx.2.trans_lt ha⟩))
    obtain ⟨t,ht,large,time,_⟩ := b.2 (((Z r)^2)⁻¹ - m) (by unfold m; linarith) (max H B)
    have hat := lt_of_not_ge (show ¬ t ≤ a from fun hta => (max_lt_iff.mp large).2.not_ge (hB ⟨t,⟨ht.1.le,hta⟩,rfl⟩))
    have sm : 2 * (∫ x in r..t, c x) < m := small ⟨hat,ht.2⟩ (max_lt_iff.mp large).1
    linarith only [sm,time]
  have cp : 0 < C r := lt_of_lt_of_le (by positivity) key
  refine ⟨cp,?_⟩
  have v := Real.sqrt_le_sqrt key
  rw [Real.sqrt_inv,Real.sqrt_sq pos.le] at v
  exact (inv_le_comm₀ (Real.sqrt_pos.2 cp) pos).mpr v

/-- A finite signed terminal integral forces a pointwise lower profile.
C is twice the improper integral. No continuity of c at T is needed. -/
theorem signed_terminal_profile {Z P c C : ℝ → ℝ} {s T : ℝ}
    (hz : ContinuousOn Z (Ico s T)) (hc : ContinuousOn c (Ico s T))
    (hd : ∀ r ∈ Ioo s T, HasDerivAt Z (P r) r)
    (hp : ∀ r ∈ Ioo s T, P r ≤ c r * Z r ^ 3)
    (hu : ∀ R : ℝ, ∃ t ∈ Ioo s T, R < Z t)
    (htail : ∀ r ∈ Ico s T, Tendsto (fun t => 2 * ∫ x in r..t, c x) (𝓝[<] T) (𝓝 (C r))) :
    ∀ r ∈ Ico s T, 0 < C r ∧ (Real.sqrt (C r))⁻¹ ≤ Z r := by
  refine peak_terminal_profile (C := C) hz hc hd hp hu ?_
  intro r hr m hm
  refine ⟨0,?_⟩
  filter_upwards [(htail r hr).eventually (Iio_mem_nhds hm)] with t ht
  exact fun _ => ht

/-- The concentration profile charges every compact subinterval.
For the unforced energy balance the left side times 2ν is a lower
bound on kinetic energy lost. -/
theorem signed_terminal_mass {Z P c C : ℝ → ℝ} {s T a b : ℝ}
    (hz : ContinuousOn Z (Ico s T)) (hc : ContinuousOn c (Ico s T))
    (hd : ∀ r ∈ Ioo s T, HasDerivAt Z (P r) r)
    (hp : ∀ r ∈ Ioo s T, P r ≤ c r * Z r ^ 3)
    (hu : ∀ R : ℝ, ∃ t ∈ Ioo s T, R < Z t)
    (htail : ∀ r ∈ Ico s T, Tendsto (fun t => 2 * ∫ x in r..t, c x) (𝓝[<] T) (𝓝 (C r)))
    (hC : ContinuousOn C (Ico s T)) (ha : s ≤ a) (hab : a ≤ b) (hb : b < T) :
    (∫ r in a..b, (Real.sqrt (C r))⁻¹) ≤ ∫ r in a..b, Z r := by
  have sub : Icc a b ⊆ Ico s T := fun _ h => ⟨ha.trans h.1,h.2.trans_lt hb⟩
  have low := signed_terminal_profile hz hc hd hp hu htail
  have cont : ContinuousOn (fun r => (Real.sqrt (C r))⁻¹) (Icc a b) :=
    (Real.continuous_sqrt.comp_continuousOn (hC.mono sub)).inv₀
      (fun r hr => (Real.sqrt_pos.2 (low r (sub hr)).1).ne')
  exact intervalIntegral.integral_mono_on hab (cont.intervalIntegrable_of_Icc hab)
    ((hz.mono sub).intervalIntegrable_of_Icc hab) (fun r hr => (low r (sub hr)).2)

/-- Sharp logarithmic borderline. The terminal clock is twice the
signed integral. A bound by K²h²(1+log(h₀/h))² gives a finite ceiling
for the iterated logarithm at every interior endpoint under concentration. -/
theorem terminal_log_cost {Z C : ℝ → ℝ} {s T t K : ℝ}
    (hst : s ≤ t) (ht : t < T) (hk : 0 < K)
    (hz : ContinuousOn Z (Ico s T))
    (low : ∀ r ∈ Ico s T, 0 < C r ∧ (Real.sqrt (C r))⁻¹ ≤ Z r)
    (cap : ∀ r ∈ Ico s T,
      C r ≤ (K * (T-r) * (1 + Real.log (T-s) - Real.log (T-r)))^2) :
    Real.log (1 + Real.log (T-s) - Real.log (T-t)) ≤ K * ∫ x in s..t, Z x := by
  let w := fun r => 1 + Real.log (T-s) - Real.log (T-r)
  let m := fun r => ∫ x in s..r, Z x
  have sub : Icc s t ⊆ Ico s T := fun _ h => ⟨h.1,h.2.trans_lt ht⟩
  have gap (r) (h : r ∈ Icc s t) : 0 < T-r := sub_pos.mpr (sub h).2
  have hw (r) (h : r ∈ Icc s t) : 0 < w r := by
    unfold w
    linarith only [Real.log_le_log (gap r h) (sub_le_sub_left h.1 T)]
  have prim : ContinuousOn m (Icc s t) ∧ ∀ r ∈ Ioo s t, HasDerivAt m (Z r) r := by
    simpa only [zero_add] using slab_primitive (hz.mono sub) 0
  have cw : ContinuousOn w (Icc s t) := continuousOn_const.sub
    ((continuousOn_const.sub continuousOn_id).log (fun r h => (gap r h).ne'))
  have d (r) (h : r ∈ Ioo s t) :
      HasDerivAt (fun x => Real.log (w x) - K * m x)
        (-(-1 / (T-r)) / w r - K * Z r) r := by
    have hr := Ioo_subset_Icc_self h
    exact (((((hasDerivAt_id' r).const_sub T).log (gap r hr).ne').const_sub
      (1 + Real.log (T-s))).log (hw r hr).ne').sub ((prim.2 r h).const_mul K)
  have anti : AntitoneOn (fun x => Real.log (w x) - K * m x) (Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s t)
      ((cw.log (fun r h => (hw r h).ne')).sub (prim.1.const_mul K))
    · rw [interior_Icc]
      exact fun r h => (d r h).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r h
      change deriv (fun x => Real.log (w x) - K * m x) r ≤ 0
      rw [(d r h).deriv,sub_nonpos]
      have hr := Ioo_subset_Icc_self h
      have g := gap r hr
      have p := hw r hr
      have b := Real.sqrt_le_sqrt (cap r (sub hr))
      change Real.sqrt (C r) ≤ Real.sqrt ((K * (T-r) * w r)^2) at b
      rw [Real.sqrt_sq (by positivity : 0 ≤ K * (T-r) * w r)] at b
      have l := ((inv_le_inv₀ (by positivity : 0 < K * (T-r) * w r) (Real.sqrt_pos.2 (low r (sub hr)).1)).mpr b).trans (low r (sub hr)).2
      calc
        _ = K * (K * (T-r) * w r)⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left l hk.le
  have a := anti ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst
  dsimp only at a
  rw [show w s = 1 by unfold w; ring,Real.log_one,show m s = 0 by simp [m],
    mul_zero,sub_zero,sub_nonpos] at a
  exact a

/-- Only high peaks need to satisfy the terminal bound. No improper
integral or common time window for the different starts is required. -/
theorem peak_log_exclusion {Z P c C : ℝ → ℝ} {s T K M : ℝ}
    (hk : 0 < K) (hz : ContinuousOn Z (Ico s T)) (hc : ContinuousOn c (Ico s T))
    (hd : ∀ r ∈ Ioo s T, HasDerivAt Z (P r) r)
    (hp : ∀ r ∈ Ioo s T, P r ≤ c r * Z r ^ 3)
    (htail : ∀ r ∈ Ico s T, ∀ m : ℝ, C r < m → ∃ B : ℝ,
      ∀ᶠ t in 𝓝[<] T, B < Z t → 2 * (∫ x in r..t, c x) < m)
    (cap : ∀ r ∈ Ico s T,
      C r ≤ (K * (T-r) * (1 + Real.log (T-s) - Real.log (T-r)))^2)
    (mass : ∀ t ∈ Ico s T, (∫ x in s..t, Z x) ≤ M) :
    ∃ R : ℝ, ∀ t ∈ Ioo s T, Z t ≤ R := by
  by_contra! hu
  have low := peak_terminal_profile hz hc hd hp hu htail
  obtain ⟨u,hu',_⟩ := hu 0
  have hs := hu'.1.trans hu'.2
  let d := 1 + Real.log (T-s) - Real.exp (K*M)
  obtain ⟨t,ht,lt⟩ := exists_between (max_lt hs (sub_lt_self T (Real.exp_pos d)))
  obtain ⟨st,near⟩ := max_lt_iff.mp ht
  have cost := (terminal_log_cost st.le lt hk hz low cap).trans
    (mul_le_mul_of_nonneg_left (mass t ⟨st.le,lt⟩) hk.le)
  have l := Real.log_lt_log (sub_pos.mpr lt) (show T-t < Real.exp d by linarith only [near])
  rw [Real.log_exp] at l
  unfold d at l
  have h : Real.exp (K*M) < 1 + Real.log (T-s) - Real.log (T-t) := by linarith only [l]
  have a := Real.log_lt_log (Real.exp_pos _) h
  rw [Real.log_exp] at a
  exact cost.not_gt a

/-- Finite total mass excludes unbounded growth at the logarithmic
borderline, even for a sign-changing coefficient. -/
theorem signed_log_exclusion {Z P c C : ℝ → ℝ} {s T K M : ℝ}
    (hk : 0 < K) (hz : ContinuousOn Z (Ico s T)) (hc : ContinuousOn c (Ico s T))
    (hd : ∀ r ∈ Ioo s T, HasDerivAt Z (P r) r)
    (hp : ∀ r ∈ Ioo s T, P r ≤ c r * Z r ^ 3)
    (htail : ∀ r ∈ Ico s T, Tendsto (fun t => 2 * ∫ x in r..t, c x) (𝓝[<] T) (𝓝 (C r)))
    (cap : ∀ r ∈ Ico s T,
      C r ≤ (K * (T-r) * (1 + Real.log (T-s) - Real.log (T-r)))^2)
    (mass : ∀ t ∈ Ico s T, (∫ x in s..t, Z x) ≤ M) :
    ∃ R : ℝ, ∀ t ∈ Ioo s T, Z t ≤ R := by
  refine peak_log_exclusion hk hz hc hd hp ?_ cap mass
  intro r hr m hm
  refine ⟨0,?_⟩
  filter_upwards [(htail r hr).eventually (Iio_mem_nhds hm)] with t ht
  exact fun _ => ht

/-- Local kinetic energy balance supplies the uniform mass budget.
Both geometries use half-enstrophy. Only the preterminal interval enters. -/
theorem energy_log_exclusion {Z P c C E : ℝ → ℝ} {s T K ν : ℝ}
    (hn : 0 < ν) (hk : 0 < K)
    (hz : ContinuousOn Z (Ico s T)) (hc : ContinuousOn c (Ico s T))
    (hd : ∀ r ∈ Ioo s T, HasDerivAt Z (P r) r)
    (hp : ∀ r ∈ Ioo s T, P r ≤ c r * Z r ^ 3)
    (htail : ∀ r ∈ Ico s T, Tendsto (fun t => 2 * ∫ x in r..t, c x) (𝓝[<] T) (𝓝 (C r)))
    (cap : ∀ r ∈ Ico s T,
      C r ≤ (K * (T-r) * (1 + Real.log (T-s) - Real.log (T-r)))^2)
    (he : ContinuousOn E (Ico s T)) (h₀ : ∀ r ∈ Ico s T, 0 ≤ E r)
    (balance : ∀ r ∈ Ioo s T, HasDerivAt E (-(2*ν) * Z r) r) :
    ∃ R : ℝ, ∀ t ∈ Ioo s T, Z t ≤ R := by
  refine signed_log_exclusion (M := E s / (2*ν)) hk hz hc hd hp htail cap ?_
  intro t ht
  have sub : Icc s t ⊆ Ico s T := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (he.mono sub)
    (f' := fun r => -(2*ν) * Z r)
    (fun r hr => (balance r ⟨hr.1,hr.2.trans ht.2⟩).hasDerivWithinAt)
    (((hz.mono sub).const_mul (-(2*ν))).intervalIntegrable_of_Icc ht.1)
  rw [intervalIntegral.integral_const_mul] at eq
  rw [le_div_iff₀ (by positivity : 0 < 2*ν)]
  linarith only [eq,h₀ t ht]

/-- Sharpness on the mass side. For every p > 0 the profile with
clock h²(1-log h)^(2+2p) has mass at most 1/p, yet exceeds every
finite height on the open unit interval. -/
theorem supercritical_log_profile {p : ℝ} (hp : 0 < p) :
    let w := fun x : ℝ => 1 - Real.log (1-x)
    let Z := fun x : ℝ => ((1-x) * w x ^ (1+p))⁻¹
    (∀ t ∈ Ico (0:ℝ) 1, (∫ x in (0:ℝ)..t, Z x) = (1 - w t ^ (-p)) / p ∧
      (∫ x in (0:ℝ)..t, Z x) ≤ 1/p) ∧
    ∀ R : ℝ, ∃ t ∈ Ioo (0:ℝ) 1, R < Z t := by
  intro w Z
  constructor
  · intro t ht
    have g (x) (hx : x ∈ Icc (0:ℝ) t) : 0 < 1-x := sub_pos.mpr (hx.2.trans_lt ht.2)
    have h (x) (hx : x ∈ Icc (0:ℝ) t) : 0 < w x :=
      sub_pos.mpr ((Real.log_nonpos (g x hx).le (sub_le_self _ hx.1)).trans_lt zero_lt_one)
    have cw : ContinuousOn w (Icc 0 t) := continuousOn_const.sub
      ((continuousOn_const.sub continuousOn_id).log (fun x hx => (g x hx).ne'))
    have cz : ContinuousOn Z (Icc 0 t) := by
      apply ContinuousOn.inv₀ ((continuousOn_const.sub continuousOn_id).mul
        (cw.rpow_const (fun x hx => Or.inl (h x hx).ne')))
      intro x hx
      exact (mul_pos (g x hx) (Real.rpow_pos_of_pos (h x hx) _)).ne'
    let F := fun x => (1 - w x ^ (-p)) / p
    have cf : ContinuousOn F (Icc 0 t) :=
      (continuousOn_const.sub (cw.rpow_const (fun x hx => Or.inl (h x hx).ne'))).div_const _
    have d (x) (hx : x ∈ Ioo (0:ℝ) t) : HasDerivWithinAt F (Z x) (Ioi x) x := by
      have a := g x (Ioo_subset_Icc_self hx)
      have b := h x (Ioo_subset_Icc_self hx)
      have dw : HasDerivAt w (-(-1/(1-x))) x :=
        (((hasDerivAt_id' x).const_sub 1).log a.ne').const_sub 1
      have e := (((dw.rpow_const (p := -p) (Or.inl b.ne')).const_sub 1).div_const p)
      have eq : (-( -(-1/(1-x)) * -p * w x ^ (-p-1))) / p = Z x := by
        unfold Z
        rw [show -p-1 = -(1+p) by ring,Real.rpow_neg b.le]
        have k := Real.rpow_pos_of_pos b (1+p)
        field_simp
      rw [← eq]
      exact e.hasDerivWithinAt
    have eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 cf d
      (cz.intervalIntegrable_of_Icc ht.1)
    rw [show F 0 = 0 by simp [F,w],sub_zero] at eq
    refine ⟨eq,eq.trans_le ?_⟩
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_pos_of_pos (h t ⟨ht.1,le_rfl⟩) _).le) hp.le
  · intro R
    obtain ⟨y,hy,large⟩ := ((eventually_gt_atTop (1:ℝ)).and
      ((tendsto_exp_div_rpow_atTop (1+p)).eventually (eventually_gt_atTop (R * Real.exp 1)))).exists
    refine ⟨1 - Real.exp (1-y),⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)),
      sub_lt_self _ (Real.exp_pos _)⟩,?_⟩
    change R * Real.exp 1 < Real.exp y / y ^ (1+p) at large
    unfold Z w
    rw [sub_sub_cancel,Real.log_exp,sub_sub_cancel,Real.exp_sub]
    have k := Real.rpow_pos_of_pos (show 0 < y by linarith) (1+p)
    field_simp at large ⊢
    linarith only [large]


/-- Invert a vanishing positive scale to realize a signed cubic evolution.
The coefficient is fixed by the scale and its first derivative. -/
theorem reciprocal_terminal_dynamics {g D : ℝ → ℝ} {s T : ℝ}
    (hg : ContinuousOn g (Ico s T)) (hd : ContinuousOn D (Ico s T))
    (pos : ∀ r ∈ Ico s T, 0 < g r)
    (der : ∀ r ∈ Ioo s T, HasDerivAt g (D r) r)
    (vanish : Tendsto g (𝓝[<] T) (𝓝 0)) :
    let Z := fun r => (g r)⁻¹
    let c := fun r => -(g r * D r)
    ContinuousOn Z (Ico s T) ∧ ContinuousOn c (Ico s T) ∧
    (∀ r ∈ Ioo s T, HasDerivAt Z (c r * Z r ^ 3) r) ∧
    ∀ r ∈ Ico s T, Tendsto (fun t => 2 * ∫ x in r..t, c x) (𝓝[<] T) (𝓝 (g r ^ 2)) := by
  intro Z c
  have hc : ContinuousOn c (Ico s T) := (hg.mul hd).neg
  refine ⟨hg.inv₀ (fun r h => (pos r h).ne'),hc,?_,?_⟩
  · intro r h
    have a := pos r ⟨h.1.le,h.2⟩
    have e : c r * Z r ^ 3 = -(D r) / (g r)^2 := by unfold c Z; field_simp
    rw [e]
    exact (der r h).inv a.ne'
  · intro r hr
    have lim : Tendsto (fun t => g r ^ 2 - g t ^ 2) (𝓝[<] T) (𝓝 (g r ^ 2)) := by
      simpa using (vanish.pow 2).const_sub (g r ^ 2)
    apply lim.congr'
    filter_upwards [Ioo_mem_nhdsLT hr.2] with t ht
    have sub : Icc r t ⊆ Ico s T := fun _ h => ⟨hr.1.trans h.1,h.2.trans_lt ht.2⟩
    have eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1.le
      ((hg.mono sub).pow 2) (f' := fun x => (-2:ℝ) * c x)
      (fun x hx => by
        have a := (der x ⟨hr.1.trans_lt hx.1,hx.2.trans ht.2⟩).pow 2
        have e : (-2:ℝ) * c x = (2:ℕ) * g x ^ (2-1:ℕ) * D x := by unfold c; norm_num; ring
        rw [e]
        exact a.hasDerivWithinAt)
      (((hc.mono sub).const_mul (-2)).intervalIntegrable_of_Icc ht.1.le)
    rw [intervalIntegral.integral_const_mul] at eq
    simp only [Pi.pow_apply] at eq
    linarith only [eq]

/-- Every fixed logarithmic power is dominated by the remaining time. -/
theorem log_scale_vanish (q : ℝ) :
    Tendsto (fun x : ℝ => (1-x) * (1 - Real.log (1-x)) ^ q) (𝓝[<] 1) (𝓝 0) := by
  let w := fun x : ℝ => 1 - Real.log (1-x)
  have top : Tendsto w (𝓝[<] 1) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (1:ℝ) (Real.exp_pos (1-b)))] with x hx
    have a := Real.log_lt_log (sub_pos.mpr hx.2)
      (show 1-x < Real.exp (1-b) by linarith only [hx.1])
    rw [Real.log_exp] at a
    unfold w
    linarith
  have l := (tendsto_inv_atTop_zero.comp ((tendsto_exp_div_rpow_atTop q).comp top)).const_mul
    (Real.exp 1)
  rw [mul_zero] at l
  apply l.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
  change Real.exp 1 * (Real.exp (w x) / w x ^ q)⁻¹ = (1-x) * w x ^ q
  have e : Real.exp (w x) = Real.exp 1 / (1-x) := by
    unfold w
    rw [Real.exp_sub,Real.exp_log (sub_pos.mpr hx.2)]
  rw [e,inv_div]
  have := sub_pos.mpr hx.2
  field_simp

/-- Scalar sharpness with the full energy identity. Every p > 0 gives
an exact cubic trajectory diverging at 1. Its terminal integral is the
square of h(1-log h)^(1+p). No spatial velocity is asserted. -/
theorem supercritical_log_dynamics {p ν : ℝ} (hp : 0 < p) (hn : 0 < ν) :
    let w := fun x : ℝ => 1 - Real.log (1-x)
    let g := fun x : ℝ => (1-x) * w x ^ (1+p)
    let Z := fun x => (g x)⁻¹
    let E := fun x => 2*ν * (1/p - ∫ r in (0:ℝ)..x, Z r)
    ∃ c : ℝ → ℝ, ContinuousOn Z (Ico 0 1) ∧ ContinuousOn c (Ico 0 1) ∧
      ContinuousOn E (Ico 0 1) ∧ Tendsto Z (𝓝[<] 1) atTop ∧
      (∀ r ∈ Ico 0 1, 0 < E r ∧ E r = 2*ν * (w r ^ (-p) / p)) ∧
      (∀ r ∈ Ioo 0 1, HasDerivAt Z (c r * Z r ^ 3) r ∧
        HasDerivAt E (-(2*ν) * Z r) r) ∧
      ∀ r ∈ Ico 0 1, Tendsto (fun t => 2 * ∫ x in r..t, c x) (𝓝[<] 1) (𝓝 (g r ^ 2)) := by
  intro w g Z E
  have gap (x) (h : x ∈ Ico (0:ℝ) 1) : 0 < 1-x := sub_pos.mpr h.2
  have hw (x) (h : x ∈ Ico (0:ℝ) 1) : 0 < w x :=
    sub_pos.mpr ((Real.log_nonpos (gap x h).le (sub_le_self _ h.1)).trans_lt zero_lt_one)
  have cw : ContinuousOn w (Ico 0 1) := continuousOn_const.sub
    ((continuousOn_const.sub continuousOn_id).log (fun x h => (gap x h).ne'))
  have power (a : ℝ) : ContinuousOn (fun x => w x ^ a) (Ico 0 1) :=
    cw.rpow_const fun x h => Or.inl (hw x h).ne'
  have cg : ContinuousOn g (Ico 0 1) :=
    (continuousOn_const.sub continuousOn_id).mul (power _)
  have pos (x) (h : x ∈ Ico (0:ℝ) 1) : 0 < g x :=
    mul_pos (gap x h) (Real.rpow_pos_of_pos (hw x h) _)
  let D := fun x => -1 * w x ^ (1+p) + (1-x) *
    (-(-1/(1-x)) * (1+p) * w x ^ (1+p-1))
  have cd : ContinuousOn D (Ico 0 1) := by
    have a : ContinuousOn (fun x : ℝ => 1-x) (Ico 0 1) := continuousOn_const.sub continuousOn_id
    exact ((power _).const_mul (-1)).add (a.mul
      ((((continuousOn_const.div a (fun x h => (gap x h).ne')).neg).mul
        continuousOn_const).mul (power _)))
  have dg (x) (h : x ∈ Ioo (0:ℝ) 1) : HasDerivAt g (D x) x := by
    have hx : x ∈ Ico (0:ℝ) 1 := ⟨h.1.le,h.2⟩
    have dw : HasDerivAt w (-(-1/(1-x))) x :=
      (((hasDerivAt_id' x).const_sub 1).log (gap x hx).ne').const_sub 1
    exact ((hasDerivAt_id' x).const_sub 1).mul (dw.rpow_const (Or.inl (hw x hx).ne'))
  have van : Tendsto g (𝓝[<] 1) (𝓝 0) := log_scale_vanish _
  obtain ⟨cz,cc,dz,tail⟩ := reciprocal_terminal_dynamics cg cd pos dg van
  have limit : Tendsto Z (𝓝[<] 1) atTop := by
    have v : Tendsto g (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨van,?_⟩
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x h
      exact pos x ⟨h.1.le,h.2⟩
    exact tendsto_inv_nhdsGT_zero.comp v
  have eq (x) (h : x ∈ Ico (0:ℝ) 1) : E x = 2*ν * (w x ^ (-p) / p) := by
    have m : (∫ r in (0:ℝ)..x, Z r) = (1 - w x ^ (-p))/p :=
      ((supercritical_log_profile hp).1 x h).1
    unfold E
    rw [m]
    ring
  refine ⟨_,cz,cc,?_,limit,?_,?_,tail⟩
  · exact (((power (-p)).div_const p).const_mul (2*ν)).congr (fun x h => eq x h)
  · intro x h
    refine ⟨?_,eq x h⟩
    rw [eq x h]
    exact mul_pos (by positivity) (div_pos (Real.rpow_pos_of_pos (hw x h) _) hp)
  · intro x h
    obtain ⟨t,ht,lt⟩ := exists_between h.2
    have sub : Icc 0 t ⊆ Ico (0:ℝ) 1 := fun _ a => ⟨a.1,a.2.trans_lt lt⟩
    have d : HasDerivAt (fun y => ∫ r in (0:ℝ)..y, Z r) (Z x) x := by
      simpa only [zero_add] using (slab_primitive (cz.mono sub) 0).2 x ⟨h.1,ht⟩
    refine ⟨dz x h,?_⟩
    rw [neg_mul,← mul_neg]
    exact (d.const_sub (1/p)).const_mul (2*ν)


/-- A transverse circular wave with axial drift, in native coordinates. -/
def axialWave (k a b : ℝ) : VelocityField :=
  fun x => ![a * Real.cos (k*x 2), a * Real.sin (k*x 2), b]

theorem axialWave_smooth (k a b : ℝ) : ContDiff ℝ ∞ (axialWave k a b) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [axialWave] <;> fun_prop

theorem axialWave_deriv (k a b : ℝ) (x v : Space) :
    fderiv ℝ (axialWave k a b) x v =
      ![-a * Real.sin (k*x 2) * k * v 2, a * Real.cos (k*x 2) * k * v 2, 0] := by
  have h := (axialWave_smooth k a b).differentiable (by simp) x
  have d := (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x).const_mul k
  ext i
  change (ContinuousLinearMap.proj i).comp (fderiv ℝ (axialWave k a b) x) v = _
  rw [← fderiv_apply h]
  fin_cases i
  · change fderiv ℝ (fun y : Space => a * Real.cos (k*y 2)) x v = _
    rw [(d.cos.const_mul a).fderiv]
    simp
    ring
  · change fderiv ℝ (fun y : Space => a * Real.sin (k*y 2)) x v = _
    rw [(d.sin.const_mul a).fderiv]
    simp
    ring
  · change fderiv ℝ (fun _ : Space => b) x v = _
    simp

theorem axialWave_curl (k a b : ℝ) (x : Space) :
    staticCurl (axialWave k a b) x = axialWave k (-k*a) 0 x := by
  ext i
  simp only [staticCurl, axialWave_deriv]
  fin_cases i <;> norm_num [staticCurl, Fin.sum_univ_three, axialWave_deriv,
    cross_apply, basisVector, Pi.single_apply, axialWave] <;> ring

theorem axialWave_datum (n : ℕ) (a b : ℝ) :
    PeriodicInitialDatum (axialWave (n * (2 * Real.pi)) a b) := by
  refine ⟨axialWave_smooth _ _ _,?_,?_⟩
  · intro x
    norm_num [staticDivergence, axialWave_deriv, Fin.sum_univ_three, basisVector, Pi.single_apply]
  · intro x i
    by_cases h : i = 2
    · subst i
      simp [axialWave, basisVector, mul_add, Real.cos_add_nat_mul_two_pi,
        Real.sin_add_nat_mul_two_pi]
    · simp [axialWave, basisVector, Ne.symm h]

theorem axialWave_energy (k a b t : ℝ) :
    unitCellKineticEnergy (fun _ => axialWave k a b) t = (a^2+b^2)/2 := by
  have e (x : Space) : ‖EuclideanPDETransport.toEuclidean (axialWave k a b x)‖ ^ 2 = a^2+b^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, Fin.sum_univ_three, axialWave]
    nlinarith only [congrArg (fun z : ℝ => a^2 * z) (Real.sin_sq_add_cos_sq (k*x 2))]
  unfold unitCellKineticEnergy energy cubeIntegral
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, euclideanVelocity, e]
  rw [integral_const]
  simp [Measure.real, cubeMeasure, cube, Real.volume_Icc_pi]
  ring

theorem axialWave_enstrophy (k a b t : ℝ) :
    unitCellEnstrophy (fun _ => axialWave k a b) t = k^2 * a^2 / 2 := by
  have e : (fun r => vorticity (fun _ => axialWave k a b) r) =
      (fun _ : ℝ => axialWave k (-k*a) 0) := by
    funext r x
    exact axialWave_curl k a b x
  unfold unitCellEnstrophy euclideanVorticity
  rw [e]
  change unitCellKineticEnergy (fun _ => axialWave k (-k*a) 0) t = _
  rw [axialWave_energy]
  ring

/-- Any smooth profile depending on the third coordinate alone has
zero stretching, regardless of how many frequencies are present. -/
theorem axial_stretching_zero {u : VelocityEvolution} {t : ℝ}
    (hu : ContDiff ℝ ∞ (u t))
    (ha : ∀ x v : Space, v 2 = 0 → fderiv ℝ (u t) x v = 0) :
    unitCellVortexStretching u t = 0 := by
  have z (x : ESpace) : PSD (euclideanVelocity u) t x (euclideanVorticity u (t,x)) = 0 := by
    have hv : ContDiff ℝ ∞ (fun y => euclideanVelocity u (t,y)) :=
      toEuclidean.contDiff.comp (hu.comp toNative.contDiff)
    have chain := spatialDerivative_nativeVelocity (euclideanVelocity u)
      (t := t) (x := x) (hv.differentiable (by simp) x)
    rw [nativeVelocity_euclideanVelocity] at chain
    have hω : vorticity u t (toNative x) 2 = 0 := by
      unfold vorticity staticCurl
      rw [Fin.sum_univ_three, ha _ (basisVector 0) (by simp [basisVector]),
        ha _ (basisVector 1) (by simp [basisVector])]
      norm_num [cross_apply, basisVector, Pi.single_apply]
    have h : Navier.spatialDerivative u t (toNative x)
        (toNative (euclideanVorticity u (t,x))) = 0 := ha _ _ hω
    rw [chain] at h
    apply toNative.injective
    simpa [eSpatialDerivative, Navier.Construction.ProblemStatement.spatialDerivative] using h
  unfold unitCellVortexStretching
  simp [z, cubeIntegral]

theorem axialWave_stretching {u : VelocityEvolution} {t k a b : ℝ}
    (hu : u t = axialWave k a b) : unitCellVortexStretching u t = 0 := by
  apply axial_stretching_zero
  · rw [hu]
    exact axialWave_smooth _ _ _
  · intro x v h
    rw [hu,axialWave_deriv,h]
    ext i
    fin_cases i <;> simp

/-- Every positive kinetic energy and nonnegative enstrophy pair
occurs on a smooth, solenoidal, unit-periodic spatial slice. -/
theorem periodic_moment_realization {E Z : ℝ} (he : 0 < E) (hz : 0 ≤ Z) :
    ∃ v : VelocityField, PeriodicInitialDatum v ∧
      unitCellKineticEnergy (fun _ => v) 0 = E ∧
      unitCellEnstrophy (fun _ => v) 0 = Z ∧
      unitCellVortexStretching (fun _ => v) 0 = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.sqrt (Z/E) / (2*Real.pi))
  let k := (n:ℝ) * (2*Real.pi)
  have hk : Real.sqrt (Z/E) < k := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp hn
  have pk := (Real.sqrt_nonneg _).trans_lt hk
  have le : Z ≤ k^2 * E := by
    apply (div_le_iff₀ he).mp
    rw [← Real.sq_sqrt (div_nonneg hz he.le)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hk.le 2
  let a := Real.sqrt (2*Z/k^2)
  let b := Real.sqrt (2*E-a^2)
  have ha : a^2 = 2*Z/k^2 := Real.sq_sqrt (by positivity)
  have hb : b^2 = 2*E-a^2 := by
    apply Real.sq_sqrt
    rw [sub_nonneg,ha,div_le_iff₀ (by positivity : 0 < k^2)]
    linarith only [le]
  refine ⟨axialWave k a b,axialWave_datum n a b,?_,?_,axialWave_stretching rfl⟩
  · rw [axialWave_energy,hb]
    ring
  · rw [axialWave_enstrophy,ha]
    field_simp

/-- A stack of such slices cannot track increasing enstrophy under
the unforced local balance, even with arbitrary changes of frequency. -/
theorem axial_no_concentration {u : VelocityEvolution} {s T ν : ℝ}
    (hn : 0 ≤ ν) (hz : ContinuousOn (unitCellEnstrophy u) (Ico s T))
    (hu : ∀ t ∈ Ioo s T, ContDiff ℝ ∞ (u t))
    (ha : ∀ t ∈ Ioo s T, ∀ x v : Space, v 2 = 0 → fderiv ℝ (u t) x v = 0)
    (hl : ∀ t ∈ Ioo s T, HasDerivAt (unitCellEnstrophy u)
      (unitCellVortexStretching u t - ν * unitCellVorticityDissipation u t) t) :
    AntitoneOn (unitCellEnstrophy u) (Ico s T) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ico s T) hz
  · rw [interior_Ico]
    exact fun t h => (hl t h).differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro t h
    rw [(hl t h).deriv,axial_stretching_zero (hu t h) (ha t h)]
    exact sub_nonpos.mpr (mul_nonneg hn (unitCellVorticityDissipation_nonneg u t))

/-- The supercritical scalar family admits periodic spatial slices with
exact energy loss. In this construction the missing stretching required
by the unforced enstrophy balance is unbounded on every final interval.
No time regularity of the chosen velocity is asserted. -/
theorem supercritical_spatial_slices {p ν : ℝ} (hp : 0 < p) (hn : 0 < ν) :
    let w := fun x : ℝ => 1 - Real.log (1-x)
    let Z := fun x : ℝ => ((1-x) * w x ^ (1+p))⁻¹
    let E := fun x => 2*ν * (1/p - ∫ r in (0:ℝ)..x, Z r)
    ∃ u : VelocityEvolution,
      (∀ t ∈ Ico (0:ℝ) 1, PeriodicInitialDatum (u t) ∧
        unitCellKineticEnergy u t = E t ∧ unitCellEnstrophy u t = Z t ∧
        unitCellVortexStretching u t = 0) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (unitCellKineticEnergy u)
        (-(2*ν) * unitCellEnstrophy u t) t) ∧
      ∀ s ∈ Ico (0:ℝ) 1, ∀ R : ℝ, ∃ t ∈ Ioo s 1,
        R < deriv (unitCellEnstrophy u) t + ν * unitCellVorticityDissipation u t -
          unitCellVortexStretching u t := by
  intro w Z E
  obtain ⟨c,hz,_,_,top,he,d,_⟩ := supercritical_log_dynamics hp hn
  have slice (t : ℝ) (h : t ∈ Ico (0:ℝ) 1) :
      ∃ v : VelocityField, PeriodicInitialDatum v ∧
        unitCellKineticEnergy (fun _ => v) 0 = E t ∧
        unitCellEnstrophy (fun _ => v) 0 = Z t ∧
        unitCellVortexStretching (fun _ => v) 0 = 0 := by
    have a := sub_pos.mpr h.2
    have b : 0 < w t :=
      sub_pos.mpr ((Real.log_nonpos a.le (sub_le_self _ h.1)).trans_lt zero_lt_one)
    exact periodic_moment_realization (he t h).1
      (inv_nonneg.mpr (mul_nonneg a.le (Real.rpow_pos_of_pos b (1+p)).le))
  choose! u hu using slice
  have props (t) (h : t ∈ Ico (0:ℝ) 1) : PeriodicInitialDatum (u t) ∧
      unitCellKineticEnergy u t = E t ∧ unitCellEnstrophy u t = Z t ∧
      unitCellVortexStretching u t = 0 := hu t h
  refine ⟨u,props,?_,?_⟩
  · intro t h
    rw [(props t ⟨h.1.le,h.2⟩).2.2.1]
    apply (d t h).2.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h.1 h.2] with r hr
    exact (props r ⟨hr.1.le,hr.2⟩).2.1
  · intro s hs R
    let B := max R 0
    obtain ⟨b,hb,big⟩ := (Filter.Eventually.and (p := fun b => b ∈ Ioo s 1) (Ioo_mem_nhdsLT hs.2)
      (top.eventually (eventually_gt_atTop (Z s + B * (1-s))))).exists
    have inside : Icc s b ⊆ Ico (0:ℝ) 1 := fun _ h => ⟨hs.1.trans h.1,h.2.trans_lt hb.2⟩
    obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope Z (fun r => c r * Z r ^ 3)
      hb.1 (hz.mono inside) (fun r h => (d r ⟨hs.1.trans_lt h.1,h.2.trans hb.2⟩).1)
    have h : t ∈ Ioo (0:ℝ) 1 := ⟨hs.1.trans_lt ht.1,ht.2.trans hb.2⟩
    have high : B < c t * Z t ^ 3 := by
      rw [eq,lt_div_iff₀ (sub_pos.mpr hb.1)]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hb.2.le s) (le_max_right R 0)).trans_lt
        (by change Z s + B * (1-s) < Z b at big; linarith only [big])
    have dz : HasDerivAt (unitCellEnstrophy u) (c t * Z t ^ 3) t := by
      apply (d t h).1.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds h.1 h.2] with r hr
      exact (props r ⟨hr.1.le,hr.2⟩).2.2.1
    refine ⟨t,⟨ht.1,h.2⟩,?_⟩
    rw [dz.deriv,(props t ⟨h.1.le,h.2⟩).2.2.2,sub_zero]
    exact ((le_max_left R 0).trans_lt high).trans_le
      (le_add_of_nonneg_right (mul_nonneg hn.le (unitCellVorticityDissipation_nonneg u t)))

/-- Exact production required at each interior time by any flow with
the logarithmic moments and the unforced enstrophy balance. The last
term isolates the excess over the Cauchy-Schwarz dissipation floor. -/
theorem log_required_stretching {u : VelocityEvolution} {ν p t : ℝ}
    (hn : 0 < ν) (ht : t ∈ Ioo (0:ℝ) 1)
    (he : unitCellKineticEnergy u t = 2*ν * ((1 - Real.log (1-t)) ^ (-p) / p))
    (hz : ∀ᶠ r in 𝓝 t, unitCellEnstrophy u r =
      ((1-r) * (1 - Real.log (1-r)) ^ (1+p))⁻¹)
    (hl : HasDerivAt (unitCellEnstrophy u)
      (unitCellVortexStretching u t - ν * unitCellVorticityDissipation u t) t) :
    unitCellVortexStretching u t =
      unitCellEnstrophy u t * (-Real.log (1-t)) / ((1-t) * (1 - Real.log (1-t))) +
      ν * (unitCellVorticityDissipation u t -
        2 * unitCellEnstrophy u t ^ 2 / unitCellKineticEnergy u t) := by
  let w := fun r : ℝ => 1 - Real.log (1-r)
  have a := sub_pos.mpr ht.2
  have b : 0 < w t := sub_pos.mpr
    ((Real.log_nonpos a.le (sub_le_self _ ht.1.le)).trans_lt zero_lt_one)
  have dw : HasDerivAt w (-(-1/(1-t))) t :=
    (((hasDerivAt_id' t).const_sub 1).log a.ne').const_sub 1
  have dg := ((hasDerivAt_id' t).const_sub 1).mul
    (dw.rpow_const (p := 1+p) (Or.inl b.ne'))
  have d := (dg.inv (mul_pos a (Real.rpow_pos_of_pos b (1+p))).ne').congr_of_eventuallyEq
    (f₁ := unitCellEnstrophy u) hz
  have eq := hl.unique d
  rw [sub_eq_iff_eq_add.mp eq,hz.self_of_nhds,he]
  change _ = ((1-t) * w t ^ (1+p))⁻¹ * (-Real.log (1-t)) / ((1-t) * w t) +
    ν * (unitCellVorticityDissipation u t -
      2 * (((1-t) * w t ^ (1+p))⁻¹)^2 / (2*ν * (w t ^ (-p) / p)))
  simp only [Pi.mul_apply,show 1+p-1 = p by ring, Real.rpow_add b,Real.rpow_one,
    Real.rpow_neg b.le,show -Real.log (1-t) = w t - 1 by unfold w; ring]
  have pos := Real.rpow_pos_of_pos b p
  field_simp
  ring

/-- Periodic curl is symmetric in the physical cell pairing. -/
theorem periodic_curl_pairing (u v : VelocityEvolution) (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hv : ContDiff ℝ ∞ (fun x => euclideanVelocity v (t,x)))
    (cu : Continuous (fun x => euclideanVorticity u (t,x)))
    (cv : Continuous (fun x => euclideanVorticity v (t,x)))
    (pu : UnitPeriods (fun x => euclideanVelocity u (t,x)))
    (pv : UnitPeriods (fun x => euclideanVelocity v (t,x))) :
    cubeIntegral (fun x => ⟪euclideanVorticity u (t,x),euclideanVelocity v (t,x)⟫_ℝ) =
    cubeIntegral (fun x => ⟪euclideanVelocity u (t,x),euclideanVorticity v (t,x)⟫_ℝ) := by
  let a := fun i : Fin 3 => fun x => euclideanVelocity u (t,x) i
  let b := fun i : Fin 3 => fun x => euclideanVelocity v (t,x) i
  have ha (i) : ContDiff ℝ 1 (a i) := (component_contDiff hu i).of_le (by simp)
  have hb (i) : ContDiff ℝ 1 (b i) := (component_contDiff hv i).of_le (by simp)
  let F := fun j k => fun x => a j x * b k x
  have pf (j k) : UnitPeriods (F j k) := by
    intro x i
    unfold F a b
    exact congrArg₂ (fun y z : ESpace => y j * z k) (pu x i) (pv x i)
  let G := fun i j k => spatialPartial i (F j k)
  have cg (i j k) : Continuous (G i j k) := continuous_partial ((ha j).mul (hb k)) i
  have ig (i j k) : cubeIntegral (G i j k) = 0 :=
    cubeIntegral_partial_eq_zero ((ha j).mul (hb k)) (pf j k) i
  have spin (U : VelocityEvolution) (h : ContDiff ℝ ∞ (fun x => euclideanVelocity U (t,x))) :
      (fun x => euclideanVorticity U (t,x)) = fun x =>
        EuclideanPDETransport.toEuclidean (vorticityVec (Matrix.of
          (fun i j => spatialPartial j (fun y => euclideanVelocity U (t,y) i) x))) := by
    funext x
    have e : velocityGrad (U t) (toNative x) = Matrix.of
        (fun i j => spatialPartial j (fun y => euclideanVelocity U (t,y) i) x) := by
      ext i j
      exact (slice_gradient U t h).2 x i j
    rw [← e,vorticityVec_velocityGrad_evolution]
    rfl
  apply sub_eq_zero.mp
  rw [← cubeIntegral_sub (cu.inner hv.continuous)
    (hu.continuous.inner cv)]
  have H : (fun x => ⟪euclideanVorticity u (t,x),euclideanVelocity v (t,x)⟫_ℝ -
      ⟪euclideanVelocity u (t,x),euclideanVorticity v (t,x)⟫_ℝ) =
      (fun x => (G 0 1 2 x - G 0 2 1 x) + (G 1 2 0 x - G 1 0 2 x) +
        (G 2 0 1 x - G 2 1 0 x)) := by
    funext x
    rw [congrFun (spin u hu) x,congrFun (spin v hv) x]
    simp only [G,F,partial_mul (ha _) (hb _)]
    unfold a b
    simp [PiLp.inner_apply,Fin.sum_univ_three,vorticityVec]
    ring
  have subc (i j k) : Continuous (fun x => G i j k x - G i k j x) :=
    (cg i j k).sub (cg i k j)
  have plusc : Continuous (fun x => (G 0 1 2 x - G 0 2 1 x) + (G 1 2 0 x - G 1 0 2 x)) :=
    (subc 0 1 2).add (subc 1 2 0)
  rw [H, cubeIntegral_add plusc (subc 2 0 1), cubeIntegral_add (subc 0 1 2) (subc 1 2 0)]
  simp only [cubeIntegral_sub (cg ..) (cg ..), ig, sub_zero, add_zero]

/-- Physical dissipation floor from periodic integration by parts. -/
theorem periodic_enstrophy_floor (u : VelocityEvolution) (t : ℝ)
    (hu : ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hw : ContDiff ℝ ∞ (fun x => euclideanVorticity u (t,x)))
    (hk : Continuous (fun x => euclideanVorticity (vorticity u) (t,x)))
    (pu : UnitPeriods (fun x => euclideanVelocity u (t,x)))
    (pw : UnitPeriods (fun x => euclideanVorticity u (t,x))) :
    2 * unitCellEnstrophy u t ^ 2 ≤ unitCellKineticEnergy u t * unitCellVorticityDissipation u t := by
  let V := fun x => euclideanVelocity u (t,x)
  let K := fun x => euclideanVorticity (vorticity u) (t,x)
  have cv : Continuous V := hu.continuous
  have ck : Continuous K := hk
  have pair : 2 * unitCellEnstrophy u t = cubeIntegral (fun x => ⟪V x,K x⟫_ℝ) := by
    have e := periodic_curl_pairing u (vorticity u) t hu hw hw.continuous hk pu pw
    change cubeIntegral (fun x => ⟪euclideanVorticity u (t,x),euclideanVorticity u (t,x)⟫_ℝ) =
      cubeIntegral (fun x => ⟪V x,K x⟫_ℝ) at e
    rw [← e]
    simp [unitCellEnstrophy,energy]
  have hD : cubeIntegral (fun x => ‖K x‖^2) = unitCellVorticityDissipation u t := by
    have h := unitCellDissipation_eq_twice_enstrophy (vorticity u) t hw pw
      (periodic_vorticity_div u t hu hw)
    change _ = unitCellDissipation (vorticity u) t
    rw [h]
    simp [unitCellEnstrophy,energy,K]
  have hE : cubeIntegral (fun x => ‖V x‖^2) = 2 * unitCellKineticEnergy u t := by
    simp [unitCellKineticEnergy,energy,V]
  have le : cubeIntegral (fun x => ⟪V x,K x⟫_ℝ) ≤ cubeIntegral (fun x => ‖V x‖ * ‖K x‖) :=
    cubeIntegral_mono (cv.inner ck) (cv.norm.mul ck.norm) (fun x => real_inner_le_norm _ _)
  have h := pair.trans_le (le.trans (cubeIntegral_norm_mul_le cv ck))
  rw [hE,hD] at h
  have sq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (unitCellEnstrophy_nonneg u t)) h 2
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (mul_nonneg (by norm_num) (unitCellKineticEnergy_nonneg u t)),
    Real.sq_sqrt (unitCellVorticityDissipation_nonneg u t)] at sq
  linarith only [sq]

/-- Strictly positive production is required throughout the open
interval, including the initial phase where enstrophy decreases. -/
theorem periodic_log_stretching_floor {u : VelocityEvolution} {ν p t : ℝ}
    (hn : 0 < ν) (hp : 0 < p) (ht : t ∈ Ioo (0:ℝ) 1)
    (hu : ContDiff ℝ ∞ (fun x => euclideanVelocity u (t,x)))
    (hw : ContDiff ℝ ∞ (fun x => euclideanVorticity u (t,x)))
    (hk : Continuous (fun x => euclideanVorticity (vorticity u) (t,x)))
    (pu : UnitPeriods (fun x => euclideanVelocity u (t,x)))
    (pw : UnitPeriods (fun x => euclideanVorticity u (t,x)))
    (he : unitCellKineticEnergy u t = 2*ν * ((1 - Real.log (1-t)) ^ (-p) / p))
    (hz : ∀ᶠ r in 𝓝 t, unitCellEnstrophy u r =
      ((1-r) * (1 - Real.log (1-r)) ^ (1+p))⁻¹)
    (hl : HasDerivAt (unitCellEnstrophy u)
      (unitCellVortexStretching u t - ν * unitCellVorticityDissipation u t) t) :
    0 < unitCellEnstrophy u t * (-Real.log (1-t)) / ((1-t) * (1 - Real.log (1-t))) ∧
    unitCellEnstrophy u t * (-Real.log (1-t)) / ((1-t) * (1 - Real.log (1-t))) ≤
      unitCellVortexStretching u t := by
  have a := sub_pos.mpr ht.2
  have b := Real.log_neg a (sub_lt_self 1 ht.1)
  have c : 0 < 1 - Real.log (1-t) := by linarith
  have e : 0 < unitCellKineticEnergy u t := by rw [he]; positivity
  constructor
  · rw [hz.self_of_nhds]
    exact div_pos (mul_pos (by positivity) (neg_pos.mpr b)) (mul_pos a c)
  · rw [log_required_stretching hn ht he hz hl]
    apply le_add_of_nonneg_right
    apply mul_nonneg hn.le
    rw [sub_nonneg,div_le_iff₀ e,mul_comm (unitCellVorticityDissipation u t)]
    exact periodic_enstrophy_floor u t hu hw hk pu pw


/-- Opposite signs on two disjoint equal copies preserve every quadratic
integral while tuning a cubic integral through its full signed range. -/
theorem signed_pair_weights {r : ℝ} (hr : |r| ≤ 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a^2+b^2 = 1 ∧ a^3-b^3 = r := by
  let f := fun s : ℝ => s * (3-s^2)/2
  have bounds : r ∈ Icc (f (-1)) (f 1) := by
    norm_num [f]
    exact abs_le.mp hr
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1)
    (show ContinuousOn f (Icc (-1) 1) by unfold f; fun_prop) bounds
  let d := Real.sqrt (2-s^2)
  have h : s^2 ≤ 1 := by nlinarith only [hs.1,hs.2]
  have d2 : d^2 = 2-s^2 := Real.sq_sqrt (by linarith)
  have hd : 1 ≤ d := by nlinarith only [d2,h,show 0 ≤ d from Real.sqrt_nonneg _]
  refine ⟨(d+s)/2,(d-s)/2,by linarith only [hs.1,hd],by linarith only [hs.2,hd],?_,?_⟩
  · nlinarith only [d2]
  · change s * (3-s^2)/2 = r at e
    linarith only [e,congrArg (fun z : ℝ => s*z) d2]

/-- The interval is sharp. This bounds the cubic response by the
quadratic normalization even for arbitrary signed amplitudes. -/
theorem signed_pair_capacity {a b : ℝ} (h : a^2+b^2 = 1) : |a^3-b^3| ≤ 1 := by
  have ha : |a| ≤ 1 := by nlinarith only [h,sq_nonneg b,sq_abs a]
  have hb : |b| ≤ 1 := by nlinarith only [h,sq_nonneg a,sq_abs b]
  refine (abs_sub _ _).trans ?_
  rw [abs_pow,abs_pow,pow_succ,pow_succ (|b|),sq_abs,sq_abs]
  nlinarith only [h,mul_le_mul_of_nonneg_left ha (sq_nonneg a),
    mul_le_mul_of_nonneg_left hb (sq_nonneg b)]

/-- Exact compatibility test for prescribed enstrophy rate G, viscous
loss νD and unsigned production capacity P of a single copy. -/
theorem signed_pair_balance {G ν D P : ℝ} (hp : 0 < P) :
    (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a^2+b^2 = 1 ∧
      G = (a^3-b^3)*P - ν*((a^2+b^2)*D)) ↔ |G+ν*D| ≤ P := by
  constructor
  · rintro ⟨a,b,_,_,h,e⟩
    rw [e,h,one_mul,sub_add_cancel,abs_mul,abs_of_pos hp]
    exact mul_le_of_le_one_left hp.le (signed_pair_capacity h)
  · intro h
    have r : |(G+ν*D)/P| ≤ 1 := by
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
      exact h
    obtain ⟨a,b,ha,hb,n,e⟩ := signed_pair_weights r
    exact ⟨a,b,ha,hb,n,by rw [e,n,one_mul,div_mul_cancel₀ _ hp.ne',add_sub_cancel_right]⟩

/-- With y = w/4 the required fraction of the production capacity
has this form. Both the constant and linear contributions decay. -/
theorem pair_fraction_vanish (a b q : ℝ) :
    Tendsto (fun y => (a + b*y) * y ^ q / Real.exp y) atTop (𝓝 0) := by
  have term (r c : ℝ) : Tendsto (fun y => c * (Real.exp y / y ^ r)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_exp_div_rpow_atTop r)).const_mul c
  have h := (term q a).add (term (q+1) b)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  simp only [Real.rpow_add hy,Real.rpow_one,inv_div]
  ring

/-- On a final interval the two weights realize the requested rate
exactly. The comparison allows a time-varying loss and drift. -/
theorem eventual_pair_balance {G V P : ℝ → ℝ} {a b q : ℝ}
    (pos : ∀ᶠ y in atTop, 0 < P y)
    (ratio : ∀ᶠ y in atTop, (G y + V y) / P y = (a+b*y) * y ^ q / Real.exp y) :
    ∀ᶠ y in atTop, ∃ x z : ℝ, 0 ≤ x ∧ 0 ≤ z ∧ x^2+z^2 = 1 ∧
      G y = (x^3-z^3)*P y - V y := by
  have small := (pair_fraction_vanish a b q).abs.eventually
    (Iio_mem_nhds (show |(0:ℝ)| < 1 by norm_num))
  filter_upwards [pos,ratio,small] with y hy hr hs
  have e : |(G y + V y) / P y| ≤ 1 := by rw [hr]; exact le_of_lt hs
  obtain ⟨x,z,hx,hz,n,r⟩ := signed_pair_weights e
  exact ⟨x,z,hx,hz,n,by rw [r,div_mul_cancel₀ _ hy.ne',add_sub_cancel_right]⟩

/-- A divergence-free test field detects the momentum defect even after
arbitrary periodic pressure correction. The test can be cut off outside
the velocity support. Only its action along v and its Laplacian there
are constrained. -/
theorem momentum_separator {v w : EVelocityField} {q : EPressureField} {t ν : ℝ}
    (hv : ContDiff ℝ ∞ (fun x => v (t,x))) (hw : ContDiff ℝ ∞ (fun x => w (t,x)))
    (hq : ContDiff ℝ ∞ (fun x => q (t,x)))
    (pv : UnitPeriods (fun x => v (t,x))) (pw : UnitPeriods (fun x => w (t,x)))
    (pq : UnitPeriods (fun x => q (t,x)))
    (dv : ∀ x, Navier.Construction.ProblemStatement.spatialDivergence v t x = 0)
    (dw : ∀ x, Navier.Construction.ProblemStatement.spatialDivergence w t x = 0)
    (ct : Continuous (PTD v t))
    (ht : cubeIntegral (fun x => ⟪w (t,x), PTD v t x⟫_ℝ) = 0)
    (flat : ∀ x, ⟪v (t,x), PSL w t x⟫_ℝ = 0)
    (detect : ∀ x, ⟪PSD w t x (v (t,x)), v (t,x)⟫_ℝ = ‖v (t,x)‖^2) :
    cubeIntegral (fun x => ⟪w (t,x), PTD v t x + PSD v t x (v (t,x)) -
      ν • PSL v t x + PPG q t x⟫_ℝ) = -energy v 0 t := by
  let V := fun x => v (t,x)
  let W := fun x => w (t,x)
  let f := fun x => ⟪W x,V x⟫_ℝ
  let A := fun x => ⟪W x,PTD v t x⟫_ℝ
  let B := fun x => fderiv ℝ f x (V x)
  let C := fun x => ‖V x‖^2
  let D := fun x => ⟪W x,PSL v t x⟫_ℝ
  let P := fun x => ⟪W x,PPG q t x⟫_ℝ
  have hf : ContDiff ℝ ∞ f := hw.inner ℝ hv
  have pf : UnitPeriods f := by
    intro x i
    exact congrArg₂ (fun a b : ESpace => ⟪a,b⟫_ℝ) (pw x i) (pv x i)
  have zB : cubeIntegral B = 0 := cubeIntegral_fderiv_apply_zero hf hv pf pv dv
  have zD : cubeIntegral D = 0 := by
    unfold D W
    rw [cubeIntegral_laplacian_pair (v := w) (w := v) (t := t) hw hv pw pv,
      cellDirichlet_symm,← cubeIntegral_laplacian_pair (v := v) (w := w) (t := t) hv hw pv pw]
    simp only [flat,cubeIntegral_zero]
  have zP : cubeIntegral P = 0 :=
    cubeIntegral_pressure_energy_zero (w := w) (p := q) (t := t) hw hq pw pq dw
  have ca : Continuous A := hw.continuous.inner ct
  have cb : Continuous B := (hf.continuous_fderiv (by simp)).clm_apply hv.continuous
  have cc : Continuous C := hv.continuous.norm.pow 2
  have cd : Continuous D := (hw.inner ℝ (spatialLaplacian_contDiff hv)).continuous
  have cp : Continuous P := (hw.inner ℝ (pressureGradient_contDiff hq)).continuous
  have e : (fun x => ⟪w (t,x), PTD v t x + PSD v t x (v (t,x)) -
      ν • PSL v t x + PPG q t x⟫_ℝ) =
      (fun x => A x + B x - C x - ν * D x + P x) := by
    funext x
    unfold A B C D P f W V
    rw [Navier.Construction.PeriodicUniqueness.fderiv_inner hw hv]
    simp only [inner_add_right,inner_sub_right,real_inner_smul_right]
    have h := detect x
    unfold Navier.Construction.ProblemStatement.spatialDerivative at h ⊢
    linarith only [h]
  have zA : cubeIntegral A = 0 := ht
  have zC : energy v 0 t = cubeIntegral C := by simp [energy,C,V]
  have cab : Continuous (fun x => A x + B x) := ca.add cb
  have cabc : Continuous (fun x => A x + B x - C x) := cab.sub cc
  have cn : Continuous (fun x => ν * D x) := continuous_const.mul cd
  have cabcd : Continuous (fun x => A x + B x - C x - ν * D x) := cabc.sub cn
  rw [e,cubeIntegral_add cabcd cp,cubeIntegral_sub cabc cn,
    cubeIntegral_sub cab cc,cubeIntegral_add ca cb,cubeIntegral_const_mul,
    zA,zB,zD,zP,zC]
  ring

/-- Quantitative separator for any residual with the pairing computed
above. A shrinking test support amplifies the required residual. -/
theorem separator_residual_floor {W R : ESpace → ESpace} {E : ℝ}
    (cw : Continuous W) (cr : Continuous R) (he : 0 ≤ E)
    (hit : cubeIntegral (fun x => ⟪W x,R x⟫_ℝ) = -E) :
    E^2 ≤ cubeIntegral (fun x => ‖W x‖^2) * cubeIntegral (fun x => ‖R x‖^2) := by
  have le : cubeIntegral (fun x => -⟪W x,R x⟫_ℝ) ≤
      cubeIntegral (fun x => ‖W x‖ * ‖R x‖) := by
    have c1 : Continuous (fun x => -⟪W x,R x⟫_ℝ) := (cw.inner cr).neg
    have c2 : Continuous (fun x => ‖W x‖ * ‖R x‖) := cw.norm.mul cr.norm
    apply cubeIntegral_mono c1 c2
    intro x
    exact (neg_le_abs ⟪W x,R x⟫_ℝ).trans (abs_real_inner_le_norm (W x) (R x))
  rw [cubeIntegral_neg,hit,neg_neg] at le
  have h := pow_le_pow_left₀ he (le.trans (cubeIntegral_norm_mul_le cw cr)) 2
  rw [mul_pow,Real.sq_sqrt (cubeIntegral_nonneg (fun x => sq_nonneg ‖W x‖)),
    Real.sq_sqrt (cubeIntegral_nonneg (fun x => sq_nonneg ‖R x‖))] at h
  exact h


/-- Orthogonal extraction of a measured momentum defect. The displayed
component is the least-norm correction for this one constraint. -/
theorem defect_split {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R W : H) {m : ℝ} (hw : 0 < ‖W‖^2) (hit : ⟪W,R⟫_ℝ = m) :
    let F := (m / ‖W‖^2) • W
    ⟪W,R-F⟫_ℝ = 0 ∧ ‖R‖^2 = m^2 / ‖W‖^2 + ‖R-F‖^2 := by
  intro F
  constructor
  · unfold F
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hit,div_mul_cancel₀ _ hw.ne',sub_self]
  · unfold F
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm W R,hit,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs]
    have hn : ‖W‖ ≠ 0 := fun q => hw.ne' (by rw [q]; norm_num)
    field_simp
    ring

/-- Aggregation for a finite family of disjoint tests. Local absolute
production is charged to the local residual norm and the square root
of local dissipation. The bound is independent of the number of tests. -/
theorem disjoint_defect_budget {ι : Type*} (S : Finset ι) (P R D : ι → ℝ)
    {C ν : ℝ} (hn : 0 < ν)
    (h : ∀ i ∈ S, |P i| ≤ C * (R i * D i)) :
    let prod := ∑ i ∈ S, P i
    let loss := ∑ i ∈ S, D i ^ 2
    let cost := ∑ i ∈ S, R i ^ 2
    prod^2 ≤ C^2 * cost * loss ∧
    4 * ν * (prod - ν * loss) ≤ C^2 * cost := by
  intro prod loss cost
  have hsum : |prod| ≤ C * ∑ i ∈ S, R i * D i := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S R D
  have sq := pow_le_pow_left₀ (abs_nonneg prod) hsum 2
  rw [sq_abs,mul_pow] at sq
  refine ⟨sq.trans ((mul_le_mul_of_nonneg_left cs (sq_nonneg C)).trans_eq (mul_assoc _ _ _).symm),?_⟩
  have charge (i) (hi : i ∈ S) :
      4*ν*(P i-ν*D i^2) ≤ C^2*R i^2 := by
    have e := (le_abs_self (P i)).trans (h i hi)
    linarith only [sq_nonneg (C*R i-2*ν*D i),mul_le_mul_of_nonneg_left e hn.le]
  unfold prod loss cost
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum charge

/-- Finite time-integrated squared residual excludes an unbounded
enstrophy rise for families with a uniform local production constant. -/
theorem accumulated_defect_control {Z P D R : ℝ → ℝ} {ν C s t : ℝ}
    (hn : 0 < ν) (hst : s ≤ t)
    (hz : ContinuousOn Z (Icc s t)) (hr : ContinuousOn R (Icc s t))
    (der : ∀ x ∈ Ioo s t, HasDerivAt Z (P x - ν * D x) x)
    (charge : ∀ x ∈ Ioo s t, 4*ν*(P x-ν*D x) ≤ C^2 * R x^2) :
    Z t ≤ Z s + C^2 / (4*ν) * ∫ x in s..t, R x^2 := by
  let F := fun y => ∫ x in s..y, R x^2
  have p : ContinuousOn F (Icc s t) ∧ ∀ x ∈ Ioo s t, HasDerivAt F (R x^2) x := by
    simpa only [zero_add, Pi.pow_apply,F] using slab_primitive (hr.pow 2) 0
  let K := C^2 / (4*ν)
  have d (x) (h : x ∈ Ioo s t) := (der x h).sub ((p.2 x h).const_mul K)
  have anti : AntitoneOn (fun x => Z x - K * F x) (Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s t) (hz.sub (p.1.const_mul K))
    · rw [interior_Icc]
      exact fun x h => (d x h).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x h
      change deriv (Z - fun y => K * F y) x ≤ 0
      rw [(d x h).deriv,sub_nonpos]
      unfold K
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 4*ν),mul_comm]
      exact charge x h
  have a := anti ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst
  dsimp only at a
  rw [show F s = 0 by simp [F],mul_zero,sub_zero,sub_le_iff_le_add] at a
  exact a

/-- A local test can lose a fraction δ of its signal. Here l is the
square root of the spatial length and X the absolute amplitude. -/
theorem local_packet_charge {X l R e d p b δ : ℝ} (hx : 0 ≤ X) (hl : 0 < l)
    (he : 0 < e) (hd : 0 < d) (hp : 0 ≤ p) (hs : δ < 1)
    (hit : 2*e*X^2*l^6 ≤ b*l^5*R + δ*(2*e*X^2*l^6)) :
    p*X^3 ≤ b*p/(2*e*d*(1-δ)) * (R*(d*X/l)) := by
  have h : (1-δ)*(2*e*X^2*l^6) ≤ b*l^5*R := by linarith only [hit]
  have g := sub_pos.mpr hs
  calc
    _ = (1-δ)*(2*e*X^2*l^6)*(p*X/(2*e*l^6*(1-δ))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by field_simp

/-- Exhaust spatial cutoffs at each time before integrating. The cutoff
may vary with time. Only the upper growth rate needs a uniform budget. -/
theorem exhausted_growth {Z P D g : ℝ → ℝ} {ν s t : ℝ}
    (hst : s ≤ t) (hz : ContinuousOn Z (Icc s t)) (hg : ContinuousOn g (Icc s t))
    (hd : ∀ x ∈ Ioo s t, HasDerivAt Z (P x - ν * D x) x)
    (budget : ∀ x ∈ Ioo s t, ∃ p d err : ℕ → ℝ,
      Tendsto p atTop (𝓝 (P x)) ∧ Tendsto d atTop (𝓝 (D x)) ∧
      Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, p n - ν * d n ≤ g x * Z x + err n) :
    Z t ≤ Z s * Real.exp (∫ x in s..t, g x) := by
  refine signed_linear_growth hst hz hg hd ?_
  intro x hx
  obtain ⟨p,d,err,hp,hd',he,h⟩ := budget x hx
  have a : P x - ν * D x ≤ g x * Z x + 0 :=
    le_of_tendsto_of_tendsto (hp.sub (hd'.const_mul ν)) (he.const_add (g x * Z x)) h
  rwa [add_zero] at a

/-- A low-frequency velocity bound B and a high-frequency charge H
against dissipation leave a positive viscosity margin. Optimize over
the square root y of the dissipation before integrating in time. -/
theorem split_viscosity_margin {P B H y z ν : ℝ} (h : H < ν)
    (hp : P ≤ B * z * y + H * y^2) :
    P - ν*y^2 ≤ B^2 / (2*(ν-H)) * (z^2/2) := by
  have m := sub_pos.mpr h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 2*(ν-H))]
  linarith only [sq_nonneg (2*(ν-H)*y-B*z),mul_le_mul_of_nonneg_left hp m.le]


/-- Sharp cubic Young envelope. Equality for nonnegative production
occurs at viscous cost twice the remaining charge. -/
theorem radial_young {P L C : ℝ} (hl : 0 ≤ L) (hc : 0 ≤ C)
    (hp : 4*P^3 ≤ 27*C*L^2) : P - L ≤ C := by
  by_contra! hn
  have h : L+C < P := by linarith
  have h₁ := mul_self_lt_mul_self (by positivity : 0 ≤ L+C) h
  have h₂ := mul_lt_mul_of_pos_right h₁ (by linarith : 0 < P)
  have h₃ := mul_le_mul_of_nonneg_left h.le (sq_nonneg (L+C))
  have h₄ := mul_nonneg (sq_nonneg (L-2*C)) (by positivity : 0 ≤ 4*L+C)
  linarith only [hp,h₂,h₃,h₄]

/-- Transfer the cubic interpolation bound into the radial loss in
the velocity L³ balance. S is the homogeneous Sobolev constant. -/
theorem radial_production {ν S P Z R D : ℝ} (hn : 0 < ν) (hs : 0 ≤ S)
    (hz : 0 ≤ Z) (hr : 0 ≤ R) (hd : 0 ≤ D)
    (hp : P^3 ≤ (9/2)*S^3*R*Z*D^2) :
    P - ν*D ≤ S^3/(3*ν^3) * (2*ν*R) * Z := by
  apply radial_young (by positivity) (by positivity)
  calc
    _ ≤ 4*((9/2)*S^3*R*Z*D^2) := by linarith only [hp]
    _ = _ := by field_simp; ring

/-- Absorb longitudinal pressure work using directional dissipation.
V is the speed-weighted squared error after subtracting any pressure
profile of speed. -/
theorem directional_pressure {ν Q A V : ℝ} (hn : 0 < ν)
    (ha : 0 ≤ A) (hv : 0 ≤ V) (hq : Q^2 ≤ 2*A*V) :
    Q - ν*A ≤ V/(2*ν) := by
  rw [le_div_iff₀ (by positivity : 0 < 2*ν)]
  by_cases h : A = 0
  · subst A
    have q : Q = 0 := by nlinarith
    rw [q,mul_zero,sub_zero,zero_mul]
    exact hv
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne ha (Ne.symm h))
  linarith only [hq,sq_nonneg (Q-2*ν*A)]

/-- The pressure budget may be signed. Coupling to the cubic moment
cancels the full radial cost before the time integral is taken. -/
theorem radial_pressure_growth {Z M P D R A Q G : ℝ → ℝ} {ν S s t : ℝ}
    (hn : 0 < ν) (hs : 0 ≤ S) (hst : s ≤ t)
    (hz : ContinuousOn Z (Icc s t)) (hm : ContinuousOn M (Icc s t))
    (hg : ContinuousOn G (Icc s t))
    (dz : ∀ x ∈ Ioo s t, HasDerivAt Z (P x - ν*D x) x)
    (dm : ∀ x ∈ Ioo s t, HasDerivAt M (Q x - 2*ν*R x - ν*A x) x)
    (pos : ∀ x ∈ Ioo s t, 0 ≤ Z x ∧ 0 ≤ R x ∧ 0 ≤ D x)
    (prod : ∀ x ∈ Ioo s t, P x^3 ≤ (9/2)*S^3*R x*Z x*D x^2)
    (work : ∀ x ∈ Ioo s t, Q x - ν*A x ≤ G x) :
    let k := S^3/(3*ν^3)
    Z t * Real.exp (k*M t) ≤ Z s * Real.exp (k*M s) *
      Real.exp (∫ x in s..t, k*G x) := by
  intro k
  have der (x) (h : x ∈ Ioo s t) : HasDerivAt (fun x => Z x * Real.exp (k*M x))
      ((P x - ν*D x) * Real.exp (k*M x) +
        Z x * (Real.exp (k*M x) * (k*(Q x - 2*ν*R x - ν*A x)))) x :=
    HasDerivAt.mul (c := Z) (d := fun x => Real.exp (k*M x)) (dz x h)
      (HasDerivAt.exp (f := fun x => k * M x) ((dm x h).const_mul k))
  have cE : ContinuousOn (fun x => Real.exp (k*M x)) (Icc s t) :=
    Real.continuous_exp.comp_continuousOn (ContinuousOn.mul (f := fun _ => k) (g := M)
      continuousOn_const hm)
  have cZ : ContinuousOn (fun x => Z x * Real.exp (k*M x)) (Icc s t) :=
    ContinuousOn.mul (f := Z) (g := fun x => Real.exp (k*M x)) hz cE
  have cG : ContinuousOn (fun x => k * G x) (Icc s t) :=
    ContinuousOn.mul (f := fun _ => k) (g := G) continuousOn_const hg
  refine signed_linear_growth (Z := fun x => Z x * Real.exp (k*M x)) (c := fun x => k * G x)
    (P := fun x => (P x - ν*D x) * Real.exp (k*M x) + Z x * (Real.exp (k*M x) * (k*(Q x - 2*ν*R x - ν*A x)))) hst cZ cG
    (fun x h => der x h) ?_
  intro x hx
  obtain ⟨z,r,d⟩ := pos x hx
  have a : P x - ν*D x ≤ k*(2*ν*R x)*Z x :=
    radial_production hn hs z r d (prod x hx)
  have b := mul_le_mul_of_nonneg_right (work x hx) (show 0 ≤ k * Z x by unfold k; positivity)
  have e := (Real.exp_pos (k*M x)).le
  linarith only [mul_le_mul_of_nonneg_right a e,mul_le_mul_of_nonneg_right b e]


/-- Integrate the discarded dissipation using a shifted reciprocal.
The endpoint is kept with its sign, even on rising excursions. -/
theorem reciprocal_drain {Z P J : ℝ → ℝ} {a C s t : ℝ}
    (hst : s ≤ t) (hz : ContinuousOn Z (Icc s t))
    (hj : ContinuousOn J (Icc s t)) (pos : ∀ x ∈ Icc s t, 0 < a + Z x)
    (hd : ∀ x ∈ Ioo s t, HasDerivAt Z (P x) x)
    (hp : ∀ x ∈ Ioo s t, P x + J x ≤ C * Z x * (a + Z x)^2) :
    (∫ x in s..t, J x / (a + Z x)^2) ≤
      C * (∫ x in s..t, Z x) + (a + Z t)⁻¹ - (a + Z s)⁻¹ := by
  let q := fun x => J x / (a + Z x)^2
  have den : ContinuousOn (fun x => a + Z x) (Icc s t) := continuousOn_const.add hz
  have cq : ContinuousOn q (Icc s t) :=
    hj.div (den.pow 2) (fun x hx => pow_ne_zero 2 (pos x hx).ne')
  let F := fun y => ∫ x in s..y, q x
  let B := fun y => ∫ x in s..y, Z x
  have f : ContinuousOn F (Icc s t) ∧ ∀ x ∈ Ioo s t, HasDerivAt F (q x) x := by
    simpa only [zero_add] using slab_primitive cq 0
  have b : ContinuousOn B (Icc s t) ∧ ∀ x ∈ Ioo s t, HasDerivAt B (Z x) x := by
    simpa only [zero_add] using slab_primitive hz 0
  let H := fun x => F x - C * B x - (a + Z x)⁻¹
  have d (x) (hx : x ∈ Ioo s t) : HasDerivAt H
      (q x - C*Z x - -P x / (a + Z x)^2) x :=
    ((f.2 x hx).sub ((b.2 x hx).const_mul C)).sub
      (((hd x hx).const_add a).inv (pos x (Ioo_subset_Icc_self hx)).ne')
  have anti : AntitoneOn H (Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s t)
      ((f.1.sub (b.1.const_mul C)).sub (den.inv₀ fun x hx => (pos x hx).ne'))
    · rw [interior_Icc]
      exact fun x h => (d x h).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x h
      change deriv H x ≤ 0
      rw [(d x h).deriv]
      have e := (div_le_iff₀ (pow_pos (pos x (Ioo_subset_Icc_self h)) 2)).mpr (hp x h)
      unfold q
      rw [add_div] at e
      rw [neg_div]
      linarith only [e]
  have h := anti ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst
  unfold H F B q at h
  rw [intervalIntegral.integral_same,intervalIntegral.integral_same] at h
  linarith only [h]

/-- Transfer a spatial pressure estimate to an absolute time budget.
K² ≥ Z(a+Z)² is enough. No upper bound on the peak of Z is used. -/
theorem ultraviolet_pressure_charge {Q K Z D a L : ℝ}
    (hk : 0 < K) (hd : 0 ≤ D) (hl : 0 ≤ L)
    (cut : Z*(a+Z)^2 ≤ K^2) (h : |Q| * K^2 ≤ L * D * Z) :
    |Q| * (a+Z)^2 ≤ L * D := by
  apply le_of_mul_le_mul_right _ (pow_pos hk 2)
  calc
    _ = (|Q| * K^2) * (a+Z)^2 := by ring
    _ ≤ L * D * Z * (a+Z)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = L * D * (Z * (a+Z)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cut (mul_nonneg hl hd)

/-- The high-frequency pressure work has a finite absolute budget
from the energy integral and a reciprocal endpoint. The spatial
estimate and the retained dissipation are explicit inputs. -/
theorem ultraviolet_pressure_integral {Z P Q K D : ℝ → ℝ} {a C s t : ℝ}
    (hst : s ≤ t) (hz : ContinuousOn Z (Icc s t))
    (hq : ContinuousOn Q (Icc s t)) (pos : ∀ x ∈ Icc s t, 0 < a + Z x)
    (hd : ∀ x ∈ Ioo s t, HasDerivAt Z (P x) x)
    (hp : ∀ x ∈ Ioo s t, P x + D x ≤ C * Z x * (a + Z x)^2)
    (cut : ∀ x ∈ Ioo s t, 0 < K x ∧ 0 ≤ D x ∧ Z x * (a+Z x)^2 ≤ K x^2)
    (work : ∀ x ∈ Ioo s t, |Q x| * K x^2 ≤ D x * Z x) :
    (∫ x in s..t, |Q x|) ≤
      C * (∫ x in s..t, Z x) + (a + Z t)⁻¹ - (a + Z s)⁻¹ := by
  have den : ContinuousOn (fun x => a + Z x) (Icc s t) := continuousOn_const.add hz
  have h := reciprocal_drain (C := C) hst hz (hq.abs.mul (den.pow 2)) pos hd (by
    intro x hx
    obtain ⟨k,d,c⟩ := cut x hx
    have w := ultraviolet_pressure_charge (Q := Q x) k d (show (0:ℝ) ≤ 1 by norm_num) c
      (by simpa only [one_mul] using work x hx)
    simp only [one_mul] at w
    exact (add_le_add_right w (P x)).trans (hp x hx))
  refine le_trans (le_of_eq ?_) h
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hst] at hx
  exact (mul_div_cancel_right₀ |Q x| (pow_ne_zero 2 (pos x hx).ne')).symm

/-- Apply the radial cancellation using a moving pressure band.
The low part is charged to enstrophy. The high part consumes a
fraction θ of angular dissipation. Only the middle stays signed. -/
theorem pressure_band_growth {Z M P D R A U V W : ℝ → ℝ} {ν S s t B θ : ℝ}
    (hn : 0 < ν) (hs : 0 ≤ S) (hst : s ≤ t)
    (hz : ContinuousOn Z (Icc s t)) (hm : ContinuousOn M (Icc s t))
    (hv : ContinuousOn V (Icc s t)) (ha : ContinuousOn A (Icc s t))
    (dz : ∀ x ∈ Ioo s t, HasDerivAt Z (P x - ν*D x) x)
    (dm : ∀ x ∈ Ioo s t, HasDerivAt M
      (U x + V x + W x - 2*ν*R x - ν*A x) x)
    (pos : ∀ x ∈ Ioo s t, 0 ≤ Z x ∧ 0 ≤ R x ∧ 0 ≤ D x)
    (prod : ∀ x ∈ Ioo s t, P x^3 ≤ (9/2)*S^3*R x*Z x*D x^2)
    (low : ∀ x ∈ Ioo s t, |U x| ≤ B * Z x)
    (high : ∀ x ∈ Ioo s t, |W x| ≤ θ * ν * A x) :
    let k := S^3/(3*ν^3)
    Z t * Real.exp (k*M t) ≤ Z s * Real.exp (k*M s) *
      Real.exp (∫ x in s..t, k*(B*Z x + V x - (1-θ)*ν*A x)) := by
  refine radial_pressure_growth (Q := fun x => U x + V x + W x)
    (G := fun x => B*Z x + V x - (1-θ)*ν*A x)
    hn hs hst hz hm (((hz.const_mul B).add hv).sub (ha.const_mul ((1-θ)*ν)))
    dz dm pos prod ?_
  intro x hx
  linarith only [(le_abs_self _).trans (low x hx),(le_abs_self _).trans (high x hx)]


/-- For an odd two-point pressure kernel the symmetric component is
invisible. This also permits a different subtraction on each scale. -/
theorem skew_pressure_sum {ι : Type*} (s : Finset ι) (F : ι → ι → ℝ) :
    2 * (∑ x ∈ s, ∑ y ∈ s, F x y) =
      ∑ x ∈ s, ∑ y ∈ s, (F x y + F y x) := by
  simp only [Finset.sum_add_distrib]
  rw [two_mul,Finset.sum_comm (s := s) (t := s) (f := fun x y => F y x)]

/-- The transverse pressure coupling has a sharp two-variable
envelope. The nonnegative multiplier L may be tested without roots. -/
theorem transverse_envelope {a b X Y A L : ℝ}
    (hl : 0 < L) (cost : X^2/2 + Y^2 ≤ A)
    (root : 2*a*L + b^2/2 ≤ L^2) :
    a*X^2 + b*X*Y ≤ L*A := by
  apply le_of_mul_le_mul_left _ hl
  linarith only [mul_le_mul_of_nonneg_right root (sq_nonneg X),
    mul_le_mul_of_nonneg_left cost (sq_nonneg L),sq_nonneg (2*L*Y-b*X)]

/-- A local direction change enters the Schur coefficient through a
two by two matrix. Squared Frobenius bound with an antipodal deficit. -/
theorem angular_pair_bound {x y b c d f s t : ℝ}
    (hs : 2*s^2 + d^2 = 1) (ht : 2*t^2 + f^2 = 1) :
    ((f-d)*x*y + t*x*c - s*b*y)^2 ≤
    (1 + 3/4*(f-d)^2 - 1/4*(f+d)^2) * (x^2+b^2) * (y^2+c^2) := by
  have h : 1 + 3/4*(f-d)^2 - 1/4*(f+d)^2 = (f-d)^2 + s^2 + t^2 := by
    linarith only [hs,ht]
  rw [h]
  linarith only [sq_nonneg (x*(-s*y)-b*((f-d)*y+t*c)),
    mul_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg b))
      (add_nonneg (sq_nonneg ((f-d)*c-t*y)) (sq_nonneg (s*c)))]

/-- Fuse two certified budgets per scale before adding the signed
work. The exact saving is half the summed disagreement. -/
theorem pressure_scale_fusion {ι : Type*} (s : Finset ι) (V X Y : ι → ℝ)
    (hx : ∀ i ∈ s, |V i| ≤ X i) (hy : ∀ i ∈ s, |V i| ≤ Y i) :
    |∑ i ∈ s, V i| ≤
      ((∑ i ∈ s, X i) + (∑ i ∈ s, Y i) - ∑ i ∈ s, |X i - Y i|) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs V s)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rcases le_total (Y i) (X i) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hy i hi]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hx i hi]

/-- Feed directional bounds and increment bounds into the actual
growth estimate. The signed work on each scale may have either sign. -/
theorem fused_pressure_growth {ι : Type*} (I : Finset ι)
    {Z M P D R A U W G : ℝ → ℝ} {V X Y : ℝ → ι → ℝ} {ν S s t B θ : ℝ}
    (hn : 0 < ν) (hs : 0 ≤ S) (hst : s ≤ t)
    (hz : ContinuousOn Z (Icc s t)) (hm : ContinuousOn M (Icc s t))
    (hg : ContinuousOn G (Icc s t))
    (dz : ∀ x ∈ Ioo s t, HasDerivAt Z (P x - ν*D x) x)
    (dm : ∀ x ∈ Ioo s t, HasDerivAt M
      (U x + (∑ i ∈ I, V x i) + W x - 2*ν*R x - ν*A x) x)
    (pos : ∀ x ∈ Ioo s t, 0 ≤ Z x ∧ 0 ≤ R x ∧ 0 ≤ D x)
    (prod : ∀ x ∈ Ioo s t, P x^3 ≤ (9/2)*S^3*R x*Z x*D x^2)
    (low : ∀ x ∈ Ioo s t, |U x| ≤ B * Z x)
    (high : ∀ x ∈ Ioo s t, |W x| ≤ θ * ν * A x)
    (hx : ∀ x ∈ Ioo s t, ∀ i ∈ I, |V x i| ≤ X x i)
    (hy : ∀ x ∈ Ioo s t, ∀ i ∈ I, |V x i| ≤ Y x i)
    (budget : ∀ x ∈ Ioo s t,
      ((∑ i ∈ I, X x i) + (∑ i ∈ I, Y x i) - ∑ i ∈ I, |X x i - Y x i|) / 2
        ≤ (1-θ)*ν*A x + G x) :
    let k := S^3/(3*ν^3)
    Z t * Real.exp (k*M t) ≤ Z s * Real.exp (k*M s) *
      Real.exp (∫ x in s..t, k*(B*Z x + G x)) := by
  refine radial_pressure_growth (Q := fun x => U x + (∑ i ∈ I, V x i) + W x)
    (G := fun x => B*Z x + G x) hn hs hst hz hm ((hz.const_mul B).add hg)
    dz dm pos prod ?_
  intro x h
  have f := pressure_scale_fusion I (V x) (X x) (Y x) (hx x h) (hy x h)
  linarith only [(le_abs_self _).trans (low x h),(le_abs_self _).trans (high x h),
    (le_abs_self _).trans (f.trans (budget x h))]

/-- Optimize a terminal energy gap bound over all heat cutoffs.
Here J is the time-integrated cubic flux majorant with kernel constant.
No positive lower bound on J is required. -/
theorem terminal_heat_flux {δ Z J : ℝ} (hδ : 0 < δ) (hj : 0 ≤ J)
    (cut : ∀ K : ℝ, 0 < K → δ*K^2 ≤ Z + J*K^3) :
    4*δ^3 ≤ 27*Z*J^2 := by
  rcases hj.eq_or_lt with h|h
  · subst J
    obtain ⟨n,hn⟩ := exists_nat_gt (max (Z/δ) 1)
    have a := lt_of_le_of_lt (le_max_left _ _) hn
    have b := lt_of_le_of_lt (le_max_right _ _) hn
    have c := cut n (by linarith)
    have e := (div_lt_iff₀ hδ).mp a
    nlinarith only [c,e,mul_le_mul_of_nonneg_left
      (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith only [b]) hδ.le]
  · have e := cut (2*δ/(3*J)) (by positivity)
    field_simp at e
    linarith only [e]


/-- Back-propagate the finite difference table across an interval.
j counts backward steps and k counts down from the highest derivative.
The boundary along k=0 comes from derivative control, the one along
j=0 from samples in the prospective gap. -/
theorem backward_difference_rectangle (D : ℕ → ℕ → ℝ) (n : ℕ) (B : ℝ) (b : 0 ≤ B)
    (top : ∀ j ≤ n, D j 0 ≤ B) (side : ∀ k ≤ n, D 0 k ≤ B)
    (step : ∀ j < n, ∀ k < n, D (j+1) (k+1) ≤ D j (k+1) + D (j+1) k) :
    D n n ≤ 4^n * B := by
  have go (j : ℕ) (hj : j ≤ n) (k : ℕ) (hk : k ≤ n) :
      D j k ≤ 2^j * 2^k * B := by
    induction j generalizing k with
    | zero =>
      rw [pow_zero,one_mul]
      exact (side k hk).trans (le_mul_of_one_le_left b (one_le_pow₀ (by norm_num)))
    | succ j ih =>
      induction k with
      | zero =>
        rw [pow_zero,mul_one]
        exact (top _ hj).trans (le_mul_of_one_le_left b (one_le_pow₀ (by norm_num)))
      | succ k ik =>
        refine (step j hj k hk).trans ((add_le_add
          (ih (Nat.le_of_succ_le hj) (k+1) hk) (ik (Nat.le_of_succ_le hk))).trans_eq ?_)
        ring
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
  exact go n le_rfl n le_rfl

/-- A derivative majorant and one measured peak force leakage
into a separated block of samples, even with no stress anisotropy. -/
theorem separated_sample_floor (D : ℕ → ℕ → ℝ) (n : ℕ) {m E : ℝ}
    (hm : 0 ≤ m) (he : 0 ≤ E)
    (top : ∀ j ≤ n, D j 0 ≤ E)
    (side : ∀ k ≤ n, D 0 k ≤ 2^n * m)
    (step : ∀ j < n, ∀ k < n, D (j+1) (k+1) ≤ D j (k+1) + D (j+1) k)
    (small : 2 * 4^n * E ≤ D n n) :
    D n n ≤ 2 * 8^n * m := by
  have h := backward_difference_rectangle D n (E + 2^n*m) (by positivity)
    (fun j hj => (top j hj).trans (le_add_of_nonneg_right (by positivity)))
    (fun k hk => (side k hk).trans (le_add_of_nonneg_left he)) step
  rw [show (8:ℝ) = 4*2 by norm_num,mul_pow]
  linarith only [small,h]

/-- Convert a pressure-free weak residual into a lower bound on
distance from the proposed core. Both linear and quadratic errors
are allowed. The discriminant is retained exactly. -/
theorem weak_core_separation {R L B d : ℝ}
    (hl : 0 ≤ L) (hb : 0 ≤ B) (hd : 0 ≤ d)
    (h : |R| ≤ L*d + B*d^2) :
    Real.sqrt (L^2 + 4*B*|R|) ≤ L + 2*B*d := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left h hb]⟩

/-- Apply the rectangle estimate directly to the forward differences
F i j of the samples. Only the zeroth row on [n,2n] and the nth row
on [0,n] are tested. -/
theorem forward_sample_leakage (F : ℕ → ℕ → ℝ) (n : ℕ) {m E : ℝ}
    (hm : 0 ≤ m) (he : 0 ≤ E)
    (diff : ∀ i j, F (i+1) j = F i (j+1) - F i j)
    (tail : ∀ j ≤ n, |F n j| ≤ E)
    (gap : ∀ j, n ≤ j → j ≤ 2*n → |F 0 j| ≤ m)
    (small : 2 * 4^n * E ≤ |F 0 0|) :
    |F 0 0| ≤ 2 * 8^n * m := by
  have row (i j : ℕ) (lo : n ≤ j) (hi : j+i ≤ 2*n) : |F i j| ≤ 2^i*m := by
    induction i generalizing j with
    | zero => simpa only [pow_zero,one_mul] using gap j lo hi
    | succ i ih =>
      rw [diff]
      refine (abs_sub _ _).trans ((add_le_add (ih (j+1) (by omega) (by omega))
        (ih j lo (by omega))).trans_eq ?_)
      ring
  let D := fun j k => |F (n-k) (n-j)|
  have top (j) (_hj : j ≤ n) : D j 0 ≤ E := tail _ (Nat.sub_le _ _)
  have side (k) (_hk : k ≤ n) : D 0 k ≤ 2^n*m :=
    (row (n-k) n le_rfl (by omega)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (Nat.sub_le _ _)) hm)
  have step (j) (hj : j < n) (k) (hk : k < n) :
      D (j+1) (k+1) ≤ D j (k+1) + D (j+1) k := by
    let i := n-(k+1)
    let l := n-(j+1)
    have h : F i l = F i (l+1) - F (i+1) l := by rw [diff]; ring
    have r := abs_sub (F i (l+1)) (F (i+1) l)
    rw [← h,show l+1 = n-j by unfold l; omega,show i+1 = n-k by unfold i; omega] at r
    exact r
  have r := separated_sample_floor D n hm he top side step (by simpa only [D,Nat.sub_self] using small)
  simpa only [D,Nat.sub_self] using r

/-- Sharp directional production envelope. Equality is possible in
the scalar estimate at viscous loss L = 5 C / 3 and P = L + C. -/
theorem angular_production_envelope {P L C : ℝ} (hl : 0 ≤ L) (hc : 0 ≤ C)
    (hp : 5^5 * 3^3 * P^8 ≤ 8^8 * C^3 * L^5) :
    P - L ≤ C := by
  by_contra! h
  have e : L+C < P := by linarith only [h]
  have a := pow_lt_pow_left₀ e (add_nonneg hl hc) (by norm_num : (8:ℕ) ≠ 0)
  have b : 0 ≤ (3*L-5*C)^2 * (3375*C^6 + 31050*C^5*L + 130545*C^4*L^2 +
      334476*C^3*L^3 + 590625*C^2*L^4 + 106250*C*L^5 + 9375*L^6) := by positivity
  linarith only [a,b,hp]


/-- Four phase gradients at the vertices of a tetrahedron. Inside
the indicated chart the probabilities are positive, sum to one,
and the Madelung current is the given three-vector. -/
theorem tetrahedral_current {x y z L : ℝ} (h : |x| + |y| + |z| < L) :
    let a := (L+x+y+z)/(4*L)
    let b := (L+x-y-z)/(4*L)
    let c := (L-x+y-z)/(4*L)
    let d := (L-x-y+z)/(4*L)
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a+b+c+d = 1 ∧
      L*(a+b-c-d) = x ∧ L*(a-b+c-d) = y ∧ L*(a-b-c+d) = z := by
  have l : 0 < L := lt_of_le_of_lt (by positivity) h
  have hx := abs_le.mp (le_refl |x|)
  have hy := abs_le.mp (le_refl |y|)
  have hz := abs_le.mp (le_refl |z|)
  dsimp only
  refine ⟨div_pos (by linarith) (by positivity),div_pos (by linarith) (by positivity),
    div_pos (by linarith) (by positivity),div_pos (by linarith) (by positivity),?_,?_,?_,?_⟩
  all_goals field_simp; ring

/-- After removing the velocity-parallel curvature, no choice of
parallel coefficient can reduce the squared vorticity error any further. -/
theorem curvature_parallel_split {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (w e : H) (he : ‖e‖ = 1) (a : ℝ) :
    ‖w - a • e‖^2 = ‖w‖^2 - ⟪w,e⟫_ℝ^2 + (a - ⟪w,e⟫_ℝ)^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,he,Real.norm_eq_abs,
    mul_one,sq_abs]
  ring

/-- Spectral projection and the solenoidal Fourier speed estimate
leave a fourth-power bound with transverse curvature only. Here W
may include the additional orthogonal projection gains. -/
theorem transverse_fourth {P D U W Z : ℝ}
    (prod : P^2 ≤ D * U^2 * W)
    (speed : (3*Real.pi)^2 * U^4 ≤ 2*Z*D) :
    (3*Real.pi)^2 * P^4 ≤ 2*Z*D^3*W^2 := by
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg P) prod 2)
    (sq_nonneg (3*Real.pi))
  have b := mul_le_mul_of_nonneg_right speed (show 0 ≤ D^2*W^2 by positivity)
  linarith only [a,b]

/-- The scalar maximization is sharp at viscous loss three times
the net growth. -/
theorem transverse_rate {P D W Z ν : ℝ} (hn : 0 < ν) (hd : 0 ≤ D) (hz : 0 ≤ Z)
    (prod : (3*Real.pi)^2 * P^4 ≤ 2*Z*D^3*W^2) :
    P - ν*D ≤ (3/(128*Real.pi^2*ν^3) * W^2) * Z := by
  let C := (3/(128*Real.pi^2*ν^3) * W^2) * Z
  have hc : 0 ≤ C := by unfold C; positivity
  have h : 27*P^4 ≤ 256*C*(ν*D)^3 := by
    unfold C
    field_simp
    linarith only [prod]
  by_contra! q
  have e : ν*D+C < P := by unfold C; linarith only [q]
  have a := pow_lt_pow_left₀ e (by positivity) (by norm_num : (4:ℕ) ≠ 0)
  have b : 0 ≤ (ν*D-3*C)^2 * (27*(ν*D)^2+14*(ν*D)*C+3*C^2) := by positivity
  linarith only [h,a,b]

/-- Time transfer for the transverse curvature obstruction. -/
theorem transverse_growth {Z P D W : ℝ → ℝ} {ν s t : ℝ}
    (hn : 0 < ν) (hst : s ≤ t) (hz : ContinuousOn Z (Icc s t))
    (hw : ContinuousOn W (Icc s t))
    (der : ∀ x ∈ Ioo s t, HasDerivAt Z (P x - ν*D x) x)
    (pos : ∀ x ∈ Ioo s t, 0 ≤ D x ∧ 0 ≤ Z x)
    (prod : ∀ x ∈ Ioo s t, (3*Real.pi)^2 * P x^4 ≤ 2*Z x*D x^3*W x^2) :
    Z t ≤ Z s * Real.exp (∫ x in s..t, 3/(128*Real.pi^2*ν^3) * W x^2) := by
  refine signed_linear_growth (c := fun x => 3/(128*Real.pi^2*ν^3) * W x^2)
    hst hz ((hw.pow 2).const_mul _) der ?_
  exact fun x h => transverse_rate hn (pos x h).1 (pos x h).2 (prod x h)

/-- One channel of the lift, in real coordinates. The derivative
of the amplitude drops out of the current identically. -/
theorem phase_current_derivative {r φ : ℝ → ℝ} {t v k : ℝ}
    (hr : HasDerivAt r v t) (hφ : HasDerivAt φ k t) :
    (r t * Real.cos (φ t)) * deriv (r * fun y => Real.sin (φ y)) t -
    (r t * Real.sin (φ t)) * deriv (r * fun y => Real.cos (φ y)) t =
    r t ^ 2 * k := by
  rw [(hr.mul hφ.sin).deriv,(hr.mul hφ.cos).deriv]
  linear_combination r t ^ 2 * k * Real.sin_sq_add_cos_sq (φ t)

/-- Two orthogonal obstructions consume the squared Laplacian
budget before any stretching is possible. Here g is the curl
after projection away from velocity. -/
theorem curl_span_charge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (l u g f : H)
    (hu : 0 < ‖u‖^2) (hg : 0 < ‖g‖^2)
    (ug : ⟪u,g⟫_ℝ = 0) (uf : ⟪u,f⟫_ℝ = 0) (gf : ⟪g,f⟫_ℝ = 0) :
    ⟪l,f⟫_ℝ^2 ≤ (‖l‖^2 - ⟪u,l⟫_ℝ^2/‖u‖^2 - ⟪g,l⟫_ℝ^2/‖g‖^2) * ‖f‖^2 := by
  let r := l - (⟪u,l⟫_ℝ/‖u‖^2) • u
  have hr : ‖l‖^2 = ⟪u,l⟫_ℝ^2/‖u‖^2 + ‖r‖^2 := (defect_split l u hu rfl).2
  have e : ⟪g,r⟫_ℝ = ⟪g,l⟫_ℝ := by
    unfold r
    rw [inner_sub_right,real_inner_smul_right,real_inner_comm u g,ug,mul_zero,sub_zero]
  let w := r - (⟪g,l⟫_ℝ/‖g‖^2) • g
  have hw : ‖r‖^2 = ⟪g,l⟫_ℝ^2/‖g‖^2 + ‖w‖^2 := (defect_split r g hg e).2
  have a : ⟪w,f⟫_ℝ = ⟪l,f⟫_ℝ := by
    unfold w r
    simp only [inner_sub_left,real_inner_smul_left,uf,gf,mul_zero,sub_zero]
  have b := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w f) 2
  rw [sq_abs,mul_pow,a] at b
  rw [hr,hw,add_sub_cancel_left,add_sub_cancel_left]
  exact b

/-- The exterior derivative of a weighted phase current is the sum
of the density/phase minors. The mixed phase derivatives cancel.
Each channel may carry a nonzero winding. -/
theorem weighted_phase_curvature {ι : Type*} (s : Finset ι)
    (p px py vx vy h : ι → ℝ) :
    (∑ i ∈ s, (px i * vy i + p i * h i)) -
    (∑ i ∈ s, (py i * vx i + p i * h i)) =
      ∑ i ∈ s, (px i * vy i - py i * vx i) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Betchov

end Navier.Analysis.PeriodicEnstrophyControl
