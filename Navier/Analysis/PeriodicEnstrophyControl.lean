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

Reference: Majda--Bertozzi, *Vorticity and Incompressible Flow*, §3.3.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff Topology InnerProductSpace Matrix

namespace Navier.Analysis.PeriodicEnstrophyControl

open Navier
open Navier.Analysis.Vorticity

private theorem euclideanVelocity_unitPeriods
    {u : VelocityEvolution} (hu : SpatiallyPeriodicVelocity u)
    {t : ℝ} (ht : 0 ≤ t) :
    Navier.Construction.PeriodicIntegration.UnitPeriods
      (fun x => EuclideanPDETransport.euclideanVelocity u (t, x)) := by
  intro x i
  apply EuclideanPDETransport.toNative.injective
  simp only [EuclideanPDETransport.euclideanVelocity,
    EuclideanPDETransport.toNative_toEuclidean]
  rw [map_add]
  have hb : EuclideanPDETransport.toNative
      (Navier.Construction.ProblemStatement.coordinateVector i) = basisVector i :=
    EuclideanPDETransport.toNative_eBasisVector i
  rw [hb]
  exact hu t ht (EuclideanPDETransport.toNative x) i

private theorem euclidean_spatialDivergence_zero
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (h : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanPDETransport.ESpace) :
    Navier.Construction.ProblemStatement.spatialDivergence
      (EuclideanPDETransport.euclideanVelocity u) t x = 0 := by
  have heu := EuclideanPDETransport.euclideanVelocity_smoothOnNonnegativeTime
    h.velocity_smooth
  have hs := EuclideanPDETransport.eFutureSpatialSlice_contDiff heu ht
  have hd := EuclideanPDETransport.divergence_nativeVelocity
    (EuclideanPDETransport.euclideanVelocity u)
    (x := x) (hs.differentiable (by simp) x)
  rw [EuclideanPDETransport.nativeVelocity_euclideanVelocity] at hd
  exact hd.symm.trans (h.incompressible t ht (EuclideanPDETransport.toNative x))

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
    exact continuousOn_const.mul (cubeIntegral_continuousOn_Icc (hws.norm.pow 2))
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
  have dw (x : ESpace) : (∑ i : Fin 3, spatialPartial i w x i) = 0 := by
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

end Betchov

end Navier.Analysis.PeriodicEnstrophyControl
