import Navier.Analysis.CriticalMildSelfMap
import Navier.Analysis.CriticalMildObservationContinuity

/-!
# Positive-time continuity of the critical mild image

The linear heat path and the nonlinear Bochner Duhamel path combine to give
continuity of the assembled critical mild image on the positive-time subtype.
-/

set_option autoImplicit false

noncomputable section

namespace Navier.Analysis.CriticalMildImageObservationContinuity

open MeasureTheory Set Topology
open Navier
open Navier.Analysis.CriticalMildWeightedBanach
open Navier.Analysis.CriticalMildDuhamelBochner
open Navier.Analysis.CriticalMildHeatFlow
open Navier.Analysis.CriticalMildPathIntegrand
open Navier.Analysis.CriticalMildSelfMap
open Navier.Analysis.CriticalMildObservationContinuity

/-- A total representative of the mild image which agrees with it on positive
times.  The `max` only supplies a harmless heat-flow value away from `Ioi 0`. -/
def criticalMildImagePositiveExtension
    (ν : ℝ) (hν : 0 < ν) (u₀ : WeightedLatticeBanach)
    (u : ℝ → WeightedLatticeBanach)
    (hu : ∀ s, LatticeDivergenceFree (u s)) (t : ℝ) :
    WeightedLatticeBanach :=
  weightedHeatFlow ν (max t 0) hν.le (le_max_right _ _) u₀ +
    criticalMildDuhamel ν hν u hu t

theorem criticalMildImagePositiveExtension_eq
    (ν : ℝ) (hν : 0 < ν) (u₀ : WeightedLatticeBanach)
    (u : ℝ → WeightedLatticeBanach)
    (hu : ∀ s, LatticeDivergenceFree (u s))
    {t : ℝ} (ht : 0 < t) :
    criticalMildImagePositiveExtension ν hν u₀ u hu t =
      criticalMildImage ν hν u₀ u hu t ht.le := by
  simp [criticalMildImagePositiveExtension, criticalMildImage, max_eq_left ht.le]

/-- The full critical mild image is continuous on strictly positive times for
a continuous divergence-free path with a global radius bound. -/
theorem continuous_criticalMildImage_positive
    (ν : ℝ) (hν : 0 < ν)
    (u₀ : WeightedLatticeBanach)
    (u : ℝ → WeightedLatticeBanach) (huc : Continuous u)
    (hu : ∀ s, LatticeDivergenceFree (u s))
    {R : ℝ} (hR : 0 ≤ R) (huR : ∀ s, ‖u s‖ ≤ R) :
    Continuous fun τ : {t : ℝ // 0 < t} =>
      criticalMildImage ν hν u₀ u hu τ.1 τ.2.le := by
  rw [continuous_iff_continuousAt]
  intro τ
  unfold criticalMildImage
  apply ContinuousAt.add
  · let time (σ : {t : ℝ // 0 < t}) : NNReal := ⟨σ.1, σ.2.le⟩
    have htime : Continuous time :=
      continuous_subtype_val.subtype_mk fun σ => σ.2.le
    have hheat := (continuous_weightedHeatFlow_nnreal ν hν.le u₀).continuousAt
      (x := time τ)
    have hcomp := Filter.Tendsto.comp hheat htime.continuousAt
    change Filter.Tendsto
      (fun σ : {t : ℝ // 0 < t} => weightedHeatFlow ν σ.1 hν.le σ.2.le u₀)
      (𝓝 τ) (𝓝 (weightedHeatFlow ν τ.1 hν.le τ.2.le u₀))
    exact hcomp
  · have h := tendsto_criticalMildDuhamel_observation
      ν hν u huc hu (R := R) (t := τ.1) hR τ.2 huR
    have hval : ContinuousAt (fun σ : {t : ℝ // 0 < t} => σ.1) τ :=
      continuous_subtype_val.continuousAt
    exact h.comp hval

/-- In ordinary `ContinuousOn` form, the full mild image is continuous on
`Ioi 0`; the extension agrees with `criticalMildImage` there. -/
theorem continuousOn_criticalMildImage_positiveExtension
    (ν : ℝ) (hν : 0 < ν)
    (u₀ : WeightedLatticeBanach)
    (u : ℝ → WeightedLatticeBanach) (huc : Continuous u)
    (hu : ∀ s, LatticeDivergenceFree (u s))
    {R : ℝ} (hR : 0 ≤ R) (huR : ∀ s, ‖u s‖ ≤ R) :
    ContinuousOn (criticalMildImagePositiveExtension ν hν u₀ u hu) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun τ : {t : ℝ // 0 < t} =>
    criticalMildImagePositiveExtension ν hν u₀ u hu τ.1
  convert continuous_criticalMildImage_positive ν hν u₀ u huc hu hR huR using 1
  funext τ
  exact criticalMildImagePositiveExtension_eq ν hν u₀ u hu τ.2

end Navier.Analysis.CriticalMildImageObservationContinuity

#print axioms Navier.Analysis.CriticalMildImageObservationContinuity.continuous_criticalMildImage_positive
#print axioms Navier.Analysis.CriticalMildImageObservationContinuity.continuousOn_criticalMildImage_positiveExtension
