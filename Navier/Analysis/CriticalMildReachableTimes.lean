import Navier.Analysis.CriticalMildRestrictionCompatibility
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Reachable horizons for the critical mild chart

This is an exact set-valued record of horizons carrying the established local
critical-mild fixed-point equation.  It neither asserts maximality nor an
unbounded continuation theorem.
-/

noncomputable section

namespace Navier.Analysis.CriticalMildReachableTimes

open Navier
open Navier.Analysis.CriticalMildLocalSelection
open Navier.Analysis.CriticalMildDuhamelBochner
open Navier.Analysis.CriticalMildWeightedBanach
open Navier.Analysis.CriticalMildPathFixedPoint

/-- Horizons reached by an actual critical-mild path ball with its fixed-point
equation on the full closed interval. -/
def reachableHorizons (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach) : Set ℝ :=
  {T | ∃ hT : 0 ≤ T, ∃ R : ℝ, ∃ u : CriticalMildPathBall T R,
    ∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = Navier.Analysis.CriticalMildSelfMap.criticalMildImage ν hν a
        (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u)
        τ.1 τ.2.1}

/-- The order-theoretic continuation boundary of the actually reachable
horizons.  This is a real supremum only when the reachable set is bounded
above; it is deliberately not identified with a global solution time. -/
def criticalMildMaximalTime
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach) : ℝ :=
  sSup (reachableHorizons ν hν a)

/-- Local selection produces a strictly positive reachable horizon. -/
theorem exists_pos_reachableHorizon
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach) :
    ∃ T ∈ reachableHorizons ν hν a, 0 < T := by
  obtain ⟨T, R, hT, u, hu⟩ :=
    exists_criticalMild_local_trajectory ν hν a
  refine ⟨T, ?_, hT⟩
  refine ⟨hT.le, R, u, ?_⟩
  intro τ
  simpa using hu τ

open Navier.Analysis.CriticalMildSelfMap

/-- Every duration strictly inside the scalar self-map threshold is reachable.
Allow the contraction factor to approach one and use twice the terminal norm
as radius. Zero terminal data permit arbitrarily long steps. -/
theorem reachable_of_subcritical_step
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R)
    (hu : ∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1)
    {S : ℝ} (hS : 0 < S)
    (hsmall : 64 * S * ‖u.1 ⟨T, ⟨hT, le_rfl⟩⟩‖ ^ 2 < ν) :
    T + S ∈ reachableHorizons ν hν a := by
  let b := u.1 ⟨T, ⟨hT, le_rfl⟩⟩
  let Q := 2 * ‖b‖
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hlt : 8 * Real.sqrt S * ‖b‖ < Real.sqrt ν := by
    have he : (8 * Real.sqrt S * ‖b‖)^2 = 64 * S * ‖b‖^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hS.le]
      ring
    change 64 * S * ‖b‖^2 < ν at hsmall
    nlinarith [Real.sq_sqrt hν.le]
  have hc : (4 * Real.sqrt S / Real.sqrt ν) * Q < 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs]
    dsimp [Q]
    linarith
  have hb : ‖b‖ + (2 * Real.sqrt S / Real.sqrt ν) * Q^2 ≤ Q := by
    have h := mul_le_mul_of_nonneg_right hc.le (norm_nonneg b)
    dsimp [Q] at h ⊢
    rw [mul_div_assoc] at h ⊢
    linarith
  obtain ⟨v, hv⟩ := exists_criticalMild_trajectory ν hν b hS.le
    (show 0 ≤ Q by dsimp [Q]; positivity) hb hc
  have hjoin : v.1 ⟨0, ⟨le_rfl, hS.le⟩⟩ = b := by
    have hz := hv ⟨0, ⟨le_rfl, hS.le⟩⟩
    rw [criticalMildImage_zero_nonlinear] at hz
    have hd : LatticeDivergenceFree b :=
      criticalMildPathBall_divergenceFree u ⟨T, ⟨hT, le_rfl⟩⟩
    rw [Navier.Analysis.CriticalMildHeatFlowLinear.weightedHeatFlow_zero_of_divergenceFree
      ν hν.le b hd] at hz
    exact hz
  have hTS : 0 ≤ T + S := add_nonneg hT hS.le
  let hwball : CriticalMildPathBall (T + S) (max R Q) :=
    ⟨criticalMildTwoIntervalPath hT hS.le u v hjoin, by
      intro τ
      change LatticeDivergenceFree
          (criticalMildTwoIntervalExtension hT hS.le u v τ.1) ∧
        ‖criticalMildTwoIntervalExtension hT hS.le u v τ.1‖ ≤ max R Q
      exact ⟨criticalMildTwoIntervalExtension_divergenceFree hT hS.le u v τ.1,
        norm_criticalMildTwoIntervalExtension_le_max hT hS.le u v τ.1⟩⟩
  have hcanonical : ∀ x, LatticeDivergenceFree
      (criticalMildPathExtension (T + S) hTS
        (criticalMildTwoIntervalPath hT hS.le u v hjoin) x) := by
    intro x
    simpa only [hwball] using
      (criticalMildPathBallExtension_divergenceFree hTS hwball x)
  refine ⟨hTS, max R Q, hwball, ?_⟩
  · intro τ
    simpa only [hwball] using
      (criticalMildTwoIntervalPath_satisfies_original_mild ν hν a hT hS.le
        u v hjoin hu hv hcanonical τ)


/-- A reachable chart can be continued across one freshly selected adjacent
chart.  The result is an actual path on the longer combined horizon satisfying
the original-data mild equation, rather than merely a pair of local charts. -/
theorem exists_larger_reachableHorizon
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {T : ℝ} (hreachable : T ∈ reachableHorizons ν hν a) :
    ∃ T' ∈ reachableHorizons ν hν a, T < T' := by
  obtain ⟨hT, R, u, hu⟩ := hreachable
  let M := ‖u.1 ⟨T, ⟨hT, le_rfl⟩⟩‖
  let S := ν / (64 * (M^2 + 1))
  have hs : 0 < S := by dsimp [S]; positivity
  refine ⟨T + S, reachable_of_subcritical_step ν hν a hT u hu hs ?_, by linarith⟩
  change 64 * S * M^2 < ν
  have he : S * (64 * (M^2 + 1)) = ν := div_mul_cancel₀ _ (by positivity)
  linarith

/-- No reachable horizon is maximal: the one-step continuation theorem gives
a strictly larger reached horizon from any representative. -/
theorem no_reachableHorizon_isGreatest
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach) :
    ¬ ∃ T, IsGreatest (reachableHorizons ν hν a) T := by
  rintro ⟨T, hT, hgreatest⟩
  obtain ⟨T', hT', hlt⟩ := exists_larger_reachableHorizon ν hν a hT
  exact (not_le_of_gt hlt) (hgreatest hT')

/-- If the reachable set is bounded above, every reached horizon lies
strictly below its continuation boundary. -/
theorem reachableHorizon_lt_criticalMildMaximalTime
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (hbounded : BddAbove (reachableHorizons ν hν a))
    {T : ℝ} (hT : T ∈ reachableHorizons ν hν a) :
    T < criticalMildMaximalTime ν hν a := by
  obtain ⟨T', hT', hlt⟩ := exists_larger_reachableHorizon ν hν a hT
  exact lt_of_lt_of_le hlt (by
    simpa [criticalMildMaximalTime] using le_csSup hbounded hT')

/-- A finite bounded continuation boundary is not itself a reached horizon.
Thus the strict local-extension theorem yields an exact finite-boundary
alternative, but does not supply a path at that boundary. -/
theorem criticalMildMaximalTime_not_reachable
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (hbounded : BddAbove (reachableHorizons ν hν a)) :
    criticalMildMaximalTime ν hν a ∉ reachableHorizons ν hν a := by
  intro hmax
  have hlt := reachableHorizon_lt_criticalMildMaximalTime ν hν a hbounded hmax
  exact (lt_irrefl _) hlt

/-- Precise continuation alternative supplied by the local construction:
either reachable horizons are unbounded, or their bounded supremum is an
unreached boundary strictly above every reached horizon. -/
theorem criticalMild_continuation_alternative
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach) :
    (¬ BddAbove (reachableHorizons ν hν a)) ∨
      (BddAbove (reachableHorizons ν hν a) ∧
        (∀ T ∈ reachableHorizons ν hν a, T < criticalMildMaximalTime ν hν a) ∧
        criticalMildMaximalTime ν hν a ∉ reachableHorizons ν hν a) := by
  classical
  by_cases hbounded : BddAbove (reachableHorizons ν hν a)
  · right
    exact ⟨hbounded,
      fun T hT => reachableHorizon_lt_criticalMildMaximalTime ν hν a hbounded hT,
      criticalMildMaximalTime_not_reachable ν hν a hbounded⟩
  · exact Or.inl hbounded

/-- A finite boundary forces inverse-square-root growth on *every* chart.
Only strict steps were used. Equality at the limiting threshold is allowed. -/
theorem finite_boundary_forces_concentration
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R)
    (hu : ∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1)
    (hbounded : BddAbove (reachableHorizons ν hν a)) :
    ν ≤ 64 * (criticalMildMaximalTime ν hν a - T) *
      ‖u.1 ⟨T, ⟨hT, le_rfl⟩⟩‖ ^ 2 := by
  have ht := reachableHorizon_lt_criticalMildMaximalTime ν hν a hbounded
    (show T ∈ reachableHorizons ν hν a from ⟨hT, R, u, hu⟩)
  by_contra! h
  have hm := reachable_of_subcritical_step ν hν a hT u hu (sub_pos.mpr ht) h
  rw [add_sub_cancel] at hm
  exact criticalMildMaximalTime_not_reachable ν hν a hbounded hm

open Navier.Analysis.CriticalMildRestrictionCompatibility

/-- Every finite chart pays a logarithmic cost if the reachable set has a
finite boundary. The comparison uses the same path at every earlier time. -/
theorem finite_boundary_log_cost
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R)
    (hu : ∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1)
    (hb : BddAbove (reachableHorizons ν hν a)) :
    let b := criticalMildMaximalTime ν hν a
    ν / 64 * (Real.log b - Real.log (b - T)) ≤
      ∫ s in (0 : ℝ)..T, ‖criticalMildPathExtension T hT u.1 s‖ ^ 2 := by
  let b := criticalMildMaximalTime ν hν a
  have ht : T < b := reachableHorizon_lt_criticalMildMaximalTime ν hν a hb
    (show T ∈ reachableHorizons ν hν a from ⟨hT, R, u, hu⟩)
  have hp : ∀ s ∈ Set.uIcc 0 T, 0 < b - s := by
    rw [Set.uIcc_of_le hT]
    exact fun s hs => sub_pos.mpr (hs.2.trans_lt ht)
  let g := fun s : ℝ => ν / 64 / (b - s)
  have hg : IntervalIntegrable g MeasureTheory.volume 0 T :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun s hs => (hp s hs).ne')).intervalIntegrable
  have he : (∫ s in (0 : ℝ)..T, g s) =
      ν / 64 * (Real.log b - Real.log (b - T)) := by
    have hd : ∀ s ∈ Set.uIcc 0 T,
        HasDerivAt (fun x => -(ν / 64) * Real.log (b - x)) (g s) s := by
      intro s hs
      convert (((hasDerivAt_id' s).const_sub b).log (hp s hs).ne').const_mul
        (-(ν / 64)) using 1
      dsimp [g]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg, sub_zero]
    ring
  dsimp only
  rw [← he]
  apply intervalIntegral.integral_mono_on hT hg
    (((continuous_criticalMildPathExtension T hT u.1).norm.pow 2).intervalIntegrable _ _)
  intro s hs
  have hc := finite_boundary_forces_concentration ν hν a hs.1
    (criticalMildPathBallRestrict hs.2 u)
    (criticalMildPathBallRestrict_satisfies_original_mild ν hν a hs.1 hT hs.2 u hu) hb
  change g s ≤ ‖criticalMildPathExtension T hT u.1 s‖ ^ 2
  rw [criticalMildPathExtension_apply T hT u.1 hs]
  apply (div_le_iff₀ (sub_pos.mpr (hs.2.trans_lt ht))).mpr
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr
  change ‖u.1 ⟨s, hs⟩‖ ^ 2 * (b - s) * 64 ≥ ν
  refine hc.trans ?_
  change 64 * (b - s) * ‖u.1 ⟨s, hs⟩‖ ^ 2 ≤ ‖u.1 ⟨s, hs⟩‖ ^ 2 * (b - s) * 64
  exact le_of_eq (by ring)

/-- One chart per reached horizon suffices. The budget can depend on the
finite cap and may even grow logarithmically with coefficient below ν/64. -/
theorem unbounded_of_subcritical_log_budget
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (budget : ∀ b : ℝ, 0 < b → ∃ C c : ℝ, c < ν / 64 ∧
      ∀ T ∈ reachableHorizons ν hν a, T < b →
        ∃ hT : 0 ≤ T, ∃ R : ℝ, ∃ u : CriticalMildPathBall T R,
          (∀ τ : Set.Icc (0 : ℝ) T,
            u.1 τ = criticalMildImage ν hν a (criticalMildPathExtension T hT u.1)
              (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1) ∧
          (∫ s in (0 : ℝ)..T, ‖criticalMildPathExtension T hT u.1 s‖ ^ 2) ≤
            C + c * (Real.log b - Real.log (b - T))) :
    ¬ BddAbove (reachableHorizons ν hν a) := by
  intro hb
  let b := criticalMildMaximalTime ν hν a
  obtain ⟨t, hmem, ht⟩ := exists_pos_reachableHorizon ν hν a
  have hpos : 0 < b := ht.trans
    (reachableHorizon_lt_criticalMildMaximalTime ν hν a hb hmem)
  obtain ⟨C, c, hc, hcost⟩ := budget b hpos
  let δ := Real.exp (Real.log b - C / (ν / 64 - c))
  have hup : b ≤ b - δ := by
    apply csSup_le (Set.nonempty_of_mem hmem)
    intro T hT
    have hlt : T < b := reachableHorizon_lt_criticalMildMaximalTime ν hν a hb hT
    obtain ⟨ht', R, u, hu, hle⟩ := hcost T hT hlt
    have hl : ν / 64 * (Real.log b - Real.log (b - T)) ≤
        C + c * (Real.log b - Real.log (b - T)) :=
      (finite_boundary_log_cost ν hν a ht' u hu hb).trans hle
    have hs : Real.log b - Real.log (b - T) ≤ C / (ν / 64 - c) := by
      apply (le_div_iff₀ (sub_pos.mpr hc)).mpr
      linarith
    apply le_sub_comm.mpr
    apply (Real.log_le_log_iff (Real.exp_pos _) (sub_pos.mpr hlt)).mp
    rw [Real.log_exp]
    linarith
  exact (sub_lt_self b (show 0 < δ from Real.exp_pos _)).not_ge hup

end Navier.Analysis.CriticalMildReachableTimes

#print axioms Navier.Analysis.CriticalMildReachableTimes.exists_pos_reachableHorizon
#print axioms Navier.Analysis.CriticalMildReachableTimes.exists_larger_reachableHorizon
#print axioms Navier.Analysis.CriticalMildReachableTimes.no_reachableHorizon_isGreatest
#print axioms Navier.Analysis.CriticalMildReachableTimes.reachableHorizon_lt_criticalMildMaximalTime
#print axioms Navier.Analysis.CriticalMildReachableTimes.criticalMildMaximalTime_not_reachable
#print axioms Navier.Analysis.CriticalMildReachableTimes.criticalMild_continuation_alternative
#print axioms Navier.Analysis.CriticalMildReachableTimes.reachable_of_subcritical_step
#print axioms Navier.Analysis.CriticalMildReachableTimes.finite_boundary_forces_concentration
#print axioms Navier.Analysis.CriticalMildReachableTimes.finite_boundary_log_cost
#print axioms Navier.Analysis.CriticalMildReachableTimes.unbounded_of_subcritical_log_budget
