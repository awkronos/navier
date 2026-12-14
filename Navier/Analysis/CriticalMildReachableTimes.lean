import Mathlib.NumberTheory.Real.GoldenRatio
import Navier.Analysis.CriticalMildDirectLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Reachable horizons for the critical mild chart

Reachable horizons carry the established local
critical-mild fixed-point equation. Uniqueness on overlaps turns unbounded
reachability into one global trajectory. The logarithmic budget remains a hypothesis.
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

open Navier.Analysis.CriticalMildCompatibleSuccessor
open scoped goldenRatio

/-- Retain the terminal bound of the adjacent chart independently of the
radius needed for the whole glued history. -/
theorem restart_with_terminal_bound
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R)
    (hu : ∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1)
    {S : ℝ} (hS : 0 < S)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hb : ‖u.1 ⟨T, ⟨hT, le_rfl⟩⟩‖ + (2 * Real.sqrt S / Real.sqrt ν) * Q^2 ≤ Q)
    (hc : (4 * Real.sqrt S / Real.sqrt ν) * Q < 1) :
    ∃ y : CriticalMildSuccessorState ν hν a, y.horizon = T + S ∧
      ‖y.path.1 ⟨y.horizon, ⟨y.horizon_nonneg, le_rfl⟩⟩‖ ≤ Q := by
  let b := u.1 ⟨T, ⟨hT, le_rfl⟩⟩
  obtain ⟨v, hv⟩ := exists_criticalMild_trajectory ν hν b hS.le
    hQ hb hc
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
  refine ⟨⟨T + S, max R Q, hTS, hwball, ?_⟩, rfl, ?_⟩
  · intro τ
    simpa only [hwball] using
      (criticalMildTwoIntervalPath_satisfies_original_mild ν hν a hT hS.le
        u v hjoin hu hv hcanonical τ)
  · change ‖criticalMildTwoIntervalExtension hT hS.le u v (T + S)‖ ≤ Q
    rw [criticalMildTwoIntervalExtension_shift_apply hT hS.le u v hjoin hS le_rfl]
    exact criticalMildPathBall_norm_le v _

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
  obtain ⟨y, he, _⟩ := restart_with_terminal_bound ν hν a hT u hu hS
    (show 0 ≤ Q by dsimp [Q]; positivity) hb hc
  rw [← he]
  exact ⟨y.horizon_nonneg, y.radius, y.path, y.mild⟩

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

/-- The geometric restart cost q²(q+1)/(q-1) has its minimum at φ.
The exact remainder also identifies equality for q > 1. -/
theorem geometric_restart_gap (q : ℝ) :
    q^2 * (q+1) - φ^5 * (q-1) = (q-φ)^2 * (q+1+2*φ) := by
  have h5 : φ^5 = 5*φ+3 := by
    calc
      _ = (φ^2)^2 * φ := by ring
      _ = _ := by
        rw [Real.goldenRatio_sq]
        linear_combination (φ + 3) * Real.goldenRatio_sq
  rw [h5]
  linear_combination (3*q - 3 - 2 * φ) * Real.goldenRatio_sq

/-- No fixed growth factor q > 1 improves this geometric coefficient. -/
theorem geometric_restart_optimal {q : ℝ} (hq : 1 < q) :
    4 * φ^5 ≤ 4 * q^2 * (q+1) / (q-1) := by
  rw [le_div_iff₀ (sub_pos.mpr hq)]
  have hp := Real.goldenRatio_pos
  have hn : 0 ≤ (q-φ)^2 * (q+1+2*φ) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith only [geometric_restart_gap q, hn]

open Navier.Analysis.CriticalMildRestrictionCompatibility

open Set Filter MeasureTheory
open scoped Topology
open Navier.Analysis.CriticalMildRestart
open Navier.Analysis.CriticalMildPathIntegrand
open Navier.Analysis.CriticalMildDirectLimit

open Navier.Analysis.ComplexLerayProjection
open Navier.Analysis.ComplexLerayNorm
open Navier.Analysis.ComplexFrequencyHeatLeray
open Navier.Analysis.FrequencyHeatLeray
open Navier.Analysis.CriticalMildSeries
open Navier.Analysis.CriticalMildWeightedSpace
open Navier.Analysis.CriticalMildWeightedBilinear
open Navier.Analysis.CriticalMildHeatCoefficientLift
open Navier.Analysis.CriticalMildHeatSmoothing
open Navier.Analysis.CriticalMildDuhamel
open Navier.Analysis.CriticalMildGlobalWeightedOutput
open Navier.Analysis.CriticalMildGlobalReindex
open Navier.Analysis.CriticalMildHeatTimeKernel
open Navier.Analysis.CriticalMildHeatFlow

/-- The tangent to exp at zero gives the exact heat-gradient constant.
For positive r the symbol attains equality at 2ντr² = 1. -/
theorem sharp_heat_symbol (ν τ r : ℝ) (hν : 0 < ν) (hτ : 0 < τ) :
    r * Real.exp (-(ν * τ * r * r)) ≤ (Real.sqrt (2 * Real.exp 1 * ν * τ))⁻¹ := by
  have hp : 0 < Real.sqrt (2 * Real.exp 1 * ν * τ) := by positivity
  rw [← one_div, le_div_iff₀ hp]
  suffices h : (r * Real.exp (-(ν * τ * r * r)) *
      Real.sqrt (2 * Real.exp 1 * ν * τ))^2 ≤ 1 by nlinarith
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  let z := 2 * ν * τ * r * r
  calc
    _ = z * Real.exp (1-z) := by
      rw [show 1-z = 1 + (-(ν * τ * r * r) + -(ν * τ * r * r)) by unfold z; ring,
        Real.exp_add, Real.exp_add]
      unfold z
      ring
    _ ≤ Real.exp (z-1) * Real.exp (1-z) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (z-1)]) (by positivity)
    _ = 1 := by rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero]

/-- At the continuous maximizing radius the heat bound is attained.
A discrete lattice need not contain a mode with this radius. -/
theorem sharp_heat_symbol_attained (ν τ : ℝ) (hν : 0 < ν) (hτ : 0 < τ) :
    let r := (Real.sqrt (2 * ν * τ))⁻¹
    r * Real.exp (-(ν * τ * r * r)) = (Real.sqrt (2 * Real.exp 1 * ν * τ))⁻¹ := by
  let r := (Real.sqrt (2 * ν * τ))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hs : r ^ 2 = (2 * ν * τ)⁻¹ := by
    unfold r
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have he : ν * τ * r * r = 1 / 2 := by
    rw [mul_assoc (ν * τ), ← pow_two, hs]
    field_simp
  change r * Real.exp (-(ν * τ * r * r)) = _
  rw [he]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, hs, ← Real.exp_nat_mul, inv_pow, Real.sq_sqrt (by positivity),
    show (↑(2 : ℕ) : ℝ) * -(1 / 2) = -1 by norm_num, Real.exp_neg]
  field_simp

/-- Apply the sharp symbol before summing each constrained fibre. The
effective coefficient belongs only to the majorant. The equation keeps ν. -/
theorem sharp_output_bound (ν τ : ℝ) (hν : 0 < ν) (hτ : 0 < τ)
    (u v : WeightedLatticeBanach) (hu : LatticeDivergenceFree u) :
    ‖heatRegularizedSpectralOutput ν τ hν hτ u v hu‖ ≤
      (Real.sqrt (2 * Real.exp 1 * ν * τ))⁻¹ * ‖u‖ * ‖v‖ := by
  let d := 2 * Real.exp 1 * ν
  rw [norm_heatRegularizedSpectralOutput_eq_tsum,
    ← tsum_outputHeatPairMajorant_eq d τ u v, ← tsum_outputHeatFiberMajorant_eq_pair]
  refine Summable.tsum_le_tsum ?_
    (summable_norm_constrainedHeatRegularizedFiber ν τ hν hτ u v hu)
    (summable_outputHeatFiberMajorant d τ u v)
  intro k
  refine tsum_of_norm_bounded ((summable_outputHeatPairMajorant d τ u v).subtype
    (· ∈ latticeOutputMode ⁻¹' ({k} : Set LatticeMode))).hasSum ?_
  intro ij
  let i := ij.1.1
  let j := ij.1.2
  have hij : i + j = k := ij.2
  have hg : ‖complexFrequency (latticeFrequency k)‖ *
      complexHeatDecay ν τ (latticeFrequency k) ≤ (Real.sqrt (d * τ))⁻¹ := by
    unfold complexHeatDecay heatDecay
    rw [← complexFrequency_norm_eq_official (latticeFrequency k)]
    convert sharp_heat_symbol ν τ ‖complexFrequency (latticeFrequency k)‖ hν hτ using 1
    ring
  have hw : latticeModeWeight k ≤ latticeModeWeight i * latticeModeWeight j := by
    rw [← hij]
    exact latticeModeWeight_add_le_mul i j
  have hn (m) : 0 ≤ latticeModeWeight m := zero_le_one.trans (one_le_latticeModeWeight m)
  have hd := complexHeatDecay_nonneg ν τ (latticeFrequency k)
  have ha := complexEuclideanNorm_heatLeray_le_decay ν τ k
    (spectralTransport (latticeFrequency j) (weightedLatticeCoefficient u i)
      (weightedLatticeCoefficient v j))
  have hb := complexEuclideanNorm_spectralTransport_output_le u v hu i j k hij
  unfold constrainedHeatRegularizedFiberTerm
  rw [norm_smul, Real.norm_of_nonneg (hn k)]
  refine (mul_le_mul_of_nonneg_left (ha.trans
    (mul_le_mul_of_nonneg_left hb hd)) (hn k)).trans ?_
  have h := mul_le_mul hw hg (mul_nonneg (norm_nonneg _) hd) (mul_nonneg (hn i) (hn j))
  have h' := mul_le_mul_of_nonneg_right h (mul_nonneg
    (show 0 ≤ complexEuclideanNorm (weightedLatticeCoefficient u i) from norm_nonneg _)
    (show 0 ≤ complexEuclideanNorm (weightedLatticeCoefficient v j) from norm_nonneg _))
  unfold outputHeatPairMajorant latticeWeightedAmplitude
  dsimp only [i, j, Function.comp_apply] at *
  convert h' using 1 <;> ring

theorem sharp_duhamel_bound
    (ν : ℝ) (hν : 0 < ν)
    (u : ℝ → WeightedLatticeBanach) (huc : Continuous u)
    (hu : ∀ s, LatticeDivergenceFree (u s))
    {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t)
    (huR : ∀ s ∈ Ioc (0 : ℝ) t, ‖u s‖ ≤ R) :
    ‖criticalMildDuhamel ν hν u hu t‖ ≤
      (2 * Real.sqrt t / Real.sqrt (2 * Real.exp 1 * ν)) * R ^ 2 := by
  have hactual :=
    integrableOn_criticalMildPathIntegrand ν hν u huc hu hR ht huR
  have hscalar :
      IntegrableOn (criticalMildPathMajorant (2 * Real.exp 1 * ν) R t) (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      (intervalIntegrable_criticalMildPathMajorant (2 * Real.exp 1 * ν) R t)
  have hmono :
      (fun s => ‖criticalMildPathIntegrand ν hν u hu t s‖) ≤ᵐ[
        volume.restrict (Ioc 0 t)] criticalMildPathMajorant (2 * Real.exp 1 * ν) R t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (ae_restrict_of_ae (μ := volume) (show ∀ᵐ s : ℝ ∂volume, s ≠ t by simp [ae_iff]))] with s hs hne
    have hst := lt_of_le_of_ne hs.2 hne
    have hx := sub_pos.mpr hst
    unfold criticalMildPathIntegrand criticalMildPathMajorant
    rw [positiveTimeHeatRegularizedSpectralOutput_of_pos ν hν _ _ _ hx]
    refine (sharp_output_bound ν _ hν hx _ _ _).trans ?_
    rw [outputHeatGain_eq_inverseSqrtTime _ _ (by positivity) hx, mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (huR s hs) 2)
      (mul_nonneg (by positivity) (Real.rpow_nonneg hx.le _))
  unfold criticalMildDuhamel
  calc
    ‖∫ s in Ioc 0 t, criticalMildPathIntegrand ν hν u hu t s‖ ≤
        ∫ s in Ioc 0 t, ‖criticalMildPathIntegrand ν hν u hu t s‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioc 0 t, criticalMildPathMajorant (2 * Real.exp 1 * ν) R t s :=
      integral_mono_ae hactual.norm hscalar hmono
    _ = ∫ s in (0 : ℝ)..t, criticalMildPathMajorant (2 * Real.exp 1 * ν) R t s := by
      rw [← intervalIntegral.integral_of_le ht]
    _ = (2 * Real.sqrt t / Real.sqrt (2 * Real.exp 1 * ν)) * R ^ 2 := by
      unfold criticalMildPathMajorant
      rw [show (fun s : ℝ =>
          (Real.sqrt (2 * Real.exp 1 * ν))⁻¹ * inverseSqrtTime (t - s) * R ^ 2) =
        fun s => (Real.sqrt (2 * Real.exp 1 * ν))⁻¹ *
          (inverseSqrtTime (t - s) * R ^ 2) by
            funext s
            ring,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_left,
        sub_self, sub_zero,
        integral_inverseSqrtTime_zero t ht]
      field_simp

/-- Translate the actual restart tail to the elapsed-time Duhamel operator. -/
theorem restart_tail_translate (ν : ℝ) (hν : 0 < ν)
    (u : ℝ → WeightedLatticeBanach) (hu : ∀ s, LatticeDivergenceFree (u s))
    (t r : ℝ) :
    criticalMildDuhamelRestartTail ν hν u hu t r =
      criticalMildDuhamel ν hν (fun s => u (t+s)) (fun s => hu (t+s)) r := by
  unfold criticalMildDuhamelRestartTail criticalMildDuhamel
  apply integral_congr_ae
  filter_upwards with s
  unfold criticalMildPathIntegrand
  rw [add_sub_add_left_eq_sub]

/-- Uniqueness on arbitrary bounded charts. Only the elapsed interval at a
point of agreement must be short, independently of the original horizon. -/
theorem bounded_mild_unique
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (u v : ℝ → WeightedLatticeBanach) (cu : Continuous u) (cv : Continuous v)
    (du : ∀ s, LatticeDivergenceFree (u s)) (dv : ∀ s, LatticeDivergenceFree (v s))
    {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (bu : ∀ s, ‖u s‖ ≤ R) (bv : ∀ s, ‖v s‖ ≤ R)
    (mu : ∀ s ∈ Icc 0 T, ∀ hs : 0 ≤ s, u s = criticalMildImage ν hν a u du s hs)
    (mv : ∀ s ∈ Icc 0 T, ∀ hs : 0 ≤ s, v s = criticalMildImage ν hν a v dv s hs) :
    EqOn u v (Icc 0 T) := by
  change Icc 0 T ⊆ {s | u s = v s}
  apply IsClosed.Icc_subset_of_forall_exists_gt ((isClosed_eq cu cv).inter isClosed_Icc)
  · change u 0 = v 0
    rw [mu 0 ⟨le_rfl, hT⟩ le_rfl, mv 0 ⟨le_rfl, hT⟩ le_rfl,
      criticalMildImage_zero_nonlinear, criticalMildImage_zero_nonlinear]
  rintro t ⟨(he : u t = v t), ht, htT⟩ y (hy : t < y)
  have hc : Continuous (fun s : ℝ => 4 * Real.sqrt s / Real.sqrt ν * R) := by
    fun_prop
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 4 * Real.sqrt s / Real.sqrt ν * R < 1 :=
    hc.continuousAt.continuousWithinAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨d, hd, hd'⟩ := (hev.and (Ioo_mem_nhdsGT
    (lt_min (sub_pos.mpr htT) (sub_pos.mpr hy)))).exists
  obtain ⟨hd0, hdT, hdy⟩ := show 0 < d ∧ d < T-t ∧ d < y-t from
    ⟨hd'.1, lt_min_iff.mp hd'.2⟩
  let f := fun s => ‖u (t+s) - v (t+s)‖
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hd0.le)
    (show ContinuousOn f (Icc 0 d) from (show Continuous f by unfold f; fun_prop).continuousOn)
  have htr : t+r ∈ Icc 0 T := ⟨add_nonneg ht hr.1, by linarith [hr.2]⟩
  have eu := criticalMildRestartImage_eq_shifted_trajectory ν hν a u cu du hR ht hr.1
    (fun s _ => bu s) (mu t ⟨ht, htT.le⟩ ht) (mu _ htr htr.1)
  have ev := criticalMildRestartImage_eq_shifted_trajectory ν hν a v cv dv hR ht hr.1
    (fun s _ => bv s) (mv t ⟨ht, htT.le⟩ ht) (mv _ htr htr.1)
  have hm : f r ≤ (4 * Real.sqrt r / Real.sqrt ν * R) * f r := by
    change ‖u (t+r) - v (t+r)‖ ≤ _ * f r
    conv_lhs =>
      rw [← eu, ← ev]
      unfold criticalMildRestartImage criticalMildTerminalData
      rw [he, add_sub_add_left_eq_sub, restart_tail_translate, restart_tail_translate]
    exact norm_criticalMildDuhamel_sub_le ν hν (fun s => u (t+s)) (fun s => v (t+s))
      (cu.comp (continuous_const.add continuous_id)) (cv.comp (continuous_const.add continuous_id))
      (fun s => du (t+s)) (fun s => dv (t+s)) hR (norm_nonneg _) hr.1
      (fun s _ => bu _) (fun s _ => bv _) (fun s hs => hmax ⟨hs.1.le, hs.2.trans hr.2⟩)
  have hlt : 4 * Real.sqrt r / Real.sqrt ν * R < 1 := by
    refine lt_of_le_of_lt ?_ hd
    gcongr
    exact hr.2
  have hn : f r ≤ 0 := by
    by_contra! hp
    exact (mul_lt_of_lt_one_left hp hlt).not_ge hm
  refine ⟨t+d, ?_, by linarith, by linarith⟩
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hmax ⟨hd0.le, le_rfl⟩).trans hn))

/-- At a finite boundary every chart can be followed to the first time the
norm hits Q. The sharp symbol controls the elapsed time up to this hit. -/
theorem first_hit_duration
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (hb : BddAbove (reachableHorizons ν hν a))
    (x : CriticalMildSuccessorState ν hν a) {Q : ℝ}
    (hq : ‖x.path.1 ⟨x.horizon, ⟨x.horizon_nonneg, le_rfl⟩⟩‖ < Q) :
    ∃ y : CriticalMildSuccessorState ν hν a,
      ‖y.path.1 ⟨y.horizon, ⟨y.horizon_nonneg, le_rfl⟩⟩‖ = Q ∧
      x.horizon ≤ y.horizon ∧
      Q ≤ ‖x.path.1 ⟨x.horizon, ⟨x.horizon_nonneg, le_rfl⟩⟩‖ +
        (2 * Real.sqrt (y.horizon - x.horizon) / Real.sqrt (2 * Real.exp 1 * ν)) * Q^2 := by
  let b := criticalMildMaximalTime ν hν a
  have hx : x.horizon ∈ reachableHorizons ν hν a :=
    ⟨x.horizon_nonneg, x.radius, x.path, x.mild⟩
  have ht : x.horizon < b := reachableHorizon_lt_criticalMildMaximalTime ν hν a hb hx
  have hp := lt_of_le_of_lt (norm_nonneg _) hq
  obtain ⟨T, hTmem, hlate⟩ := exists_lt_of_lt_csSup (Set.nonempty_of_mem hx)
    (show max x.horizon (b - ν / (64 * Q^2)) < b from max_lt ht (sub_lt_self _ (by positivity)))
  have hTlt : T < b := reachableHorizon_lt_criticalMildMaximalTime ν hν a hb hTmem
  obtain ⟨hT, R, u, hu⟩ := hTmem
  obtain ⟨hxt, hl⟩ := max_lt_iff.mp hlate
  let U := criticalMildPathExtension T hT u.1
  have cu := continuous_criticalMildPathExtension T hT u.1
  have du := criticalMildPathBallExtension_divergenceFree hT u
  have bu := criticalMildPathBallExtension_norm_le hT u
  have mu : ∀ s ∈ Icc 0 T, ∀ hs : 0 ≤ s, U s = criticalMildImage ν hν a U du s hs :=
    fun s hs _ => (criticalMildPathExtension_apply T hT u.1 hs).trans (hu ⟨s, hs⟩)
  have hlarge : Q ≤ ‖U T‖ := by
    have hc := finite_boundary_forces_concentration ν hν a hT u hu hb
    unfold U
    rw [criticalMildPathExtension_apply T hT u.1 ⟨hT, le_rfl⟩]
    by_contra! h
    have h1 := hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.le 2)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hTlt.le)))
    have h2 := (lt_div_iff₀ (by positivity : 0 < 64 * Q^2)).mp
      (show b - T < ν / (64 * Q^2) by linarith)
    unfold b at h2
    linarith
  have he : U x.horizon = x.path.1 ⟨x.horizon, ⟨x.horizon_nonneg, le_rfl⟩⟩ := by
    have hh := bounded_mild_unique ν hν a U
      (criticalMildPathExtension x.horizon x.horizon_nonneg x.path.1) cu
      (continuous_criticalMildPathExtension _ _ _) du
      (criticalMildPathBallExtension_divergenceFree x.horizon_nonneg x.path)
      x.horizon_nonneg ((norm_nonneg _).trans ((bu 0).trans (le_max_left R x.radius)))
      (fun s => (bu s).trans (le_max_left _ _))
      (fun s => (criticalMildPathBallExtension_norm_le x.horizon_nonneg x.path s).trans
        (le_max_right _ _)) (fun s hs => mu s ⟨hs.1, hs.2.trans hxt.le⟩)
      (fun s hs _ => (criticalMildPathExtension_apply _ _ x.path.1 hs).trans (x.mild ⟨s, hs⟩))
    exact (hh (show x.horizon ∈ Icc 0 x.horizon from ⟨x.horizon_nonneg, le_rfl⟩)).trans
      (criticalMildPathExtension_apply _ _ x.path.1 _)
  have hstart : ‖U x.horizon‖ < Q := by rw [he]; exact hq
  have c : Continuous (fun t => ‖U t‖) := cu.norm
  obtain ⟨w, hw, hwq⟩ := intermediate_value_Icc hxt.le c.continuousOn
    (show Q ∈ Icc _ _ from ⟨hstart.le, hlarge⟩)
  obtain ⟨t, ⟨⟨hlo, hhi⟩, hEq⟩, hmin⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq c (continuous_const (y := Q)))).exists_isLeast
      (show (Icc x.horizon T ∩ {s | ‖U s‖ = Q}).Nonempty from ⟨w, hw, hwq⟩)
  change ‖U t‖ = Q at hEq
  have ht0 := x.horizon_nonneg.trans hlo
  let v := criticalMildPathBallRestrict hhi u
  refine ⟨⟨t, R, ht0, v, criticalMildPathBallRestrict_satisfies_original_mild
    ν hν a ht0 hT hhi u hu⟩, ?_, hlo, ?_⟩
  · unfold U at hEq
    rw [criticalMildPathExtension_apply T hT u.1 ⟨ht0, hhi⟩] at hEq
    exact hEq
  let r := t - x.horizon
  have hr : 0 ≤ r := sub_nonneg.mpr hlo
  have hj : x.horizon + r = t := add_sub_cancel _ _
  have htr : x.horizon + r ∈ Icc 0 T := hj.symm ▸ (show t ∈ Icc 0 T from ⟨ht0, hhi⟩)
  have hbound : ∀ s ∈ Ioc 0 r, ‖U (x.horizon+s)‖ ≤ Q := by
    intro s hs
    have hst : x.horizon+s ≤ t := by linarith [hs.2]
    by_contra! h
    obtain ⟨p, hpr, heq⟩ := intermediate_value_Icc
      (le_add_of_nonneg_right hs.1.le) c.continuousOn ⟨hstart.le, h.le⟩
    have htp : t ≤ p := hmin ⟨⟨hpr.1, hpr.2.trans (hst.trans hhi)⟩, heq⟩
    rw [le_antisymm hst (htp.trans hpr.2), hEq] at h
    exact lt_irrefl _ h
  have hh := criticalMildRestartImage_eq_shifted_trajectory ν hν a U cu du
    ((norm_nonneg _).trans (bu 0)) x.horizon_nonneg hr (fun s _ => bu s)
    (mu _ ⟨x.horizon_nonneg, hxt.le⟩ x.horizon_nonneg) (mu _ htr htr.1)
  unfold criticalMildRestartImage criticalMildTerminalData at hh
  rw [restart_tail_translate, hj] at hh
  have hest := (norm_add_le _ _).trans (add_le_add
    (norm_weightedHeatFlow_le ν r hν.le hr (U x.horizon))
    (sharp_duhamel_bound ν hν (fun s => U (x.horizon+s))
      (cu.comp (continuous_const.add continuous_id)) (fun s => du _) hp.le hr hbound))
  rw [hh, hEq, he] at hest
  exact hest

/-- Feed the endpoint of each restart back into the same estimate. Taking the
infimum over genuine finite paths sums the geometric gains without assuming
any uniform radius, extremizer, or global solution. -/
theorem finite_boundary_sharp
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R)
    (hu : ∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1)
    (hb : BddAbove (reachableHorizons ν hν a)) :
    2 * Real.exp 1 * ν ≤ (4 * φ ^ 5) * (criticalMildMaximalTime ν hν a - T) *
      ‖u.1 ⟨T, ⟨hT, le_rfl⟩⟩‖ ^ 2 := by
  let B := criticalMildMaximalTime ν hν a
  let m := fun x : CriticalMildSuccessorState ν hν a =>
    ‖x.path.1 ⟨x.horizon, ⟨x.horizon_nonneg, le_rfl⟩⟩‖
  let P := fun x : CriticalMildSuccessorState ν hν a =>
    (4 * φ ^ 5) * (B - x.horizon) * m x ^ 2
  let i := sInf (Set.range P)
  let z : CriticalMildSuccessorState ν hν a := ⟨T, R, hT, u, hu⟩
  have hp := Real.goldenRatio_pos
  have ht : ∀ x : CriticalMildSuccessorState ν hν a, x.horizon < B :=
    fun x => reachableHorizon_lt_criticalMildMaximalTime ν hν a hb
      (show x.horizon ∈ reachableHorizons ν hν a from
        ⟨x.horizon_nonneg, x.radius, x.path, x.mild⟩)
  have hbelow : BddBelow (Set.range P) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    have := sub_pos.mpr (ht x)
    unfold P
    positivity
  have hi (x) : i ≤ P x := csInf_le hbelow (Set.mem_range_self x)
  have step : (i + φ * (2 * Real.exp 1 * ν)) / φ^2 ≤ i := by
    apply le_csInf ⟨P z, Set.mem_range_self z⟩
    rintro _ ⟨x, rfl⟩
    have hm : 0 < m x := by
      have h := finite_boundary_forces_concentration ν hν a x.horizon_nonneg x.path x.mild hb
      change ν ≤ 64 * (B - x.horizon) * m x ^ 2 at h
      exact lt_of_le_of_ne (norm_nonneg _) (fun he => by rw [← he] at h; simp at h; linarith)
    obtain ⟨y, hy, hxy, hq⟩ := first_hit_duration ν hν a hb x
      (show m x < φ * m x from lt_mul_of_one_lt_left hm Real.one_lt_goldenRatio)
    let S := y.horizon - x.horizon
    let d := 2 * Real.exp 1 * ν
    have hd : 0 < d := by unfold d; positivity
    have hs : 0 ≤ S := sub_nonneg.mpr hxy
    change φ * m x ≤ m x + 2 * Real.sqrt S / Real.sqrt d * (φ * m x)^2 at hq
    have hk : Real.sqrt d ≤ Real.sqrt S * (2 * φ^3 * m x) := by
      rw [show 2 * Real.sqrt S / Real.sqrt d * (φ * m x)^2 =
          2 * Real.sqrt S * (φ * m x)^2 / Real.sqrt d by ring] at hq
      have h := (le_div_iff₀ (Real.sqrt_pos.mpr hd)).mp (sub_le_iff_le_add'.mpr hq)
      apply le_of_mul_le_mul_left _ hm
      have hh := mul_le_mul_of_nonneg_left h hp.le
      linarith only [hh, congrArg (fun v : ℝ => v * m x * Real.sqrt d) Real.goldenRatio_sq]
    have he : d ≤ S * (2 * φ^3 * m x)^2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk 2
      rwa [Real.sq_sqrt hd.le, mul_pow, Real.sq_sqrt hs] at h
    rw [div_le_iff₀ (by positivity)]
    have hy' := hi y
    unfold P at hy' ⊢
    change m y = φ * m x at hy
    rw [hy] at hy'
    unfold S d at he
    linarith only [hy', mul_le_mul_of_nonneg_left he hp.le]
  refine le_trans ?_ (hi z)
  rw [div_le_iff₀ (by positivity), Real.goldenRatio_sq] at step
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem finite_boundary_golden
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R)
    (hu : ∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1)
    (hb : BddAbove (reachableHorizons ν hν a)) :
    ν ≤ (4 * φ ^ 5) * (criticalMildMaximalTime ν hν a - T) *
      ‖u.1 ⟨T, ⟨hT, le_rfl⟩⟩‖ ^ 2 := by
  exact le_trans (by nlinarith [Real.add_one_le_exp 1] : ν ≤ 2 * Real.exp 1 * ν)
    (finite_boundary_sharp ν hν a hT u hu hb)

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
    (2 * Real.exp 1 * ν) / (4 * φ ^ 5) * (Real.log b - Real.log (b - T)) ≤
      ∫ s in (0 : ℝ)..T, ‖criticalMildPathExtension T hT u.1 s‖ ^ 2 := by
  let b := criticalMildMaximalTime ν hν a
  have ht : T < b := reachableHorizon_lt_criticalMildMaximalTime ν hν a hb
    (show T ∈ reachableHorizons ν hν a from ⟨hT, R, u, hu⟩)
  have hp : ∀ s ∈ Set.uIcc 0 T, 0 < b - s := by
    rw [Set.uIcc_of_le hT]
    exact fun s hs => sub_pos.mpr (hs.2.trans_lt ht)
  let g := fun s : ℝ => (2 * Real.exp 1 * ν) / (4 * φ ^ 5) / (b - s)
  have hg : IntervalIntegrable g MeasureTheory.volume 0 T :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun s hs => (hp s hs).ne')).intervalIntegrable
  have he : (∫ s in (0 : ℝ)..T, g s) =
      (2 * Real.exp 1 * ν) / (4 * φ ^ 5) * (Real.log b - Real.log (b - T)) := by
    have hd : ∀ s ∈ Set.uIcc 0 T,
        HasDerivAt (fun x => -((2 * Real.exp 1 * ν) / (4 * φ ^ 5)) * Real.log (b - x)) (g s) s := by
      intro s hs
      convert (((hasDerivAt_id' s).const_sub b).log (hp s hs).ne').const_mul
        (-((2 * Real.exp 1 * ν) / (4 * φ ^ 5))) using 1
      dsimp [g]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg, sub_zero]
    ring
  dsimp only
  rw [← he]
  apply intervalIntegral.integral_mono_on hT hg
    (((continuous_criticalMildPathExtension T hT u.1).norm.pow 2).intervalIntegrable _ _)
  intro s hs
  have hc := finite_boundary_sharp ν hν a hs.1
    (criticalMildPathBallRestrict hs.2 u)
    (criticalMildPathBallRestrict_satisfies_original_mild ν hν a hs.1 hT hs.2 u hu) hb
  change g s ≤ ‖criticalMildPathExtension T hT u.1 s‖ ^ 2
  rw [criticalMildPathExtension_apply T hT u.1 hs]
  apply (div_le_iff₀ (sub_pos.mpr (hs.2.trans_lt ht))).mpr
  apply (div_le_iff₀ (by have := Real.goldenRatio_pos; positivity : (0 : ℝ) < 4 * φ ^ 5)).mpr
  change ‖u.1 ⟨s, hs⟩‖ ^ 2 * (b - s) * (4 * φ ^ 5) ≥ 2 * Real.exp 1 * ν
  refine hc.trans ?_
  change (4 * φ ^ 5) * (b - s) * ‖u.1 ⟨s, hs⟩‖ ^ 2 ≤ ‖u.1 ⟨s, hs⟩‖ ^ 2 * (b - s) * (4 * φ ^ 5)
  exact le_of_eq (by ring)

/-- At a finite boundary the fourth-power budget grows at least reciprocally.
This pairs with the product of a squared H² supremum and an integrated
squared H³ estimate. -/
theorem finite_boundary_fourth_cost
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R)
    (hu : ∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1)
    (hb : BddAbove (reachableHorizons ν hν a)) :
    let b := criticalMildMaximalTime ν hν a
    let c := (2 * Real.exp 1 * ν) / (4 * φ ^ 5)
    c ^ 2 * (1 / (b - T) - 1 / b) ≤
      ∫ s in (0 : ℝ)..T, ‖criticalMildPathExtension T hT u.1 s‖ ^ 4 := by
  let b := criticalMildMaximalTime ν hν a
  let c := (2 * Real.exp 1 * ν) / (4 * φ ^ 5)
  have ht : T < b := reachableHorizon_lt_criticalMildMaximalTime ν hν a hb
    (show T ∈ reachableHorizons ν hν a from ⟨hT, R, u, hu⟩)
  have hp : ∀ s ∈ Set.uIcc 0 T, 0 < b - s := by
    rw [Set.uIcc_of_le hT]
    exact fun s hs => sub_pos.mpr (hs.2.trans_lt ht)
  let g := fun s : ℝ => (c / (b - s))^2
  have hg : IntervalIntegrable g MeasureTheory.volume 0 T :=
    ((continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun s hs => (hp s hs).ne')).pow 2).intervalIntegrable
  have he : (∫ s in (0 : ℝ)..T, g s) = c^2 * (1 / (b - T) - 1 / b) := by
    have hd : ∀ s ∈ Set.uIcc 0 T,
        HasDerivAt (fun x => c^2 * (b - x)⁻¹) (g s) s := by
      intro s hs
      convert (((hasDerivAt_id' s).const_sub b).inv (hp s hs).ne').const_mul (c^2) using 1
      dsimp [g]
      have hn := hp s hs; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg, sub_zero]
    ring
  change c^2 * (1 / (b - T) - 1 / b) ≤ _
  rw [← he]
  apply intervalIntegral.integral_mono_on hT hg
    (((continuous_criticalMildPathExtension T hT u.1).norm.pow 4).intervalIntegrable _ _)
  intro s hs
  have hc := finite_boundary_sharp ν hν a hs.1
    (criticalMildPathBallRestrict hs.2 u)
    (criticalMildPathBallRestrict_satisfies_original_mild ν hν a hs.1 hT hs.2 u hu) hb
  change (c / (b - s))^2 ≤ ‖criticalMildPathExtension T hT u.1 s‖ ^ 4
  rw [criticalMildPathExtension_apply T hT u.1 hs, show 4 = 2 * 2 from rfl, pow_mul]
  have hd : 0 < (4 : ℝ) * φ ^ 5 := by have := Real.goldenRatio_pos; positivity
  have hs' : 0 < b - s := sub_pos.mpr (hs.2.trans_lt ht)
  apply pow_le_pow_left₀ (by unfold c; positivity)
  apply (div_le_iff₀ hs').mpr
  apply (div_le_iff₀ hd).mpr
  refine hc.trans ?_
  change (4 * φ ^ 5) * (b - s) * ‖u.1 ⟨s, hs⟩‖ ^ 2 ≤ ‖u.1 ⟨s, hs⟩‖ ^ 2 * (b - s) * (4 * φ ^ 5)
  exact le_of_eq (by ring)

/-- A reciprocal lower cost forces a logarithmic lower rate on any
exponential upper envelope, with the initial offset retained. -/
theorem log_rate_of_fourth_cost {b T c K D : ℝ}
    (ht : 0 ≤ T) (hb : T < b) (hc : 0 < c) (hk : 0 ≤ K) (hd : 0 ≤ D)
    (h : c^2 * (1 / (b-T) - 1 / b) ≤ K * Real.exp D) :
    Real.log b - Real.log (b-T) ≤ Real.log (1 + b*K/c^2) + D := by
  have hp := ht.trans_lt hb
  have hgap := sub_pos.mpr hb
  have h1 : b / (b-T) - 1 ≤ b*K/c^2 * Real.exp D := by
    calc
      _ = (b/c^2)*(c^2 * (1 / (b-T) - 1 / b)) := by field_simp
      _ ≤ (b/c^2)*(K*Real.exp D) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have h2 : b/(b-T) ≤ (1+b*K/c^2)*Real.exp D := by
    linarith [Real.add_one_le_exp D]
  have hm := Real.log_le_log (by positivity) h2
  rwa [Real.log_div hp.ne' hgap.ne', Real.log_mul (by positivity) (Real.exp_pos D).ne',
    Real.log_exp] at hm


/-- On a reached chart, any exponential fourth-power estimate must spend
at least this logarithmic amount in its exponent. No uniform upper
estimate or identification with a physical solution is assumed. -/
theorem finite_boundary_exponent_floor
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R)
    (hu : ∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1)
    (hb : BddAbove (reachableHorizons ν hν a))
    {K D : ℝ} (hk : 0 ≤ K) (hd : 0 ≤ D)
    (hcost : (∫ s in (0 : ℝ)..T, ‖criticalMildPathExtension T hT u.1 s‖ ^ 4) ≤
      K * Real.exp D) :
    let b := criticalMildMaximalTime ν hν a
    let c := (2 * Real.exp 1 * ν) / (4 * φ ^ 5)
    Real.log b - Real.log (b-T) ≤ Real.log (1 + b*K/c^2) + D := by
  have ht := reachableHorizon_lt_criticalMildMaximalTime ν hν a hb
    (show T ∈ reachableHorizons ν hν a from ⟨hT, R, u, hu⟩)
  exact log_rate_of_fourth_cost hT ht (by have := Real.goldenRatio_pos; positivity)
    hk hd ((finite_boundary_fourth_cost ν hν a hT u hu hb).trans hcost)

/-- A per-cap integral bound with subcritical logarithmic growth. -/
def SubcriticalLogBudget (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ C c : ℝ, c < (2 * Real.exp 1 * ν) / (4 * φ ^ 5) ∧
      ∀ T ∈ reachableHorizons ν hν a, T < b →
        ∃ hT : 0 ≤ T, ∃ R : ℝ, ∃ u : CriticalMildPathBall T R,
          (∀ τ : Set.Icc (0 : ℝ) T,
            u.1 τ = criticalMildImage ν hν a (criticalMildPathExtension T hT u.1)
              (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1) ∧
          (∫ s in (0 : ℝ)..T, ‖criticalMildPathExtension T hT u.1 s‖ ^ 2) ≤
            C + c * (Real.log b - Real.log (b - T))

/-- One chart per reached horizon suffices. The budget can depend on the
finite cap and may even grow logarithmically with coefficient below 2eν/(4φ⁵). -/
theorem unbounded_of_subcritical_log_budget
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (budget : SubcriticalLogBudget ν hν a) :
    ¬ BddAbove (reachableHorizons ν hν a) := by
  intro hb
  let b := criticalMildMaximalTime ν hν a
  obtain ⟨t, hmem, ht⟩ := exists_pos_reachableHorizon ν hν a
  have hpos : 0 < b := ht.trans
    (reachableHorizon_lt_criticalMildMaximalTime ν hν a hb hmem)
  obtain ⟨C, c, hc, hcost⟩ := budget b hpos
  let δ := Real.exp (Real.log b - C / ((2 * Real.exp 1 * ν) / (4 * φ ^ 5) - c))
  have hup : b ≤ b - δ := by
    apply csSup_le (Set.nonempty_of_mem hmem)
    intro T hT
    have hlt : T < b := reachableHorizon_lt_criticalMildMaximalTime ν hν a hb hT
    obtain ⟨ht', R, u, hu, hle⟩ := hcost T hT hlt
    have hl : (2 * Real.exp 1 * ν) / (4 * φ ^ 5) * (Real.log b - Real.log (b - T)) ≤
        C + c * (Real.log b - Real.log (b - T)) :=
      (finite_boundary_log_cost ν hν a ht' u hu hb).trans hle
    have hs : Real.log b - Real.log (b - T) ≤ C / ((2 * Real.exp 1 * ν) / (4 * φ ^ 5) - c) := by
      apply (le_div_iff₀ (sub_pos.mpr hc)).mpr
      linarith
    apply le_sub_comm.mpr
    apply (Real.log_le_log_iff (Real.exp_pos _) (sub_pos.mpr hlt)).mp
    rw [Real.log_exp]
    linarith
  exact (sub_lt_self b (show 0 < δ from Real.exp_pos _)).not_ge hup

/-- Arbitrarily long charts automatically form one coherent cofinal chain.
Choose charts independently at integer times, then use uniqueness on overlaps. -/
theorem cofinal_chain_of_unbounded
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (h : ¬ BddAbove (reachableHorizons ν hν a)) :
    ∃ C : CriticalMildCoherentChain ν hν a, C.CofinalLifespan := by
  have charts : ∀ n : ℕ, ∃ R : ℝ, ∃ u : CriticalMildPathBall (n : ℝ) R,
      ∀ τ : Icc (0 : ℝ) (n : ℝ),
        u.1 τ = criticalMildImage ν hν a (criticalMildPathExtension n (Nat.cast_nonneg n) u.1)
          (criticalMildPathBallExtension_divergenceFree (Nat.cast_nonneg n) u) τ.1 τ.2.1 := by
    intro n
    obtain ⟨T, ⟨ht, R, u, hu⟩, hn⟩ := not_bddAbove_iff.mp h (n : ℝ)
    exact ⟨R, criticalMildPathBallRestrict hn.le u,
      criticalMildPathBallRestrict_satisfies_original_mild ν hν a
        (Nat.cast_nonneg n) ht hn.le u hu⟩
  choose R u hu using charts
  let U := fun n : ℕ => criticalMildPathExtension n (Nat.cast_nonneg n) (u n).1
  have du := fun n : ℕ => criticalMildPathBallExtension_divergenceFree (Nat.cast_nonneg n) (u n)
  have bu := fun n : ℕ => criticalMildPathBallExtension_norm_le (Nat.cast_nonneg n) (u n)
  have cu := fun n : ℕ => continuous_criticalMildPathExtension n (Nat.cast_nonneg n) (u n).1
  have mu : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) (n : ℝ), ∀ hs : 0 ≤ s,
      U n s = criticalMildImage ν hν a (U n) (du n) s hs := by
    intro n s hs _
    exact (criticalMildPathExtension_apply n (Nat.cast_nonneg n) (u n).1 hs).trans (hu n ⟨s, hs⟩)
  have mono : Monotone (fun n : ℕ => (n : ℝ)) := fun _ _ hmn => Nat.cast_le.mpr hmn
  refine ⟨{ horizon := fun n => n
            radius := R
            horizon_nonneg := Nat.cast_nonneg
            path := u
            mild := hu
            horizon_mono := mono
            pairwise := ?_
            strict_local_extension := fun n => by simp }, ?_⟩
  · intro m n hmn
    have hle : (m : ℝ) ≤ n := mono hmn
    have he := bounded_mild_unique ν hν a (U n) (U m) (cu n) (cu m) (du n) (du m)
      (Nat.cast_nonneg m) ((norm_nonneg _).trans ((bu n 0).trans (le_max_left _ (R m))))
      (fun s => (bu n s).trans (le_max_left _ _)) (fun s => (bu m s).trans (le_max_right _ _))
      (fun s hs => mu n s ⟨hs.1, hs.2.trans hle⟩) (mu m)
    apply ContinuousMap.ext
    intro τ
    have hv := he τ.2
    unfold U at hv
    rw [criticalMildPathExtension_apply n (Nat.cast_nonneg n) (u n).1 ⟨τ.2.1, τ.2.2.trans hle⟩,
      criticalMildPathExtension_apply m (Nat.cast_nonneg m) (u m).1 τ.2] at hv
    exact hv
  · intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, ht, hn.le⟩

/-- A single continuous global mild trajectory, without an additional
compatibility or uniform radius assumption. -/
theorem global_mild_of_unbounded
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (h : ¬ BddAbove (reachableHorizons ν hν a)) :
    ∃ U : ℝ → WeightedLatticeBanach, ∃ d : ∀ s, LatticeDivergenceFree (U s),
      Continuous (fun t : Ici (0 : ℝ) => U t.1) ∧
      ∀ t : ℝ, ∀ ht : 0 ≤ t, U t = criticalMildImage ν hν a U d t ht := by
  obtain ⟨C, hc⟩ := cofinal_chain_of_unbounded ν hν a h
  exact ⟨C.totalExtension, C.totalExtension_divergenceFree,
    C.continuous_totalExtension_on_nonneg_of_cofinal hc,
    C.totalExtension_satisfies_mild_of_cofinal hc⟩

/-- Exactly the cofinal-chain obligation. In the reverse direction one long
chart supplies all shorter witnesses with c = 0. -/
theorem log_budget_iff_cofinal_chain
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach) :
    SubcriticalLogBudget ν hν a ↔
      ∃ C : CriticalMildCoherentChain ν hν a, C.CofinalLifespan := by
  constructor
  · exact fun h => cofinal_chain_of_unbounded ν hν a
      (unbounded_of_subcritical_log_budget ν hν a h)
  rintro ⟨C, hc⟩ b hb
  obtain ⟨n, _, hn⟩ := hc b hb.le
  refine ⟨b * C.radius n ^ 2, 0, by positivity, ?_⟩
  rintro T ⟨hT, _⟩ hTb
  have hle := hTb.le.trans hn
  let u := criticalMildPathBallRestrict hle (C.path n)
  refine ⟨hT, C.radius n, u, criticalMildPathBallRestrict_satisfies_original_mild
    ν hν a hT (C.horizon_nonneg n) hle (C.path n) (C.mild n), ?_⟩
  rw [zero_mul, add_zero]
  calc
    _ ≤ ∫ _s in (0 : ℝ)..T, C.radius n ^ 2 := by
      apply intervalIntegral.integral_mono_on hT
        (((continuous_criticalMildPathExtension T hT u.1).norm.pow 2).intervalIntegrable _ _)
        intervalIntegrable_const
      intro s _
      exact pow_le_pow_left₀ (norm_nonneg _) (criticalMildPathBallExtension_norm_le hT u s) 2
    _ ≤ _ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hTb.le (sq_nonneg _)

end Navier.Analysis.CriticalMildReachableTimes

#print axioms Navier.Analysis.CriticalMildReachableTimes.exists_pos_reachableHorizon
#print axioms Navier.Analysis.CriticalMildReachableTimes.restart_with_terminal_bound
#print axioms Navier.Analysis.CriticalMildReachableTimes.reachable_of_subcritical_step
#print axioms Navier.Analysis.CriticalMildReachableTimes.exists_larger_reachableHorizon
#print axioms Navier.Analysis.CriticalMildReachableTimes.no_reachableHorizon_isGreatest
#print axioms Navier.Analysis.CriticalMildReachableTimes.reachableHorizon_lt_criticalMildMaximalTime
#print axioms Navier.Analysis.CriticalMildReachableTimes.criticalMildMaximalTime_not_reachable
#print axioms Navier.Analysis.CriticalMildReachableTimes.criticalMild_continuation_alternative
#print axioms Navier.Analysis.CriticalMildReachableTimes.finite_boundary_forces_concentration
#print axioms Navier.Analysis.CriticalMildReachableTimes.geometric_restart_gap
#print axioms Navier.Analysis.CriticalMildReachableTimes.geometric_restart_optimal
#print axioms Navier.Analysis.CriticalMildReachableTimes.sharp_heat_symbol
#print axioms Navier.Analysis.CriticalMildReachableTimes.sharp_output_bound
#print axioms Navier.Analysis.CriticalMildReachableTimes.sharp_duhamel_bound
#print axioms Navier.Analysis.CriticalMildReachableTimes.restart_tail_translate
#print axioms Navier.Analysis.CriticalMildReachableTimes.bounded_mild_unique
#print axioms Navier.Analysis.CriticalMildReachableTimes.first_hit_duration
#print axioms Navier.Analysis.CriticalMildReachableTimes.finite_boundary_sharp
#print axioms Navier.Analysis.CriticalMildReachableTimes.finite_boundary_golden
#print axioms Navier.Analysis.CriticalMildReachableTimes.finite_boundary_log_cost
#print axioms Navier.Analysis.CriticalMildReachableTimes.unbounded_of_subcritical_log_budget
#print axioms Navier.Analysis.CriticalMildReachableTimes.cofinal_chain_of_unbounded
#print axioms Navier.Analysis.CriticalMildReachableTimes.global_mild_of_unbounded
#print axioms Navier.Analysis.CriticalMildReachableTimes.log_budget_iff_cofinal_chain
#print axioms Navier.Analysis.CriticalMildReachableTimes.sharp_heat_symbol_attained
#print axioms Navier.Analysis.CriticalMildReachableTimes.finite_boundary_fourth_cost
#print axioms Navier.Analysis.CriticalMildReachableTimes.log_rate_of_fourth_cost
#print axioms Navier.Analysis.CriticalMildReachableTimes.finite_boundary_exponent_floor
