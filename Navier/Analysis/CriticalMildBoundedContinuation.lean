import Navier.Analysis.CriticalMildDirectLimit
import Navier.Analysis.CriticalMildQuantitativeRestart

/-!
# Quantitative conditional continuation of critical mild paths

The sole scientific hypothesis in this module is `CriticalMildTerminalNormBound`:
every finite original-data mild chart has terminal critical norm at most `M`.
Given it, the concrete Banach selector supplies the same positive duration at
every restart.  This is a conditional continuation theorem, not a proof of the
terminal bound.
-/

set_option autoImplicit false
noncomputable section

namespace Navier.Analysis.CriticalMildBoundedContinuation

open Set
open Navier
open Navier.Analysis.CriticalMildCompatibleSuccessor
open Navier.Analysis.CriticalMildDirectLimit
open Navier.Analysis.CriticalMildDuhamelBochner
open Navier.Analysis.CriticalMildLocalSelection
open Navier.Analysis.CriticalMildPathFixedPoint
open Navier.Analysis.CriticalMildQuantitativeRestart
open Navier.Analysis.CriticalMildRestrictionCompatibility
open Navier.Analysis.CriticalMildSelfMap
open Navier.Analysis.CriticalMildWeightedBanach

/-- The single unproved analytic payload: every finite original-data mild
chart has terminal critical norm at most `M`. -/
def CriticalMildTerminalNormBound (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) : Prop :=
  ∀ {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R),
    (∀ τ : Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1) →
      ‖u.1 ⟨T, ⟨hT, le_rfl⟩⟩‖ ≤ M

/-- **Finite-chart Oseen--Duhamel terminal estimate.**  The terminal value of
an actual critical mild chart is controlled by the heat contraction and the
literal nonlinear Bochner integral.  The dependence on the chart horizon and
radius remains explicit; in particular, this does not manufacture the uniform
constant required by `CriticalMildTerminalNormBound`. -/
theorem terminal_norm_le_heatDuhamel_budget
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R)
    (hmild : ∀ τ : Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1) :
    ‖u.1 ⟨T, ⟨hT, le_rfl⟩⟩‖ ≤
      ‖a‖ + (2 * Real.sqrt T / Real.sqrt ν) * R ^ 2 := by
  let ext : ℝ → WeightedLatticeBanach := criticalMildPathExtension T hT u.1
  have hextc : Continuous ext := continuous_criticalMildPathExtension T hT u.1
  have hextdf : ∀ s, LatticeDivergenceFree (ext s) :=
    criticalMildPathBallExtension_divergenceFree hT u
  have hR : 0 ≤ R :=
    (norm_nonneg (u.1 ⟨T, ⟨hT, le_rfl⟩⟩)).trans
      (criticalMildPathBall_norm_le u ⟨T, ⟨hT, le_rfl⟩⟩)
  have hextR : ∀ s ∈ Ioc (0 : ℝ) T, ‖ext s‖ ≤ R := by
    intro s _hs
    exact criticalMildPathBallExtension_norm_le hT u s
  rw [hmild ⟨T, ⟨hT, le_rfl⟩⟩]
  exact norm_criticalMildImage_le ν hν a ext hextc hextdf hR hT hextR

/-- The radius that balances the self-map cost and half-contraction.
For zero data any positive radius works, so choose one. -/
def restartRadius (M : ℝ) : ℝ := if 0 < M then 4 * M / 3 else 1

theorem restartRadius_pos (M : ℝ) : 0 < restartRadius M := by
  unfold restartRadius
  split <;> positivity

/-- With a positive budget this is exactly 9ν/(1024 M²). -/
def boundedRestartDuration (ν M : ℝ) : ℝ :=
  (Real.sqrt ν / (8 * restartRadius M)) ^ 2

theorem boundedRestartDuration_pos (ν : ℝ) (hν : 0 < ν) (M : ℝ) (_hM : 0 ≤ M) :
    0 < boundedRestartDuration ν M := by
  have := restartRadius_pos M
  unfold boundedRestartDuration
  positivity

/-- Optimize over every positive radius satisfying the same self-map and
half-contraction estimates. This bounds the selector, not the lifespan. -/
theorem restartDuration_maximal {ν M R T : ℝ} (hν : 0 < ν) (hM : 0 < M)
    (hR : 0 < R)
    (hb : M + (2 * Real.sqrt T / Real.sqrt ν) * R ^ 2 ≤ R)
    (hc : (4 * Real.sqrt T / Real.sqrt ν) * R ≤ 1 / 2) :
    T ≤ boundedRestartDuration ν M := by
  have hs := Real.sqrt_pos.mpr hν
  have hi := restartRadius_pos M
  have he : restartRadius M = 4 * M / 3 := by simp [restartRadius, hM]
  have h : Real.sqrt T / Real.sqrt ν * (8 * restartRadius M) ≤ 1 := by
    rcases le_total (restartRadius M) R with h | h
    · calc
        _ ≤ Real.sqrt T / Real.sqrt ν * (8 * R) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 1 := by rw [mul_div_assoc] at hc; linarith
    · have hx : 4 * restartRadius M * (R - M) ≤ R ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h)
          (show 0 ≤ 3 * restartRadius M - R by linarith),
          congrArg (fun v : ℝ => v * restartRadius M) he]
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hR)
      rw [mul_div_assoc] at hb
      linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 4 * restartRadius M by positivity)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hs, one_mul] at h
  have hle := (le_div_iff₀ (show 0 < 8 * restartRadius M by positivity)).mpr h
  unfold boundedRestartDuration
  rcases le_total T 0 with hT | hT
  · exact hT.trans (sq_nonneg _)
  · nlinarith [Real.sq_sqrt hT, Real.sqrt_nonneg T]

/-- The same norm budget gives a strictly longer restart for all positive M. -/
theorem old_horizon_lt_restartDuration {ν M : ℝ} (hν : 0 < ν) (hM : 0 < M) :
    criticalMildBoundedHorizon ν M < boundedRestartDuration ν M := by
  have hr := restartRadius_pos M
  have h : restartRadius M < (criticalMildBoundedRadius M) ^ 2 := by
    simp only [restartRadius, hM, ↓reduceIte, criticalMildBoundedRadius]
    nlinarith [sq_nonneg M]
  have hd : 8 * restartRadius M < 8 * (criticalMildBoundedRadius M) ^ 2 := by linarith
  have hx := div_lt_div_of_pos_left (Real.sqrt_pos.mpr hν) (by positivity) hd
  unfold criticalMildBoundedHorizon boundedRestartDuration
  have hp : 0 < 8 * (criticalMildBoundedRadius M) ^ 2 := by linarith
  exact pow_lt_pow_left₀ hx (by positivity) (by decide)

theorem exists_restart_trajectory
    (ν : ℝ) (hν : 0 < ν) (M : ℝ) (hM : 0 ≤ M)
    (a : WeightedLatticeBanach) (ha : ‖a‖ ≤ M) :
    ∃ hT : 0 < boundedRestartDuration ν M,
      ∃ u : CriticalMildPathBall (boundedRestartDuration ν M)
      (restartRadius M),
      ∀ τ : Icc (0 : ℝ) (boundedRestartDuration ν M),
        u.1 τ = criticalMildImage ν hν a
          (criticalMildPathExtension (boundedRestartDuration ν M)
            hT.le u.1)
          (criticalMildPathBallExtension_divergenceFree hT.le u) τ.1 τ.2.1 := by
  have hr := restartRadius_pos M
  have hs := Real.sqrt_pos.mpr hν
  have hT := boundedRestartDuration_pos ν hν M hM
  have he : Real.sqrt (boundedRestartDuration ν M) =
      Real.sqrt ν / (8 * restartRadius M) :=
    Real.sqrt_sq (by positivity)
  have hb : ‖a‖ + (2 * Real.sqrt (boundedRestartDuration ν M) / Real.sqrt ν) *
      restartRadius M ^ 2 ≤ restartRadius M := by
    rw [he, show 2 * (Real.sqrt ν / (8 * restartRadius M)) / Real.sqrt ν *
      restartRadius M ^ 2 = restartRadius M / 4 by field_simp; norm_num]
    unfold restartRadius
    split <;> linarith
  have hc : (4 * Real.sqrt (boundedRestartDuration ν M) / Real.sqrt ν) *
      restartRadius M = 1 / 2 := by rw [he]; field_simp; norm_num
  exact ⟨hT, exists_criticalMild_trajectory ν hν a hT.le hr.le hb (by rw [hc]; norm_num)⟩

/-- A finite original-data chart, retaining the terminal estimate needed for
the next exact-duration restart. -/
structure CriticalMildBoundedState (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) where
  horizon : ℝ
  radius : ℝ
  horizon_nonneg : 0 ≤ horizon
  path : CriticalMildPathBall horizon radius
  mild : ∀ τ : Icc (0 : ℝ) horizon,
    path.1 τ = criticalMildImage ν hν a
      (criticalMildPathExtension horizon horizon_nonneg path.1)
      (criticalMildPathBallExtension_divergenceFree horizon_nonneg path) τ.1 τ.2.1
  terminal_norm_le : ‖path.1 ⟨horizon, ⟨horizon_nonneg, le_rfl⟩⟩‖ ≤ M
  terminal_norm_le_heatDuhamel :
    ‖path.1 ⟨horizon, ⟨horizon_nonneg, le_rfl⟩⟩‖ ≤
      ‖a‖ + (2 * Real.sqrt horizon / Real.sqrt ν) * radius ^ 2

theorem exists_initial_boundedState (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M) :
    ∃ x : CriticalMildBoundedState ν hν a M,
      x.horizon = boundedRestartDuration ν M := by
  obtain ⟨hT, u, hu⟩ :=
    exists_restart_trajectory ν hν M hM a ha
  let x : CriticalMildBoundedState ν hν a M :=
    ⟨boundedRestartDuration ν M, restartRadius M, hT.le, u, hu,
      hbound hT.le u hu,
      terminal_norm_le_heatDuhamel_budget ν hν a hT.le u hu⟩
  exact ⟨x, rfl⟩

/-- A bounded state has a compatible successor whose horizon is increased by
exactly the concrete selector duration. -/
theorem exists_bounded_successor (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M)
    (x : CriticalMildBoundedState ν hν a M) :
    ∃ y : CriticalMildBoundedState ν hν a M,
      ∃ hxy : x.horizon < y.horizon,
        y.horizon = x.horizon + boundedRestartDuration ν M ∧
        criticalMildPathRestrict hxy.le y.path.1 = x.path.1 := by
  let b : WeightedLatticeBanach := x.path.1 ⟨x.horizon, ⟨x.horizon_nonneg, le_rfl⟩⟩
  have hb : ‖b‖ ≤ M := x.terminal_norm_le
  obtain ⟨hS, v, hv⟩ :=
    exists_restart_trajectory ν hν M hM b hb
  have hbdf : LatticeDivergenceFree b :=
    criticalMildPathBall_divergenceFree x.path
      ⟨x.horizon, ⟨x.horizon_nonneg, le_rfl⟩⟩
  have hjoin : v.1 ⟨0, ⟨le_rfl, hS.le⟩⟩ = b := by
    have hz := hv ⟨0, ⟨le_rfl, hS.le⟩⟩
    rw [criticalMildImage_zero_nonlinear] at hz
    rw [Navier.Analysis.CriticalMildHeatFlowLinear.weightedHeatFlow_zero_of_divergenceFree
      ν hν.le b hbdf] at hz
    exact hz
  let w : CriticalMildPathBall (x.horizon + boundedRestartDuration ν M)
      (max x.radius (restartRadius M)) :=
    ⟨criticalMildTwoIntervalPath x.horizon_nonneg hS.le x.path v hjoin, by
      intro τ
      exact ⟨criticalMildTwoIntervalExtension_divergenceFree
          x.horizon_nonneg hS.le x.path v τ.1,
        norm_criticalMildTwoIntervalExtension_le_max
          x.horizon_nonneg hS.le x.path v τ.1⟩⟩
  have hw_nonneg : 0 ≤ x.horizon + boundedRestartDuration ν M :=
    add_nonneg x.horizon_nonneg (boundedRestartDuration_pos ν hν M hM).le
  have hw_mild : ∀ τ : Icc (0 : ℝ) (x.horizon + boundedRestartDuration ν M),
      w.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension (x.horizon + boundedRestartDuration ν M) hw_nonneg w.1)
        (criticalMildPathBallExtension_divergenceFree hw_nonneg w) τ.1 τ.2.1 := by
    intro τ
    simpa only [w] using criticalMildTwoIntervalPath_satisfies_original_mild
      ν hν a x.horizon_nonneg hS.le x.path v hjoin x.mild hv
      (criticalMildPathBallExtension_divergenceFree hw_nonneg w) τ
  let y : CriticalMildBoundedState ν hν a M :=
    ⟨x.horizon + boundedRestartDuration ν M,
      max x.radius (restartRadius M), hw_nonneg, w, hw_mild,
      hbound hw_nonneg w hw_mild,
      terminal_norm_le_heatDuhamel_budget ν hν a hw_nonneg w hw_mild⟩
  have hxy : x.horizon < y.horizon := by
    dsimp [y]
    linarith [boundedRestartDuration_pos ν hν M hM]
  refine ⟨y, hxy, rfl, ?_⟩
  apply ContinuousMap.ext
  intro τ
  change criticalMildTwoIntervalPath x.horizon_nonneg hS.le x.path v hjoin
      (criticalMildTimeInclusion hxy.le τ) = x.path.1 τ
  simpa [criticalMildTimeInclusion] using
    (criticalMildTwoIntervalPath_apply_of_le x.horizon_nonneg hS.le x.path v hjoin
      (criticalMildTimeInclusion hxy.le τ) τ.2.2)

noncomputable def boundedInitialState (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M) :
    CriticalMildBoundedState ν hν a M :=
  Classical.choose (exists_initial_boundedState ν hν a M hM ha hbound)

theorem boundedInitialState_horizon (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M) :
    (boundedInitialState ν hν a M hM ha hbound).horizon =
      boundedRestartDuration ν M :=
  (Classical.choose_spec (exists_initial_boundedState ν hν a M hM ha hbound))

noncomputable def boundedSuccessorState (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M)
    (x : CriticalMildBoundedState ν hν a M) : CriticalMildBoundedState ν hν a M :=
  Classical.choose (exists_bounded_successor ν hν a M hM hbound x)

theorem boundedSuccessorState_spec (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M)
    (x : CriticalMildBoundedState ν hν a M) :
    ∃ hxy : x.horizon < (boundedSuccessorState ν hν a M hM hbound x).horizon,
      (boundedSuccessorState ν hν a M hM hbound x).horizon =
        x.horizon + boundedRestartDuration ν M ∧
      criticalMildPathRestrict hxy.le
        (boundedSuccessorState ν hν a M hM hbound x).path.1 = x.path.1 :=
  Classical.choose_spec (exists_bounded_successor ν hν a M hM hbound x)

/-- The recursively selected exact-duration continuation chain. -/
noncomputable def boundedContinuationChain (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M) : ℕ →
    CriticalMildBoundedState ν hν a M
  | 0 => boundedInitialState ν hν a M hM ha hbound
  | n + 1 => boundedSuccessorState ν hν a M hM hbound
      (boundedContinuationChain ν hν a M hM ha hbound n)

theorem boundedContinuationChain_succ_horizon (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M) (n : ℕ) :
    (boundedContinuationChain ν hν a M hM ha hbound (n + 1)).horizon =
      (boundedContinuationChain ν hν a M hM ha hbound n).horizon +
        boundedRestartDuration ν M := by
  exact (boundedSuccessorState_spec ν hν a M hM hbound
    (boundedContinuationChain ν hν a M hM ha hbound n)).choose_spec.1

theorem boundedContinuationChain_adjacent_compatible (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M) (n : ℕ) :
    ∃ hxy :
      (boundedContinuationChain ν hν a M hM ha hbound n).horizon <
        (boundedContinuationChain ν hν a M hM ha hbound (n + 1)).horizon,
      criticalMildPathRestrict hxy.le
        (boundedContinuationChain ν hν a M hM ha hbound (n + 1)).path.1 =
          (boundedContinuationChain ν hν a M hM ha hbound n).path.1 := by
  obtain ⟨hxy, _, hcompat⟩ := boundedSuccessorState_spec ν hν a M hM hbound
    (boundedContinuationChain ν hν a M hM ha hbound n)
  refine ⟨?_, ?_⟩
  · simpa only [boundedContinuationChain] using hxy
  · simpa only [boundedContinuationChain] using hcompat

/-- Every stage has the explicit linear lower lifespan bound `Tₙ ≥ (n+1)δ`. -/
theorem boundedContinuationChain_horizon_lower (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * boundedRestartDuration ν M ≤
      (boundedContinuationChain ν hν a M hM ha hbound n).horizon := by
  induction n with
  | zero =>
      change ((0 + 1 : ℕ) : ℝ) * boundedRestartDuration ν M ≤
        (boundedInitialState ν hν a M hM ha hbound).horizon
      rw [boundedInitialState_horizon ν hν a M hM ha hbound]
      norm_num
  | succ n ih =>
      rw [boundedContinuationChain_succ_horizon ν hν a M hM ha hbound n]
      norm_num [Nat.cast_add, Nat.cast_one] at ih ⊢
      nlinarith [boundedRestartDuration_pos ν hν M hM]

/-- The horizons of the exact-duration chain are cofinal in the nonnegative
real line.  This is the quantitative continuation conclusion of the sole
terminal-bound hypothesis. -/
theorem boundedContinuationChain_cofinal (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M) :
    ∀ t : ℝ, 0 ≤ t → ∃ n : ℕ, t ≤
      (boundedContinuationChain ν hν a M hM ha hbound n).horizon := by
  intro t ht
  have hδ := boundedRestartDuration_pos ν hν M hM
  obtain ⟨n, hn⟩ := exists_nat_ge (t / boundedRestartDuration ν M)
  refine ⟨n, le_trans ?_ (boundedContinuationChain_horizon_lower
    ν hν a M hM ha hbound n)⟩
  have hn' : t / boundedRestartDuration ν M ≤ (n : ℝ) := by simpa using hn
  have hnonneg : 0 ≤ boundedRestartDuration ν M := hδ.le
  calc
    t = (t / boundedRestartDuration ν M) * boundedRestartDuration ν M := by
      field_simp
    _ ≤ (n : ℝ) * boundedRestartDuration ν M :=
      mul_le_mul_of_nonneg_right hn' hnonneg
    _ ≤ ((n + 1 : ℕ) : ℝ) * boundedRestartDuration ν M := by
      apply mul_le_mul_of_nonneg_right _ hnonneg
      exact_mod_cast Nat.le_succ n

theorem boundedContinuationChain_strictMono (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M) :
    StrictMono (fun n => (boundedContinuationChain ν hν a M hM ha hbound n).horizon) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (boundedContinuationChain_adjacent_compatible ν hν a M hM ha hbound n).choose

theorem boundedContinuationChain_pairwise (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M) {m n : ℕ} (hmn : m ≤ n) :
    criticalMildPathRestrict ((boundedContinuationChain_strictMono ν hν a M hM ha hbound).monotone hmn)
      (boundedContinuationChain ν hν a M hM ha hbound n).path.1 =
        (boundedContinuationChain ν hν a M hM ha hbound m).path.1 := by
  induction n, hmn using Nat.le_induction with
  | base => apply ContinuousMap.ext; intro τ; rfl
  | @succ n hmn ih =>
      obtain ⟨hnext, hcompat⟩ := boundedContinuationChain_adjacent_compatible ν hν a M hM ha hbound n
      have htrans := criticalMildPathRestrict_trans
        ((boundedContinuationChain_strictMono ν hν a M hM ha hbound).monotone hmn) hnext.le
        (boundedContinuationChain ν hν a M hM ha hbound (n + 1)).path.1
      calc
        _ = criticalMildPathRestrict ((boundedContinuationChain_strictMono ν hν a M hM ha hbound).monotone hmn)
          (criticalMildPathRestrict hnext.le (boundedContinuationChain ν hν a M hM ha hbound (n + 1)).path.1) := by simpa using htrans.symm
        _ = _ := by rw [hcompat]; exact ih

noncomputable def boundedCoherentChain (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M) :
    CriticalMildCoherentChain ν hν a where
  horizon n := (boundedContinuationChain ν hν a M hM ha hbound n).horizon
  radius n := (boundedContinuationChain ν hν a M hM ha hbound n).radius
  horizon_nonneg n := (boundedContinuationChain ν hν a M hM ha hbound n).horizon_nonneg
  path n := (boundedContinuationChain ν hν a M hM ha hbound n).path
  mild n := (boundedContinuationChain ν hν a M hM ha hbound n).mild
  horizon_mono := (boundedContinuationChain_strictMono ν hν a M hM ha hbound).monotone
  pairwise hmn := boundedContinuationChain_pairwise ν hν a M hM ha hbound hmn
  strict_local_extension n := (boundedContinuationChain_adjacent_compatible ν hν a M hM ha hbound n).choose

theorem boundedCoherentChain_cofinal (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M) :
    (boundedCoherentChain ν hν a M hM ha hbound).CofinalLifespan := by
  intro t ht
  obtain ⟨n, hn⟩ := boundedContinuationChain_cofinal ν hν a M hM ha hbound t ht
  exact ⟨n, ht, hn⟩

/-- Restriction at the requested time recovers the terminal budget even
between adjacent restart nodes, without paying the larger restart radius. -/
theorem norm_totalExtension_le (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M) (t : ℝ) (ht : 0 ≤ t) :
    ‖(boundedCoherentChain ν hν a M hM ha hbound).totalExtension t‖ ≤ M := by
  let C := boundedCoherentChain ν hν a M hM ha hbound
  obtain ⟨n, hn⟩ := boundedCoherentChain_cofinal ν hν a M hM ha hbound t ht
  rw [C.totalExtension_eq_stage n hn]
  exact hbound ht (criticalMildPathBallRestrict hn.2 (C.path n))
    (criticalMildPathBallRestrict_satisfies_original_mild ν hν a ht
      (C.horizon_nonneg n) hn.2 (C.path n) (C.mild n))

theorem bounded_global_mild_of_terminalNormBound (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (M : ℝ) (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M) :
    ∀ t : ℝ, ∀ ht : 0 ≤ t,
      (boundedCoherentChain ν hν a M hM ha hbound).totalExtension t =
        criticalMildImage ν hν a (boundedCoherentChain ν hν a M hM ha hbound).totalExtension
          (boundedCoherentChain ν hν a M hM ha hbound).totalExtension_divergenceFree t ht :=
  (boundedCoherentChain ν hν a M hM ha hbound).totalExtension_satisfies_mild_of_cofinal
    (boundedCoherentChain_cofinal ν hν a M hM ha hbound)

/-- Under the explicit terminal critical-norm bound, the constructed global
mild representative is continuous on nonnegative time.  Its zero extension
to all real times is deliberately not claimed continuous at zero. -/
theorem continuous_bounded_global_mild_on_nonneg_of_terminalNormBound
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach) (M : ℝ)
    (hM : 0 ≤ M) (ha : ‖a‖ ≤ M)
    (hbound : CriticalMildTerminalNormBound ν hν a M) :
    Continuous (fun t : Ici (0 : ℝ) =>
      (boundedCoherentChain ν hν a M hM ha hbound).totalExtension t.1) :=
  (boundedCoherentChain ν hν a M hM ha hbound).continuous_totalExtension_on_nonneg_of_cofinal
    (boundedCoherentChain_cofinal ν hν a M hM ha hbound)

end Navier.Analysis.CriticalMildBoundedContinuation

#print axioms Navier.Analysis.CriticalMildBoundedContinuation.exists_bounded_successor
#print axioms Navier.Analysis.CriticalMildBoundedContinuation.terminal_norm_le_heatDuhamel_budget
#print axioms Navier.Analysis.CriticalMildBoundedContinuation.boundedContinuationChain_horizon_lower
#print axioms Navier.Analysis.CriticalMildBoundedContinuation.boundedContinuationChain_cofinal
#print axioms Navier.Analysis.CriticalMildBoundedContinuation.continuous_bounded_global_mild_on_nonneg_of_terminalNormBound
