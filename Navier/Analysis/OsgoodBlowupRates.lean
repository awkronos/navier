import Navier.Analysis.BealeKatoMajda
import Navier.Analysis.BKMLogBootstrap
import Navier.Analysis.BKMForcedBreakdownNecessity
import Navier.Analysis.CriticalMildBoundedContinuation
import Navier.Analysis.CriticalMildQuantitativeRestart
import Navier.Analysis.CriticalMildReachableTimes

/-!
# Superlinear Osgood / Leray blow-up rates, BKM scaling sharpness, `LogBKMControl`
# necessity, and quantitative `CriticalMild` blow-up lower bounds

This module supplies four tightly connected analytic results on top of the
existing BKM and `CriticalMild` infrastructure:

1. **Unconditional Superlinear Osgood / Leray Blow-Up Rates.**
   For any `p > 1`, `C > 0`, `T > 0`, if a positive `C¹` control `Y` on `[0, T)`
   satisfies `Y'(t) ≤ C · (Y t)^p`, then `t ↦ (Y t)^(1 - p) + C · (p - 1) · t`
   is monotone nondecreasing on `[0, T)` (`osgood_superlinear_monotone`).
   This immediately delivers:
   * the unconditional finite-time survival bound `osgood_superlinear_lifespan`,
   * the unconditional Leray blow-up lower bound `leray_superlinear_blowup_rate`:
     `Y t ≥ (C · (p - 1) · (T - t)) ^ (-1 / (p - 1))` for every `t ∈ [0, T)`,
     together with its `Tendsto Y (𝓝[<] T) atTop` form
     `leray_superlinear_blowup_rate_of_tendsto`,
   * clean rational / square-root specializations for `p = 2` (Riccati /
     vorticity-stretching, `leray_riccati_blowup_rate`: `Y t ≥ 1 / (C (T - t))`)
     and `p = 3` (3D Navier–Stokes `H¹` enstrophy, Leray 1934,
     `leray_enstrophy_blowup_rate`: `Y t ≥ 1 / √(2 C (T - t))` and
     `leray_h1_seminorm_blowup_rate`: `√(Y t) ≥ (2 C (T - t))^(-1/4)`).

2. **BKM Critical Scaling Sharpness (`(T - t)⁻¹` Threshold) & Sub-Critical /
   Iterated-Log Osgood Blow-Up Exclusion.**
   * `subcritical_power_integral_le`: any continuous `g` on `[0, T)` bounded by
     `K / (T - s)^α` (`α < 1`, `K ≥ 0`) has uniform integral bound
     `∫₀ᵗ g ≤ K · T^(1 - α) / (1 - α)` for all `t ∈ [0, T)`.
   * `bkm_excludes_subcritical_power_blowup` and
     `logBkm_excludes_subcritical_power_blowup`: subcritical power majorants
     satisfy the finite-integral hypothesis of both `BKMControl` and
     `LogBKMControl`, hence exclude `PointEvaluationBreakdownWitness`.
   * `bkm_breakdown_violates_subcritical_power` and
     `logBkm_breakdown_violates_subcritical_power`: at any breakdown, the rate
     must strictly exceed `K / (T - t)^α` at some interior time `t ∈ (0, T)`.
   * `iterated_log_integral_le`, `bkm_excludes_iterated_log_blowup`,
     `logBkm_excludes_iterated_log_blowup`, `bkm_breakdown_violates_iterated_log`,
     `logBkm_breakdown_violates_iterated_log`: the sharper Osgood iterated-log
     threshold `K / ((T - s) · (log (e · T / (T - s)))^(1 + δ))` (`δ > 0`),
     with exact uniform integral bound `K / δ`.

3. **Closing the `LogBKMControl` Necessity Gap in `BKMForcedBreakdownNecessity`.**
   * `not_logBkmControl_of_speedUnboundedBelow`,
     `not_logBkmControl_of_speedUnboundedAtOne`,
     `selected_candidate_forces_no_LogBKM_control_in_every_smooth_competitor`,
     `selected_candidate_admits_no_LogBKM_control`, and
     `logBkmControl_class_nonvacuous`:
     every smooth competitor in the repository's forced blow-up class admits no
     `LogBKMControl` on `[0, 1)`, matching the `BKMControl` necessity theorem.

4. **Sharp Quantitative Blow-Up Lower Bound on the `CriticalMild` Frontier.**
   * `criticalMild_restart_budget_iff` pins the threshold for the scalar self-map
     and strict-contraction estimates. The reachable-time argument then gives
     `sqrt (ν / (64 (T* - t))) ≤ ‖u(t)‖` at every point of a coherent chain
     with finite maximal time.
   * `criticalMildBoundedHorizon_eq`: `criticalMildBoundedHorizon ν M = ν / (64 (M + 1)^4)`.
   * `exists_criticalMild_quantitative_extension`: every finite original-data
     mild chart `u` on `[0, t]` with terminal value `b = u(t)` extends via
     two-interval Banach restart gluing to `[0, t + ν / (64 (‖b‖ + 1)^4)]`.
   * `criticalMild_blowup_rate_lower_bound`,
     `criticalMild_chart_blowup_lower_bound`, and
     `criticalMild_coherentChain_blowup_lower_bound`:
     if a mild chart (or coherent chain) cannot extend past `T*` (in particular
     at `T* = criticalMildMaximalTime ν hν a` when `BddAbove (reachableHorizons ν hν a)`),
     then at every reached time `t < T*`,
     `(‖u(t)‖ + 1)^4 ≥ ν / (64 (T* - t))` and
     `‖u(t)‖ + 1 ≥ (ν / (64 (T* - t)))^(1/4)` (strictly `<` at `criticalMildMaximalTime`).
   * `exists_criticalMild_extension_past_of_small_product`,
     `criticalMild_extends_past_of_liminf_sequence`, and
     `criticalMild_extends_past_of_subcritical_quarter_power`:
     contrapositive continuation criteria strictly tightening
     `CriticalMildTerminalNormBound` — a single point or `t_n → T*⁻` witness
     with `(‖u(t_n)‖ + 1)^4 (T* - t_n) < ν / 64` already forces continuation
     strictly past `T*`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology ContDiff

namespace Navier.Analysis.OsgoodBlowupRates

open Navier
open Navier.Analysis.BealeKatoMajda
open Navier.Analysis.BKMForcedBreakdownNecessity
open Navier.Analysis.OfficialABEncoding
open Navier.Analysis.Vorticity
open Navier.Breakdown
open Navier.Construction.ProblemStatement
open Navier.Analysis.CriticalMildBoundedContinuation
open Navier.Analysis.CriticalMildCompatibleSuccessor
open Navier.Analysis.CriticalMildDirectLimit
open Navier.Analysis.CriticalMildDuhamelBochner
open Navier.Analysis.CriticalMildLocalSelection
open Navier.Analysis.CriticalMildPathFixedPoint
open Navier.Analysis.CriticalMildQuantitativeRestart
open Navier.Analysis.CriticalMildReachableTimes
open Navier.Analysis.CriticalMildRestrictionCompatibility
open Navier.Analysis.CriticalMildSelfMap
open Navier.Analysis.CriticalMildWeightedBanach

private abbrev EVelocityField := Navier.Construction.ProblemStatement.VelocityField
private abbrev EPressureField := Navier.Construction.ProblemStatement.PressureField

/-!
## Part 1: Unconditional Superlinear Osgood / Leray Blow-Up Rate Lower Bounds
-/

/-- **Superlinear Osgood monotonicity.**  If `p > 1` and `Y > 0` on
`[0, T)` is continuous on `[0, T)`, differentiable on `(0, T)` with derivative
`Y' t ≤ C * (Y t) ^ p`, then `t ↦ (Y t) ^ (1 - p) + C * (p - 1) * t` is
monotone nondecreasing on `[0, T)`. -/
theorem osgood_superlinear_monotone
    {Y Y' : ℝ → ℝ} {p C T : ℝ}
    (hp : 1 < p)
    (hYc : ContinuousOn Y (Set.Ico 0 T))
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (hYpos : ∀ t ∈ Set.Ico 0 T, 0 < Y t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ C * (Y t) ^ p) :
    MonotoneOn (fun t => (Y t) ^ (1 - p) + C * (p - 1) * t) (Set.Ico 0 T) := by
  set F : ℝ → ℝ := fun t => (Y t) ^ (1 - p) + C * (p - 1) * t with hFdef
  have hFc : ContinuousOn F (Set.Ico 0 T) := by
    refine ContinuousOn.add ?_ (continuousOn_const.mul continuousOn_id)
    refine hYc.rpow_const fun t ht => Or.inl (ne_of_gt (hYpos t ht))
  have hFderiv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt F ((1 - p) * (Y t) ^ (-p) * Y' t + C * (p - 1)) t := by
    intro t ht
    have htIco : t ∈ Set.Ico 0 T := ⟨le_of_lt ht.1, ht.2⟩
    have hYne : Y t ≠ 0 := ne_of_gt (hYpos t htIco)
    have h1 : HasDerivAt (fun s => (Y s) ^ (1 - p))
        ((1 - p) * (Y t) ^ (1 - p - 1) * Y' t) t := by
      convert (hYderiv t ht).rpow_const (p := 1 - p) (Or.inl hYne) using 1
      ring
    have h1' : HasDerivAt (fun s => (Y s) ^ (1 - p))
        ((1 - p) * (Y t) ^ (-p) * Y' t) t := by
      have hexp : (1 : ℝ) - p - 1 = -p := by ring
      rwa [hexp] at h1
    have h2 : HasDerivAt (fun s => C * (p - 1) * s) (C * (p - 1)) t := by
      simpa using (hasDerivAt_id t).const_mul (C * (p - 1))
    exact h1'.add h2
  apply monotoneOn_of_deriv_nonneg (convex_Ico 0 T) hFc
  · rw [interior_Ico]
    intro t ht
    exact (hFderiv t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro t ht
    rw [(hFderiv t ht).deriv]
    have htIco : t ∈ Set.Ico 0 T := ⟨le_of_lt ht.1, ht.2⟩
    have hYt : 0 < Y t := hYpos t htIco
    have hpow_pos : 0 < (Y t) ^ (-p) := Real.rpow_pos_of_pos hYt (-p)
    have hmul_id : (Y t) ^ (-p) * (Y t) ^ p = 1 := by
      rw [← Real.rpow_add hYt, neg_add_cancel, Real.rpow_zero]
    have hstep : (Y t) ^ (-p) * Y' t ≤ C := by
      calc (Y t) ^ (-p) * Y' t
          ≤ (Y t) ^ (-p) * (C * (Y t) ^ p) :=
            mul_le_mul_of_nonneg_left (hbound t ht) hpow_pos.le
        _ = C * ((Y t) ^ (-p) * (Y t) ^ p) := by ring
        _ = C * 1 := by rw [hmul_id]
        _ = C := mul_one C
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hmul : (p - 1) * ((Y t) ^ (-p) * Y' t) ≤ (p - 1) * C :=
      mul_le_mul_of_nonneg_left hstep hp1.le
    linarith

/-- **Unconditional superlinear Osgood upper bound on `(Y t)^(1 - p)`.**  For
every `t ∈ [0, T)`, `(Y 0)^(1 - p) - C * (p - 1) * t ≤ (Y t)^(1 - p)`. -/
theorem osgood_superlinear_upper
    {Y Y' : ℝ → ℝ} {p C T : ℝ}
    (hp : 1 < p) (hT : 0 < T)
    (hYc : ContinuousOn Y (Set.Ico 0 T))
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (hYpos : ∀ t ∈ Set.Ico 0 T, 0 < Y t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ C * (Y t) ^ p) :
    ∀ t ∈ Set.Ico 0 T,
      (Y 0) ^ (1 - p) - C * (p - 1) * t ≤ (Y t) ^ (1 - p) := by
  have hmono := osgood_superlinear_monotone hp hYc hYderiv hYpos hbound
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, hT⟩
  have hle := hmono h0 ht ht.1
  dsimp only at hle
  linarith

/-- **Unconditional finite-time survival bound (`osgood_superlinear_lifespan`).**
For every `t ∈ [0, T)` strictly below the Osgood lifespan
`1 / (C * (p - 1) * (Y 0) ^ (p - 1))`, the solution satisfies
`Y t ≤ ((Y 0)^(1 - p) - C * (p - 1) * t) ^ (-1 / (p - 1))`. -/
theorem osgood_superlinear_lifespan
    {Y Y' : ℝ → ℝ} {p C T : ℝ}
    (hp : 1 < p) (hC : 0 < C) (hT : 0 < T)
    (hYc : ContinuousOn Y (Set.Ico 0 T))
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (hYpos : ∀ t ∈ Set.Ico 0 T, 0 < Y t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ C * (Y t) ^ p)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T)
    (hlife : t < 1 / (C * (p - 1) * (Y 0) ^ (p - 1))) :
    Y t ≤ ((Y 0) ^ (1 - p) - C * (p - 1) * t) ^ (-(1 : ℝ) / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h0 : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, hT⟩
  have hY0pos : 0 < Y 0 := hYpos 0 h0
  have hYtpos : 0 < Y t := hYpos t ht
  have hpow0_pos : 0 < (Y 0) ^ (p - 1) := Real.rpow_pos_of_pos hY0pos (p - 1)
  have hden_pos : 0 < C * (p - 1) * (Y 0) ^ (p - 1) :=
    mul_pos (mul_pos hC hp1) hpow0_pos
  have hinv_eq : (Y 0) ^ (1 - p) = 1 / (Y 0) ^ (p - 1) := by
    rw [show (1 : ℝ) - p = -(p - 1) by ring, Real.rpow_neg hY0pos.le, one_div]
  have hpos_lhs : 0 < (Y 0) ^ (1 - p) - C * (p - 1) * t := by
    have hmul : t * (C * (p - 1) * (Y 0) ^ (p - 1)) < 1 :=
      (lt_div_iff₀ hden_pos).mp hlife
    have hlt : C * (p - 1) * t < 1 / (Y 0) ^ (p - 1) := by
      rw [lt_div_iff₀ hpow0_pos]
      linarith
    rw [hinv_eq]
    linarith
  have hupper := osgood_superlinear_upper hp hT hYc hYderiv hYpos hbound t ht
  have hexp_nonpos : -(1 : ℝ) / (p - 1) ≤ 0 := by
    rw [neg_div]
    exact neg_nonpos.mpr (by positivity)
  have hexp_id : (1 - p) * (-(1 : ℝ) / (p - 1)) = 1 := by
    have hne : p - 1 ≠ 0 := ne_of_gt hp1
    field_simp
    ring
  calc Y t = (Y t) ^ (1 : ℝ) := (Real.rpow_one (Y t)).symm
    _ = (Y t) ^ ((1 - p) * (-(1 : ℝ) / (p - 1))) := by rw [hexp_id]
    _ = ((Y t) ^ (1 - p)) ^ (-(1 : ℝ) / (p - 1)) := Real.rpow_mul hYtpos.le _ _
    _ ≤ ((Y 0) ^ (1 - p) - C * (p - 1) * t) ^ (-(1 : ℝ) / (p - 1)) :=
        Real.rpow_le_rpow_of_nonpos hpos_lhs hupper hexp_nonpos

/-- **Inverse-power Leray blow-up inequality.**  Under `Y' ≤ C · Y^p` (`p > 1`),
if `Y` is unbounded near `T` from below, then
`(Y t) ^ (1 - p) ≤ C * (p - 1) * (T - t)` for every `t ∈ [0, T)`. -/
theorem leray_superlinear_inv_pow_le
    {Y Y' : ℝ → ℝ} {p C T : ℝ}
    (hp : 1 < p) (hC : 0 < C)
    (hYc : ContinuousOn Y (Set.Ico 0 T))
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (hYpos : ∀ t ∈ Set.Ico 0 T, 0 < Y t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ C * (Y t) ^ p)
    (hblow : ∀ t ∈ Set.Ico 0 T, ∀ M : ℝ, ∃ s ∈ Set.Ioo t T, M < Y s) :
    ∀ t ∈ Set.Ico 0 T, (Y t) ^ (1 - p) ≤ C * (p - 1) * (T - t) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hmono := osgood_superlinear_monotone hp hYc hYderiv hYpos hbound
  intro t ht
  apply le_of_forall_pos_le_add
  intro ε hε
  set M : ℝ := ε ^ (-(1 : ℝ) / (p - 1)) with hMdef
  have hMpos : 0 < M := Real.rpow_pos_of_pos hε _
  obtain ⟨s, hs, hMs⟩ := hblow t ht M
  have hsIco : s ∈ Set.Ico 0 T := ⟨le_trans ht.1 hs.1.le, hs.2⟩
  have hle := hmono ht hsIco hs.1.le
  dsimp only at hle
  have hYs_pow : (Y s) ^ (1 - p) ≤ ε := by
    have h1 : (Y s) ^ (1 - p) ≤ M ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos hMpos hMs.le (by linarith)
    have h2 : M ^ (1 - p) = ε := by
      rw [hMdef, ← Real.rpow_mul hε.le]
      have hexp : (-(1 : ℝ) / (p - 1)) * (1 - p) = 1 := by
        have hne : p - 1 ≠ 0 := ne_of_gt hp1
        field_simp
        ring
      rw [hexp, Real.rpow_one]
    exact h1.trans_eq h2
  have hst : C * (p - 1) * (s - t) ≤ C * (p - 1) * (T - t) :=
    mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)
  linarith

/-- **Unconditional Leray blow-up rate lower bound.**  If `p > 1`, `C > 0`, and
`Y > 0` on `[0, T)` satisfies `Y' t ≤ C · (Y t)^p` and blows up at `T`, then
for every `t ∈ [0, T)`,
`(C * (p - 1) * (T - t)) ^ (-(1 : ℝ) / (p - 1)) ≤ Y t`. -/
theorem leray_superlinear_blowup_rate
    {Y Y' : ℝ → ℝ} {p C T : ℝ}
    (hp : 1 < p) (hC : 0 < C)
    (hYc : ContinuousOn Y (Set.Ico 0 T))
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (hYpos : ∀ t ∈ Set.Ico 0 T, 0 < Y t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ C * (Y t) ^ p)
    (hblow : ∀ t ∈ Set.Ico 0 T, ∀ M : ℝ, ∃ s ∈ Set.Ioo t T, M < Y s) :
    ∀ t ∈ Set.Ico 0 T,
      (C * (p - 1) * (T - t)) ^ (-(1 : ℝ) / (p - 1)) ≤ Y t := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hinv := leray_superlinear_inv_pow_le hp hC hYc hYderiv hYpos hbound hblow
  intro t ht
  have hYtpos : 0 < Y t := hYpos t ht
  have hpow_pos : 0 < (Y t) ^ (1 - p) := Real.rpow_pos_of_pos hYtpos (1 - p)
  have hexp_nonpos : -(1 : ℝ) / (p - 1) ≤ 0 := by
    rw [neg_div]
    exact neg_nonpos.mpr (by positivity)
  have hexp_id : (1 - p) * (-(1 : ℝ) / (p - 1)) = 1 := by
    have hne : p - 1 ≠ 0 := ne_of_gt hp1
    field_simp
    ring
  calc (C * (p - 1) * (T - t)) ^ (-(1 : ℝ) / (p - 1))
      ≤ ((Y t) ^ (1 - p)) ^ (-(1 : ℝ) / (p - 1)) :=
        Real.rpow_le_rpow_of_nonpos hpow_pos (hinv t ht) hexp_nonpos
    _ = (Y t) ^ ((1 - p) * (-(1 : ℝ) / (p - 1))) := (Real.rpow_mul hYtpos.le _ _).symm
    _ = (Y t) ^ (1 : ℝ) := by rw [hexp_id]
    _ = Y t := Real.rpow_one (Y t)

/-- **Unconditional Leray blow-up rate lower bound (filter `Tendsto` form).**
Same exact lower bound when blow-up at `T` is given as
`Tendsto Y (𝓝[<] T) atTop`. -/
theorem leray_superlinear_blowup_rate_of_tendsto
    {Y Y' : ℝ → ℝ} {p C T : ℝ}
    (hp : 1 < p) (hC : 0 < C)
    (hYc : ContinuousOn Y (Set.Ico 0 T))
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (hYpos : ∀ t ∈ Set.Ico 0 T, 0 < Y t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ C * (Y t) ^ p)
    (htend : Tendsto Y (𝓝[<] T) atTop) :
    ∀ t ∈ Set.Ico 0 T,
      (C * (p - 1) * (T - t)) ^ (-(1 : ℝ) / (p - 1)) ≤ Y t := by
  apply leray_superlinear_blowup_rate hp hC hYc hYderiv hYpos hbound
  intro t ht M
  have hev : ∀ᶠ s in 𝓝[<] T, M < Y s ∧ s ∈ Set.Ioo t T :=
    (htend.eventually (eventually_gt_atTop M)).and (Ioo_mem_nhdsLT ht.2)
  obtain ⟨s, hMs, hs⟩ := hev.exists
  exact ⟨s, hs, hMs⟩

/-- **Riccati (`p = 2`) blow-up rate lower bound.**  If `Y > 0` on `[0, T)`
satisfies `Y' t ≤ C * (Y t)^2` (vorticity stretching / `L^∞` Riccati form) and
blows up at `T`, then `1 / (C * (T - t)) ≤ Y t` for every `t ∈ [0, T)`. -/
theorem leray_riccati_blowup_rate
    {Y Y' : ℝ → ℝ} {C T : ℝ} (hC : 0 < C)
    (hYc : ContinuousOn Y (Set.Ico 0 T))
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (hYpos : ∀ t ∈ Set.Ico 0 T, 0 < Y t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ C * (Y t) ^ (2 : ℕ))
    (hblow : ∀ t ∈ Set.Ico 0 T, ∀ M : ℝ, ∃ s ∈ Set.Ioo t T, M < Y s) :
    ∀ t ∈ Set.Ico 0 T, 1 / (C * (T - t)) ≤ Y t := by
  have hbound' : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ C * (Y t) ^ (2 : ℝ) := by
    intro t ht
    simpa [Real.rpow_two] using hbound t ht
  have hinv := leray_superlinear_inv_pow_le (p := 2) (by norm_num) hC
    hYc hYderiv hYpos hbound' hblow
  intro t ht
  have hYtpos : 0 < Y t := hYpos t ht
  have hden_pos : 0 < C * (T - t) := mul_pos hC (sub_pos.mpr ht.2)
  have hle : (Y t)⁻¹ ≤ C * (T - t) := by
    have h1 := hinv t ht
    have hpow : (Y t) ^ ((1 : ℝ) - 2) = (Y t)⁻¹ := by
      norm_num
      exact Real.rpow_neg_one (Y t)
    rw [hpow] at h1
    linarith
  rw [div_le_iff₀ hden_pos]
  have := mul_le_mul_of_nonneg_left hle hYtpos.le
  rw [mul_inv_cancel₀ (ne_of_gt hYtpos)] at this
  linarith

/-- **3D Navier–Stokes `H¹` enstrophy (`p = 3`) blow-up rate lower bound
(Leray 1934).**  If `Y > 0` on `[0, T)` satisfies `Y' t ≤ C * (Y t)^3` and
blows up at `T`, then `1 / Real.sqrt (2 * C * (T - t)) ≤ Y t` for every
`t ∈ [0, T)`. -/
theorem leray_enstrophy_blowup_rate
    {Y Y' : ℝ → ℝ} {C T : ℝ} (hC : 0 < C)
    (hYc : ContinuousOn Y (Set.Ico 0 T))
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (hYpos : ∀ t ∈ Set.Ico 0 T, 0 < Y t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ C * (Y t) ^ (3 : ℕ))
    (hblow : ∀ t ∈ Set.Ico 0 T, ∀ M : ℝ, ∃ s ∈ Set.Ioo t T, M < Y s) :
    ∀ t ∈ Set.Ico 0 T, 1 / Real.sqrt (2 * C * (T - t)) ≤ Y t := by
  have hbound' : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ C * (Y t) ^ (3 : ℝ) := by
    intro t ht
    have h3 : (Y t) ^ (3 : ℝ) = (Y t) ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Y t) 3
    rw [h3]
    exact hbound t ht
  have hinv := leray_superlinear_inv_pow_le (p := 3) (by norm_num) hC
    hYc hYderiv hYpos hbound' hblow
  intro t ht
  have hYtpos : 0 < Y t := hYpos t ht
  have hApos : 0 < 2 * C * (T - t) := mul_pos (mul_pos (by norm_num) hC) (sub_pos.mpr ht.2)
  have hle : ((Y t) ^ (2 : ℕ))⁻¹ ≤ 2 * C * (T - t) := by
    have h1 := hinv t ht
    have hpow : (Y t) ^ ((1 : ℝ) - 3) = ((Y t) ^ (2 : ℕ))⁻¹ := by
      rw [show (1 : ℝ) - 3 = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hYtpos.le, Real.rpow_natCast]
    rw [hpow] at h1
    linarith
  have hsq : 1 / (2 * C * (T - t)) ≤ (Y t) ^ (2 : ℕ) := by
    rw [div_le_iff₀ hApos]
    have hsq_pos : 0 < (Y t) ^ (2 : ℕ) := pow_pos hYtpos 2
    have := mul_le_mul_of_nonneg_left hle hsq_pos.le
    rw [mul_inv_cancel₀ (ne_of_gt hsq_pos)] at this
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hYtpos.le] at hsqrt
  exact hsqrt

/-- **Exact Leray `(T - t)^(-1/4)` blow-up rate for the `H¹` seminorm
`√(Y t)`** under the 3D enstrophy inequality `Y' t ≤ C * (Y t)^3`. -/
theorem leray_h1_seminorm_blowup_rate
    {Y Y' : ℝ → ℝ} {C T : ℝ} (hC : 0 < C)
    (hYc : ContinuousOn Y (Set.Ico 0 T))
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (hYpos : ∀ t ∈ Set.Ico 0 T, 0 < Y t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ C * (Y t) ^ (3 : ℕ))
    (hblow : ∀ t ∈ Set.Ico 0 T, ∀ M : ℝ, ∃ s ∈ Set.Ioo t T, M < Y s) :
    ∀ t ∈ Set.Ico 0 T,
      (2 * C * (T - t)) ^ (-(1 / 4 : ℝ)) ≤ Real.sqrt (Y t) := by
  have henst := leray_enstrophy_blowup_rate hC hYc hYderiv hYpos hbound hblow
  intro t ht
  have hYtpos : 0 < Y t := hYpos t ht
  have hApos : 0 < 2 * C * (T - t) := mul_pos (mul_pos (by norm_num) hC) (sub_pos.mpr ht.2)
  set A : ℝ := 2 * C * (T - t) with hAdef
  have hpow_sq : (A ^ (-(1 / 4 : ℝ))) ^ (2 : ℕ) = 1 / Real.sqrt A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hApos.le]
    rw [show (-(1 / 4 : ℝ)) * ((2 : ℕ) : ℝ) = -(1 / 2 : ℝ) by norm_num]
    rw [Real.rpow_neg hApos.le, ← Real.sqrt_eq_rpow, one_div]
  have hsq : (A ^ (-(1 / 4 : ℝ))) ^ (2 : ℕ) ≤ (Real.sqrt (Y t)) ^ (2 : ℕ) := by
    rw [hpow_sq, Real.sq_sqrt hYtpos.le]
    exact henst t ht
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (Real.rpow_nonneg hApos.le _), Real.sqrt_sq (Real.sqrt_nonneg _)] at hsqrt
  exact hsqrt

/-!
## Part 2: BKM Critical Scaling Sharpness & Sub-Critical / Iterated-Log Exclusion
-/

/-- Helper: if two functions continuous on `[0, T)` (`T > 0`) satisfy `f ≤ g`
on `(0, T)`, then `f ≤ g` on all of `[0, T)`. -/
theorem le_on_Ico_of_le_on_Ioo
    {f g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Set.Ico 0 T)) (hg : ContinuousOn g (Set.Ico 0 T))
    (h : ∀ s ∈ Set.Ioo 0 T, f s ≤ g s) :
    ∀ s ∈ Set.Ico 0 T, f s ≤ g s := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hspos
  · have hsub : Set.Ioo 0 T ⊆ Set.Ico 0 T := fun x hx => ⟨hx.1.le, hx.2⟩
    have hne : (𝓝[Set.Ioo (0 : ℝ) T] 0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (ne_of_lt hT)]
      exact ⟨le_rfl, hT.le⟩
    have hf0 : Tendsto f (𝓝[Set.Ioo (0 : ℝ) T] 0) (𝓝 (f 0)) :=
      (hf 0 ⟨le_rfl, hT⟩).mono_left (nhdsWithin_mono 0 hsub)
    have hg0 : Tendsto g (𝓝[Set.Ioo (0 : ℝ) T] 0) (𝓝 (g 0)) :=
      (hg 0 ⟨le_rfl, hT⟩).mono_left (nhdsWithin_mono 0 hsub)
    exact le_of_tendsto_of_tendsto hf0 hg0 (eventually_nhdsWithin_of_forall h)
  · exact h s ⟨hspos, hs.2⟩

/-- **Sub-critical power integral bound.**  If `T > 0`, `K ≥ 0`, `α < 1`, and
`g` is continuous on `[0, T)` with `g s ≤ K / (T - s)^α` on `[0, T)`, then
`∫ s in 0..t, g s ≤ K * T ^ (1 - α) / (1 - α)` uniformly for all `t ∈ [0, T)`. -/
theorem subcritical_power_integral_le
    {g : ℝ → ℝ} {T K α : ℝ} (_hT : 0 < T) (hK : 0 ≤ K) (hα : α < 1)
    (hgc : ContinuousOn g (Set.Ico 0 T))
    (hbound : ∀ s ∈ Set.Ico 0 T, g s ≤ K / (T - s) ^ α) :
    ∀ t ∈ Set.Ico 0 T,
      (∫ s in (0 : ℝ)..t, g s) ≤ K * T ^ (1 - α) / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  intro t ht
  have hIcc_sub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hgc_t : ContinuousOn g (Set.Icc 0 t) := hgc.mono hIcc_sub
  have hrhs_cont : ContinuousOn (fun s => K / (T - s) ^ α) (Set.Icc 0 t) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine (continuousOn_const.sub continuousOn_id).rpow_const fun s hs => ?_
      exact Or.inl (ne_of_gt (sub_pos.mpr (hIcc_sub hs).2))
    · intro s hs
      exact ne_of_gt (Real.rpow_pos_of_pos (sub_pos.mpr (hIcc_sub hs).2) α)
  have hg_int : IntervalIntegrable g volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le ht.1]
  have hrhs_int : IntervalIntegrable (fun s => K / (T - s) ^ α) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le ht.1]
  have hmono : (∫ s in (0 : ℝ)..t, g s) ≤ ∫ s in (0 : ℝ)..t, K / (T - s) ^ α :=
    intervalIntegral.integral_mono_on ht.1 hg_int hrhs_int fun s hs => hbound s (hIcc_sub hs)
  -- Exact antiderivative of `s ↦ K / (T - s)^α` on `[0, t]`
  set F : ℝ → ℝ := fun s => -(K * (T - s) ^ (1 - α)) / (1 - α) with hFdef
  have hFderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (K / (T - s) ^ α) s := by
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    have hTs : 0 < T - s := sub_pos.mpr (hIcc_sub hs).2
    have hsub : HasDerivAt (fun x : ℝ => T - x) (-1) s := (hasDerivAt_id' s).const_sub T
    have hpow : HasDerivAt (fun x => (T - x) ^ (1 - α))
        ((1 - α) * (T - s) ^ (1 - α - 1) * (-1)) s := by
      convert hsub.rpow_const (p := 1 - α) (Or.inl (ne_of_gt hTs)) using 1
      ring
    have hscaled : HasDerivAt F
        (-(K * ((1 - α) * (T - s) ^ (1 - α - 1) * (-1))) / (1 - α)) s := by
      simpa [hFdef] using ((hpow.const_mul K).neg).div_const (1 - α)
    convert hscaled using 1
    have hexp : (T - s) ^ (1 - α - 1) = ((T - s) ^ α)⁻¹ := by
      rw [show (1 : ℝ) - α - 1 = -α by ring, Real.rpow_neg hTs.le]
    have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α
    have hpow_ne : (T - s) ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hTs α)
    rw [hexp]
    field_simp
  have heval : (∫ s in (0 : ℝ)..t, K / (T - s) ^ α) = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hrhs_int
  have hTt_nn : 0 ≤ K * (T - t) ^ (1 - α) / (1 - α) :=
    div_nonneg (mul_nonneg hK (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)) h1α.le
  calc (∫ s in (0 : ℝ)..t, g s)
      ≤ ∫ s in (0 : ℝ)..t, K / (T - s) ^ α := hmono
    _ = F t - F 0 := heval
    _ = K * T ^ (1 - α) / (1 - α) - K * (T - t) ^ (1 - α) / (1 - α) := by
        simp only [hFdef, sub_zero]
        ring
    _ ≤ K * T ^ (1 - α) / (1 - α) := by linarith

/-- Sub-critical power majorant discharges `BKMControl`'s finite vorticity
integral hypothesis directly. -/
def bkmControl_of_subcritical_power
    {u : VelocityEvolution} {T K α : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hα : α < 1)
    (control controlDeriv rate : ℝ → ℝ)
    (rate_continuousOn : ContinuousOn rate (Set.Ico 0 T))
    (control_continuousOn : ContinuousOn control (Set.Ico 0 T))
    (control_hasDerivAt : ∀ t ∈ Set.Ioo 0 T, HasDerivAt control (controlDeriv t) t)
    (control_pos : ∀ t ∈ Set.Ico 0 T, 0 < control t)
    (gronwall_inequality : ∀ t ∈ Set.Ioo 0 T, controlDeriv t ≤ rate t * control t)
    (velocity_differentiable : ∀ t ∈ Set.Ico 0 T, ∀ x : Space, DifferentiableAt ℝ (u t) x)
    (incompressible : ∀ t ∈ Set.Ico 0 T, ∀ x : Space, staticDivergence (u t) x = 0)
    (rate_dominates_vorticity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      officialEuclideanNorm (vorticity u t x) ≤ rate t)
    (control_dominates_velocity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space, ‖u t x‖ ≤ control t)
    (hsub : ∀ s ∈ Set.Ico 0 T, rate s ≤ K / (T - s) ^ α) :
    BKMControl u T where
  control := control
  controlDeriv := controlDeriv
  rate := rate
  rate_continuousOn := rate_continuousOn
  control_continuousOn := control_continuousOn
  control_hasDerivAt := control_hasDerivAt
  control_pos := control_pos
  gronwall_inequality := gronwall_inequality
  velocity_differentiable := velocity_differentiable
  incompressible := incompressible
  rate_dominates_vorticity := rate_dominates_vorticity
  control_dominates_velocity := control_dominates_velocity
  finite_vorticity_integral :=
    ⟨K * T ^ (1 - α) / (1 - α),
      subcritical_power_integral_le hT hK hα rate_continuousOn hsub⟩

/-- Sub-critical power majorant discharges `LogBKMControl`'s finite vorticity
integral hypothesis directly. -/
def logBkmControl_of_subcritical_power
    {u : VelocityEvolution} {T K α : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hα : α < 1)
    (control controlDeriv rate : ℝ → ℝ)
    (rate_continuousOn : ContinuousOn rate (Set.Ico 0 T))
    (control_continuousOn : ContinuousOn control (Set.Ico 0 T))
    (control_hasDerivAt : ∀ t ∈ Set.Ioo 0 T, HasDerivAt control (controlDeriv t) t)
    (control_ge_one : ∀ t ∈ Set.Ico 0 T, 1 ≤ control t)
    (loglinear_inequality : ∀ t ∈ Set.Ioo 0 T,
      controlDeriv t ≤ rate t * (control t * (1 + Real.log (control t))))
    (velocity_differentiable : ∀ t ∈ Set.Ico 0 T, ∀ x : Space, DifferentiableAt ℝ (u t) x)
    (incompressible : ∀ t ∈ Set.Ico 0 T, ∀ x : Space, staticDivergence (u t) x = 0)
    (rate_dominates_vorticity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      officialEuclideanNorm (vorticity u t x) ≤ rate t)
    (control_dominates_velocity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space, ‖u t x‖ ≤ control t)
    (hsub : ∀ s ∈ Set.Ico 0 T, rate s ≤ K / (T - s) ^ α) :
    LogBKMControl u T where
  control := control
  controlDeriv := controlDeriv
  rate := rate
  rate_continuousOn := rate_continuousOn
  control_continuousOn := control_continuousOn
  control_hasDerivAt := control_hasDerivAt
  control_ge_one := control_ge_one
  loglinear_inequality := loglinear_inequality
  velocity_differentiable := velocity_differentiable
  incompressible := incompressible
  rate_dominates_vorticity := rate_dominates_vorticity
  control_dominates_velocity := control_dominates_velocity
  finite_vorticity_integral :=
    ⟨K * T ^ (1 - α) / (1 - α),
      subcritical_power_integral_le hT hK hα rate_continuousOn hsub⟩

/-- **BKM sub-critical power exclusion.**  Any vorticity rate bounded by
`K / (T - s)^α` (`α < 1`) produces a `BKMControl` and therefore forbids
`PointEvaluationBreakdownWitness`. -/
theorem bkm_excludes_subcritical_power_blowup
    {ν T K α : ℝ} {f : ForceField} {u₀ : VelocityField}
    {GlobalSolution : VelocityEvolution → PressureEvolution → Prop}
    (w : PointEvaluationBreakdownWitness ν f u₀ T GlobalSolution)
    (hK : 0 ≤ K) (hα : α < 1)
    (control controlDeriv rate : ℝ → ℝ)
    (rate_continuousOn : ContinuousOn rate (Set.Ico 0 T))
    (control_continuousOn : ContinuousOn control (Set.Ico 0 T))
    (control_hasDerivAt : ∀ t ∈ Set.Ioo 0 T, HasDerivAt control (controlDeriv t) t)
    (control_pos : ∀ t ∈ Set.Ico 0 T, 0 < control t)
    (gronwall_inequality : ∀ t ∈ Set.Ioo 0 T, controlDeriv t ≤ rate t * control t)
    (velocity_differentiable :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, DifferentiableAt ℝ (w.localSolution.velocity t) x)
    (incompressible :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, staticDivergence (w.localSolution.velocity t) x = 0)
    (rate_dominates_vorticity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      officialEuclideanNorm (vorticity w.localSolution.velocity t x) ≤ rate t)
    (control_dominates_velocity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      ‖w.localSolution.velocity t x‖ ≤ control t)
    (hsub : ∀ s ∈ Set.Ico 0 T, rate s ≤ K / (T - s) ^ α) :
    False :=
  (bkmControl_of_subcritical_power w.localSolution.terminalTime_pos hK hα
    control controlDeriv rate rate_continuousOn control_continuousOn
    control_hasDerivAt control_pos gronwall_inequality velocity_differentiable
    incompressible rate_dominates_vorticity control_dominates_velocity hsub).excludes_pointEvaluationBreakdown w

/-- **Log-BKM sub-critical power exclusion.**  Same exclusion for the weaker
(Navier–Stokes-physical) log-linear BKM differential inequality. -/
theorem logBkm_excludes_subcritical_power_blowup
    {ν T K α : ℝ} {f : ForceField} {u₀ : VelocityField}
    {GlobalSolution : VelocityEvolution → PressureEvolution → Prop}
    (w : PointEvaluationBreakdownWitness ν f u₀ T GlobalSolution)
    (hK : 0 ≤ K) (hα : α < 1)
    (control controlDeriv rate : ℝ → ℝ)
    (rate_continuousOn : ContinuousOn rate (Set.Ico 0 T))
    (control_continuousOn : ContinuousOn control (Set.Ico 0 T))
    (control_hasDerivAt : ∀ t ∈ Set.Ioo 0 T, HasDerivAt control (controlDeriv t) t)
    (control_ge_one : ∀ t ∈ Set.Ico 0 T, 1 ≤ control t)
    (loglinear_inequality : ∀ t ∈ Set.Ioo 0 T,
      controlDeriv t ≤ rate t * (control t * (1 + Real.log (control t))))
    (velocity_differentiable :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, DifferentiableAt ℝ (w.localSolution.velocity t) x)
    (incompressible :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, staticDivergence (w.localSolution.velocity t) x = 0)
    (rate_dominates_vorticity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      officialEuclideanNorm (vorticity w.localSolution.velocity t x) ≤ rate t)
    (control_dominates_velocity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      ‖w.localSolution.velocity t x‖ ≤ control t)
    (hsub : ∀ s ∈ Set.Ico 0 T, rate s ≤ K / (T - s) ^ α) :
    False :=
  (logBkmControl_of_subcritical_power w.localSolution.terminalTime_pos hK hα
    control controlDeriv rate rate_continuousOn control_continuousOn
    control_hasDerivAt control_ge_one loglinear_inequality velocity_differentiable
    incompressible rate_dominates_vorticity control_dominates_velocity hsub).excludes_pointEvaluationBreakdown w

/-- **Critical scaling necessity at breakdown (BKM form).**  At any
`PointEvaluationBreakdownWitness`, the vorticity rate must violate every
sub-critical power bound at some interior time `t ∈ (0, T)`. -/
theorem bkm_breakdown_violates_subcritical_power
    {ν T : ℝ} {f : ForceField} {u₀ : VelocityField}
    {GlobalSolution : VelocityEvolution → PressureEvolution → Prop}
    (w : PointEvaluationBreakdownWitness ν f u₀ T GlobalSolution)
    (control controlDeriv rate : ℝ → ℝ)
    (rate_continuousOn : ContinuousOn rate (Set.Ico 0 T))
    (control_continuousOn : ContinuousOn control (Set.Ico 0 T))
    (control_hasDerivAt : ∀ t ∈ Set.Ioo 0 T, HasDerivAt control (controlDeriv t) t)
    (control_pos : ∀ t ∈ Set.Ico 0 T, 0 < control t)
    (gronwall_inequality : ∀ t ∈ Set.Ioo 0 T, controlDeriv t ≤ rate t * control t)
    (velocity_differentiable :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, DifferentiableAt ℝ (w.localSolution.velocity t) x)
    (incompressible :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, staticDivergence (w.localSolution.velocity t) x = 0)
    (rate_dominates_vorticity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      officialEuclideanNorm (vorticity w.localSolution.velocity t x) ≤ rate t)
    (control_dominates_velocity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      ‖w.localSolution.velocity t x‖ ≤ control t) :
    ∀ K : ℝ, 0 < K → ∀ α : ℝ, α < 1 →
      ∃ t ∈ Set.Ioo 0 T, K / (T - t) ^ α < rate t := by
  intro K hK α hα
  by_contra h
  push Not at h
  have hrhs_cont : ContinuousOn (fun s => K / (T - s) ^ α) (Set.Ico 0 T) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine (continuousOn_const.sub continuousOn_id).rpow_const fun s hs =>
        Or.inl (ne_of_gt (sub_pos.mpr hs.2))
    · intro s hs
      exact ne_of_gt (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) α)
  have hIco := le_on_Ico_of_le_on_Ioo w.localSolution.terminalTime_pos
    rate_continuousOn hrhs_cont h
  exact bkm_excludes_subcritical_power_blowup w hK.le hα control controlDeriv rate
    rate_continuousOn control_continuousOn control_hasDerivAt control_pos
    gronwall_inequality velocity_differentiable incompressible
    rate_dominates_vorticity control_dominates_velocity hIco

/-- **Critical scaling necessity at breakdown (Log-BKM form).**  At any
`PointEvaluationBreakdownWitness`, the vorticity rate of a log-linear BKM
control must violate every sub-critical power bound at some `t ∈ (0, T)`. -/
theorem logBkm_breakdown_violates_subcritical_power
    {ν T : ℝ} {f : ForceField} {u₀ : VelocityField}
    {GlobalSolution : VelocityEvolution → PressureEvolution → Prop}
    (w : PointEvaluationBreakdownWitness ν f u₀ T GlobalSolution)
    (control controlDeriv rate : ℝ → ℝ)
    (rate_continuousOn : ContinuousOn rate (Set.Ico 0 T))
    (control_continuousOn : ContinuousOn control (Set.Ico 0 T))
    (control_hasDerivAt : ∀ t ∈ Set.Ioo 0 T, HasDerivAt control (controlDeriv t) t)
    (control_ge_one : ∀ t ∈ Set.Ico 0 T, 1 ≤ control t)
    (loglinear_inequality : ∀ t ∈ Set.Ioo 0 T,
      controlDeriv t ≤ rate t * (control t * (1 + Real.log (control t))))
    (velocity_differentiable :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, DifferentiableAt ℝ (w.localSolution.velocity t) x)
    (incompressible :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, staticDivergence (w.localSolution.velocity t) x = 0)
    (rate_dominates_vorticity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      officialEuclideanNorm (vorticity w.localSolution.velocity t x) ≤ rate t)
    (control_dominates_velocity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      ‖w.localSolution.velocity t x‖ ≤ control t) :
    ∀ K : ℝ, 0 < K → ∀ α : ℝ, α < 1 →
      ∃ t ∈ Set.Ioo 0 T, K / (T - t) ^ α < rate t := by
  intro K hK α hα
  by_contra h
  push Not at h
  have hrhs_cont : ContinuousOn (fun s => K / (T - s) ^ α) (Set.Ico 0 T) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine (continuousOn_const.sub continuousOn_id).rpow_const fun s hs =>
        Or.inl (ne_of_gt (sub_pos.mpr hs.2))
    · intro s hs
      exact ne_of_gt (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) α)
  have hIco := le_on_Ico_of_le_on_Ioo w.localSolution.terminalTime_pos
    rate_continuousOn hrhs_cont h
  exact logBkm_excludes_subcritical_power_blowup w hK.le hα control controlDeriv rate
    rate_continuousOn control_continuousOn control_hasDerivAt control_ge_one
    loglinear_inequality velocity_differentiable incompressible
    rate_dominates_vorticity control_dominates_velocity hIco

/-- Helper: on `[0, T)` (`T > 0`), `log (e * T / (T - s)) ≥ 1`. -/
theorem one_le_log_exp_mul_div {T s : ℝ} (hs : s ∈ Set.Ico 0 T) :
    1 ≤ Real.log (Real.exp 1 * T / (T - s)) := by
  have hTs : 0 < T - s := sub_pos.mpr hs.2
  have hge : Real.exp 1 ≤ Real.exp 1 * T / (T - s) := by
    rw [le_div_iff₀ hTs]
    have hle : T - s ≤ T := by linarith [hs.1]
    have hexp : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 * T / (T - s)) :=
        Real.log_le_log (Real.exp_pos 1) hge

/-- **Sharper iterated-log Osgood integral bound.**  If `T > 0`, `K ≥ 0`,
`δ > 0`, and `g` is continuous on `[0, T)` with
`g s ≤ K / ((T - s) * (Real.log (Real.exp 1 * T / (T - s))) ^ (1 + δ))`,
then `∫ s in 0..t, g s ≤ K / δ` uniformly for all `t ∈ [0, T)`. -/
theorem iterated_log_integral_le
    {g : ℝ → ℝ} {T K δ : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hgc : ContinuousOn g (Set.Ico 0 T))
    (hbound : ∀ s ∈ Set.Ico 0 T,
      g s ≤ K / ((T - s) * (Real.log (Real.exp 1 * T / (T - s))) ^ (1 + δ))) :
    ∀ t ∈ Set.Ico 0 T, (∫ s in (0 : ℝ)..t, g s) ≤ K / δ := by
  set u : ℝ → ℝ := fun s => Real.log (Real.exp 1 * T / (T - s)) with hudef
  set rhs : ℝ → ℝ := fun s => K / ((T - s) * (u s) ^ (1 + δ)) with hrhsdef
  have hu_ge1 : ∀ s ∈ Set.Ico 0 T, 1 ≤ u s := fun s hs => one_le_log_exp_mul_div hs
  have hu_pos : ∀ s ∈ Set.Ico 0 T, 0 < u s := fun s hs => lt_of_lt_of_le one_pos (hu_ge1 s hs)
  have hu_cont : ContinuousOn u (Set.Ico 0 T) := by
    refine Real.continuousOn_log.comp ?_ ?_
    · refine ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id) ?_
      intro s hs
      exact ne_of_gt (sub_pos.mpr hs.2)
    · intro s hs
      exact ne_of_gt (div_pos (mul_pos (Real.exp_pos 1) hT) (sub_pos.mpr hs.2))
  have hrhs_cont : ContinuousOn rhs (Set.Ico 0 T) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine (continuousOn_const.sub continuousOn_id).mul ?_
      exact hu_cont.rpow_const fun s hs => Or.inl (ne_of_gt (hu_pos s hs))
    · intro s hs
      exact mul_ne_zero (ne_of_gt (sub_pos.mpr hs.2))
        (ne_of_gt (Real.rpow_pos_of_pos (hu_pos s hs) (1 + δ)))
  intro t ht
  have hIcc_sub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hg_int : IntervalIntegrable g volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht.1]
    exact hgc.mono hIcc_sub
  have hrhs_int : IntervalIntegrable rhs volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht.1]
    exact hrhs_cont.mono hIcc_sub
  have hmono : (∫ s in (0 : ℝ)..t, g s) ≤ ∫ s in (0 : ℝ)..t, rhs s :=
    intervalIntegral.integral_mono_on ht.1 hg_int hrhs_int fun s hs => hbound s (hIcc_sub hs)
  set G : ℝ → ℝ := fun s => -(K * (u s) ^ (-δ)) / δ with hGdef
  have hGderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt G (rhs s) s := by
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    have hsIco : s ∈ Set.Ico 0 T := hIcc_sub hs
    have hTs : 0 < T - s := sub_pos.mpr hsIco.2
    have hus : 0 < u s := hu_pos s hsIco
    have hsub : HasDerivAt (fun x : ℝ => T - x) (-1) s := (hasDerivAt_id' s).const_sub T
    have hinv : HasDerivAt (fun x => (T - x)⁻¹) (-(-1) / (T - s) ^ 2) s :=
      hsub.inv (ne_of_gt hTs)
    have hq : HasDerivAt (fun x => Real.exp 1 * T / (T - x))
        ((Real.exp 1 * T) * (-(-1) / (T - s) ^ 2)) s := by
      simpa [div_eq_mul_inv] using hinv.const_mul (Real.exp 1 * T)
    have hq_pos : 0 < Real.exp 1 * T / (T - s) :=
      div_pos (mul_pos (Real.exp_pos 1) hT) hTs
    have hu_deriv : HasDerivAt u (1 / (T - s)) s := by
      convert hq.log (ne_of_gt hq_pos) using 1
      have hTs_ne : T - s ≠ 0 := ne_of_gt hTs
      have hT_ne : T ≠ 0 := ne_of_gt hT
      have he_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
      field_simp
    have hpow : HasDerivAt (fun x => (u x) ^ (-δ))
        ((-δ) * (u s) ^ (-δ - 1) * (1 / (T - s))) s := by
      convert hu_deriv.rpow_const (p := -δ) (Or.inl (ne_of_gt hus)) using 1
      ring
    have hscaled : HasDerivAt G
        (-(K * ((-δ) * (u s) ^ (-δ - 1) * (1 / (T - s)))) / δ) s := by
      simpa [hGdef] using ((hpow.const_mul K).neg).div_const δ
    convert hscaled using 1
    have hexp : (u s) ^ (-δ - 1) = ((u s) ^ (1 + δ))⁻¹ := by
      rw [show -δ - 1 = -(1 + δ) by ring, Real.rpow_neg hus.le]
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ
    have hTs_ne : T - s ≠ 0 := ne_of_gt hTs
    have hup_ne : (u s) ^ (1 + δ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hus (1 + δ))
    simp only [hrhsdef]
    rw [hexp]
    field_simp
  have heval : (∫ s in (0 : ℝ)..t, rhs s) = G t - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hGderiv hrhs_int
  have hu0 : u 0 = 1 := by
    simp only [hudef, sub_zero]
    rw [mul_div_cancel_right₀ _ (ne_of_gt hT), Real.log_exp]
  have hG0 : G 0 = -(K / δ) := by
    simp only [hGdef, hu0, Real.one_rpow, mul_one, neg_div]
  have hGt_nonpos : G t ≤ 0 := by
    simp only [hGdef]
    have hnn : 0 ≤ K * (u t) ^ (-δ) := mul_nonneg hK (Real.rpow_nonneg (hu_pos t ht).le _)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnn) hδ.le
  calc (∫ s in (0 : ℝ)..t, g s)
      ≤ ∫ s in (0 : ℝ)..t, rhs s := hmono
    _ = G t - G 0 := heval
    _ = G t + K / δ := by rw [hG0]; ring
    _ ≤ K / δ := by linarith

/-- **BKM iterated-log Osgood blow-up exclusion.**  A rate bounded by
`K / ((T - s) * (log (e * T / (T - s)))^(1 + δ))` (`δ > 0`) still has integral
uniformly bounded by `K / δ`, hence forbids `PointEvaluationBreakdownWitness`. -/
theorem bkm_excludes_iterated_log_blowup
    {ν T K δ : ℝ} {f : ForceField} {u₀ : VelocityField}
    {GlobalSolution : VelocityEvolution → PressureEvolution → Prop}
    (w : PointEvaluationBreakdownWitness ν f u₀ T GlobalSolution)
    (hK : 0 ≤ K) (hδ : 0 < δ)
    (control controlDeriv rate : ℝ → ℝ)
    (rate_continuousOn : ContinuousOn rate (Set.Ico 0 T))
    (control_continuousOn : ContinuousOn control (Set.Ico 0 T))
    (control_hasDerivAt : ∀ t ∈ Set.Ioo 0 T, HasDerivAt control (controlDeriv t) t)
    (control_pos : ∀ t ∈ Set.Ico 0 T, 0 < control t)
    (gronwall_inequality : ∀ t ∈ Set.Ioo 0 T, controlDeriv t ≤ rate t * control t)
    (velocity_differentiable :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, DifferentiableAt ℝ (w.localSolution.velocity t) x)
    (incompressible :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, staticDivergence (w.localSolution.velocity t) x = 0)
    (rate_dominates_vorticity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      officialEuclideanNorm (vorticity w.localSolution.velocity t x) ≤ rate t)
    (control_dominates_velocity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      ‖w.localSolution.velocity t x‖ ≤ control t)
    (hlog : ∀ s ∈ Set.Ico 0 T,
      rate s ≤ K / ((T - s) * (Real.log (Real.exp 1 * T / (T - s))) ^ (1 + δ))) :
    False := by
  let c : BKMControl w.localSolution.velocity T :=
    { control := control
      controlDeriv := controlDeriv
      rate := rate
      rate_continuousOn := rate_continuousOn
      control_continuousOn := control_continuousOn
      control_hasDerivAt := control_hasDerivAt
      control_pos := control_pos
      gronwall_inequality := gronwall_inequality
      velocity_differentiable := velocity_differentiable
      incompressible := incompressible
      rate_dominates_vorticity := rate_dominates_vorticity
      control_dominates_velocity := control_dominates_velocity
      finite_vorticity_integral :=
        ⟨K / δ, iterated_log_integral_le w.localSolution.terminalTime_pos
          hK hδ rate_continuousOn hlog⟩ }
  exact c.excludes_pointEvaluationBreakdown w

/-- **Log-BKM iterated-log Osgood blow-up exclusion.**  Same iterated-log
exclusion for the log-linear BKM control structure `LogBKMControl`. -/
theorem logBkm_excludes_iterated_log_blowup
    {ν T K δ : ℝ} {f : ForceField} {u₀ : VelocityField}
    {GlobalSolution : VelocityEvolution → PressureEvolution → Prop}
    (w : PointEvaluationBreakdownWitness ν f u₀ T GlobalSolution)
    (hK : 0 ≤ K) (hδ : 0 < δ)
    (control controlDeriv rate : ℝ → ℝ)
    (rate_continuousOn : ContinuousOn rate (Set.Ico 0 T))
    (control_continuousOn : ContinuousOn control (Set.Ico 0 T))
    (control_hasDerivAt : ∀ t ∈ Set.Ioo 0 T, HasDerivAt control (controlDeriv t) t)
    (control_ge_one : ∀ t ∈ Set.Ico 0 T, 1 ≤ control t)
    (loglinear_inequality : ∀ t ∈ Set.Ioo 0 T,
      controlDeriv t ≤ rate t * (control t * (1 + Real.log (control t))))
    (velocity_differentiable :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, DifferentiableAt ℝ (w.localSolution.velocity t) x)
    (incompressible :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, staticDivergence (w.localSolution.velocity t) x = 0)
    (rate_dominates_vorticity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      officialEuclideanNorm (vorticity w.localSolution.velocity t x) ≤ rate t)
    (control_dominates_velocity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      ‖w.localSolution.velocity t x‖ ≤ control t)
    (hlog : ∀ s ∈ Set.Ico 0 T,
      rate s ≤ K / ((T - s) * (Real.log (Real.exp 1 * T / (T - s))) ^ (1 + δ))) :
    False := by
  let c : LogBKMControl w.localSolution.velocity T :=
    { control := control
      controlDeriv := controlDeriv
      rate := rate
      rate_continuousOn := rate_continuousOn
      control_continuousOn := control_continuousOn
      control_hasDerivAt := control_hasDerivAt
      control_ge_one := control_ge_one
      loglinear_inequality := loglinear_inequality
      velocity_differentiable := velocity_differentiable
      incompressible := incompressible
      rate_dominates_vorticity := rate_dominates_vorticity
      control_dominates_velocity := control_dominates_velocity
      finite_vorticity_integral :=
        ⟨K / δ, iterated_log_integral_le w.localSolution.terminalTime_pos
          hK hδ rate_continuousOn hlog⟩ }
  exact c.excludes_pointEvaluationBreakdown w

/-- **Iterated-log threshold necessity at breakdown (BKM form).**  At any
`PointEvaluationBreakdownWitness`, for every `K > 0` and `δ > 0`, the rate must
strictly exceed `K / ((T - t) * (log (e * T / (T - t)))^(1 + δ))` at some
`t ∈ (0, T)`. -/
theorem bkm_breakdown_violates_iterated_log
    {ν T : ℝ} {f : ForceField} {u₀ : VelocityField}
    {GlobalSolution : VelocityEvolution → PressureEvolution → Prop}
    (w : PointEvaluationBreakdownWitness ν f u₀ T GlobalSolution)
    (control controlDeriv rate : ℝ → ℝ)
    (rate_continuousOn : ContinuousOn rate (Set.Ico 0 T))
    (control_continuousOn : ContinuousOn control (Set.Ico 0 T))
    (control_hasDerivAt : ∀ t ∈ Set.Ioo 0 T, HasDerivAt control (controlDeriv t) t)
    (control_pos : ∀ t ∈ Set.Ico 0 T, 0 < control t)
    (gronwall_inequality : ∀ t ∈ Set.Ioo 0 T, controlDeriv t ≤ rate t * control t)
    (velocity_differentiable :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, DifferentiableAt ℝ (w.localSolution.velocity t) x)
    (incompressible :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, staticDivergence (w.localSolution.velocity t) x = 0)
    (rate_dominates_vorticity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      officialEuclideanNorm (vorticity w.localSolution.velocity t x) ≤ rate t)
    (control_dominates_velocity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      ‖w.localSolution.velocity t x‖ ≤ control t) :
    ∀ K : ℝ, 0 < K → ∀ δ : ℝ, 0 < δ →
      ∃ t ∈ Set.Ioo 0 T,
        K / ((T - t) * (Real.log (Real.exp 1 * T / (T - t))) ^ (1 + δ)) < rate t := by
  intro K hK δ hδ
  by_contra h
  push Not at h
  have hT := w.localSolution.terminalTime_pos
  have hu_pos : ∀ s ∈ Set.Ico 0 T, 0 < Real.log (Real.exp 1 * T / (T - s)) :=
    fun s hs => lt_of_lt_of_le one_pos (one_le_log_exp_mul_div hs)
  have hu_cont : ContinuousOn (fun s => Real.log (Real.exp 1 * T / (T - s))) (Set.Ico 0 T) := by
    refine Real.continuousOn_log.comp ?_ ?_
    · refine ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id) ?_
      intro s hs; exact ne_of_gt (sub_pos.mpr hs.2)
    · intro s hs; exact ne_of_gt (div_pos (mul_pos (Real.exp_pos 1) hT) (sub_pos.mpr hs.2))
  have hrhs_cont : ContinuousOn
      (fun s => K / ((T - s) * (Real.log (Real.exp 1 * T / (T - s))) ^ (1 + δ))) (Set.Ico 0 T) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine (continuousOn_const.sub continuousOn_id).mul ?_
      exact hu_cont.rpow_const fun s hs => Or.inl (ne_of_gt (hu_pos s hs))
    · intro s hs
      exact mul_ne_zero (ne_of_gt (sub_pos.mpr hs.2))
        (ne_of_gt (Real.rpow_pos_of_pos (hu_pos s hs) (1 + δ)))
  have hIco := le_on_Ico_of_le_on_Ioo hT rate_continuousOn hrhs_cont h
  exact bkm_excludes_iterated_log_blowup w hK.le hδ control controlDeriv rate
    rate_continuousOn control_continuousOn control_hasDerivAt control_pos
    gronwall_inequality velocity_differentiable incompressible
    rate_dominates_vorticity control_dominates_velocity hIco

/-- **Iterated-log threshold necessity at breakdown (Log-BKM form).**  At any
`PointEvaluationBreakdownWitness`, for every `K > 0` and `δ > 0`, the rate must
strictly exceed `K / ((T - t) * (log (e * T / (T - t)))^(1 + δ))` at some
`t ∈ (0, T)`. -/
theorem logBkm_breakdown_violates_iterated_log
    {ν T : ℝ} {f : ForceField} {u₀ : VelocityField}
    {GlobalSolution : VelocityEvolution → PressureEvolution → Prop}
    (w : PointEvaluationBreakdownWitness ν f u₀ T GlobalSolution)
    (control controlDeriv rate : ℝ → ℝ)
    (rate_continuousOn : ContinuousOn rate (Set.Ico 0 T))
    (control_continuousOn : ContinuousOn control (Set.Ico 0 T))
    (control_hasDerivAt : ∀ t ∈ Set.Ioo 0 T, HasDerivAt control (controlDeriv t) t)
    (control_ge_one : ∀ t ∈ Set.Ico 0 T, 1 ≤ control t)
    (loglinear_inequality : ∀ t ∈ Set.Ioo 0 T,
      controlDeriv t ≤ rate t * (control t * (1 + Real.log (control t))))
    (velocity_differentiable :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, DifferentiableAt ℝ (w.localSolution.velocity t) x)
    (incompressible :
      ∀ t ∈ Set.Ico 0 T, ∀ x : Space, staticDivergence (w.localSolution.velocity t) x = 0)
    (rate_dominates_vorticity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      officialEuclideanNorm (vorticity w.localSolution.velocity t x) ≤ rate t)
    (control_dominates_velocity : ∀ t ∈ Set.Ico 0 T, ∀ x : Space,
      ‖w.localSolution.velocity t x‖ ≤ control t) :
    ∀ K : ℝ, 0 < K → ∀ δ : ℝ, 0 < δ →
      ∃ t ∈ Set.Ioo 0 T,
        K / ((T - t) * (Real.log (Real.exp 1 * T / (T - t))) ^ (1 + δ)) < rate t := by
  intro K hK δ hδ
  by_contra h
  push Not at h
  have hT := w.localSolution.terminalTime_pos
  have hu_pos : ∀ s ∈ Set.Ico 0 T, 0 < Real.log (Real.exp 1 * T / (T - s)) :=
    fun s hs => lt_of_lt_of_le one_pos (one_le_log_exp_mul_div hs)
  have hu_cont : ContinuousOn (fun s => Real.log (Real.exp 1 * T / (T - s))) (Set.Ico 0 T) := by
    refine Real.continuousOn_log.comp ?_ ?_
    · refine ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id) ?_
      intro s hs; exact ne_of_gt (sub_pos.mpr hs.2)
    · intro s hs; exact ne_of_gt (div_pos (mul_pos (Real.exp_pos 1) hT) (sub_pos.mpr hs.2))
  have hrhs_cont : ContinuousOn
      (fun s => K / ((T - s) * (Real.log (Real.exp 1 * T / (T - s))) ^ (1 + δ))) (Set.Ico 0 T) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine (continuousOn_const.sub continuousOn_id).mul ?_
      exact hu_cont.rpow_const fun s hs => Or.inl (ne_of_gt (hu_pos s hs))
    · intro s hs
      exact mul_ne_zero (ne_of_gt (sub_pos.mpr hs.2))
        (ne_of_gt (Real.rpow_pos_of_pos (hu_pos s hs) (1 + δ)))
  have hIco := le_on_Ico_of_le_on_Ioo hT rate_continuousOn hrhs_cont h
  exact logBkm_excludes_iterated_log_blowup w hK.le hδ control controlDeriv rate
    rate_continuousOn control_continuousOn control_hasDerivAt control_ge_one
    loglinear_inequality velocity_differentiable incompressible
    rate_dominates_vorticity control_dominates_velocity hIco

/-!
## Part 3: Closing the `LogBKMControl` Necessity Gap in `BKMForcedBreakdownNecessity`
-/

/-- **Carrier-free `LogBKMControl` necessity.**  Any problem-carrier velocity
evolution with unbounded speed arbitrarily below `T > 0` admits no
`LogBKMControl` on `[0, T)`. -/
theorem not_logBkmControl_of_speedUnboundedBelow
    {u : Navier.VelocityEvolution} {T : ℝ} (hT : 0 < T)
    (hu : SpeedUnboundedBelow T u) : ¬ Nonempty (LogBKMControl u T) := by
  rintro ⟨c⟩
  obtain ⟨M, hM⟩ := c.velocity_bounded hT
  obtain ⟨t, x, ht, _, hlarge⟩ :=
    hu (max M 1) (by linarith [le_max_right M 1]) 1 zero_lt_one
  linarith [hM t ⟨ht.1.le, ht.2⟩ x, hlarge, le_max_left M 1]

/-- **Deadline instantiation for `LogBKMControl`.**  Every construction-carrier
field satisfying `SpeedUnboundedAtOne v` admits no `LogBKMControl` on the
uncurried problem carrier on `[0, 1)`. -/
theorem not_logBkmControl_of_speedUnboundedAtOne
    {v : EVelocityField} (hv : SpeedUnboundedAtOne v) :
    ¬ Nonempty (LogBKMControl (uncurry v) 1) :=
  not_logBkmControl_of_speedUnboundedBelow zero_lt_one
    (speedUnboundedBelow_of_speedUnboundedAtOne hv)

/-- **Forced breakdown rules out even `LogBKMControl` in every smooth
competitor.**  Instantiates `not_logBkmControl_of_speedUnboundedAtOne` on the
repository's proved forced-breakdown theorem
`ConstructedFiniteTimeObstruction.selected_candidate_forces_speed_blowup_in_every_smooth_competitor`. -/
theorem selected_candidate_forces_no_LogBKM_control_in_every_smooth_competitor :
    ∃ u : EVelocityField, ∃ p : EPressureField, ∃ f : EVelocityField,
      Navier.Construction.R3CompactCandidate.Properties u p f ∧
      ContDiff ℝ ∞ f ∧
      Navier.ConstructionR3.ProblemStatement.UniformFiniteEnergy (Ico (0 : ℝ) 1) u ∧
      ∀ v : EVelocityField, ∀ q : EPressureField,
        ContDiffOn ℝ ∞ v preSingularDomain →
        ContDiffOn ℝ ∞ q preSingularDomain →
        (∀ T ∈ Ico (0 : ℝ) 1,
          Navier.ConstructionR3.ProblemStatement.UniformFiniteEnergy (Icc 0 T) v) →
        (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, spatialDivergence v t x = 0) →
        (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, navierStokesResidual v q t x = f (t, x)) →
        (∀ x, v (0, x) = 0) →
        SpeedUnboundedAtOne v ∧
          ¬ Nonempty (LogBKMControl (uncurry v) 1) := by
  obtain ⟨u, p, f, h, hf, henergy, hblow⟩ :=
    (Navier.Analysis.ConstructedFiniteTimeObstruction.selected_candidate_forces_speed_blowup_in_every_smooth_competitor : _)
  refine ⟨u, p, f, h, hf, henergy, fun v q hv hq hE hdv hNS hv0 => ?_⟩
  have hspeed := hblow v q hv hq hE hdv hNS hv0
  exact ⟨hspeed, not_logBkmControl_of_speedUnboundedAtOne hspeed⟩

/-- **The selected compact candidate itself admits no `LogBKMControl` on `[0, 1)`.** -/
theorem selected_candidate_admits_no_LogBKM_control :
    ∃ u : EVelocityField, ∃ p : EPressureField, ∃ f : EVelocityField,
      Navier.Construction.R3CompactCandidate.Properties u p f ∧
      ContDiff ℝ ∞ f ∧
      Navier.ConstructionR3.ProblemStatement.UniformFiniteEnergy (Ico (0 : ℝ) 1) u ∧
      ¬ Nonempty (LogBKMControl (uncurry u) 1) := by
  obtain ⟨u, p, f, _, h, hf, henergy, _, _, _, _⟩ :=
    (Navier.Analysis.ConstructedFiniteTimeObstruction.selected_candidate_finite_time_profile : _)
  exact ⟨u, p, f, h, hf, henergy,
    not_logBkmControl_of_speedUnboundedAtOne h.speed_unbounded⟩

/-- **Non-vacuity companion for `LogBKMControl`.**  The zero velocity carries
`LogBKMControl.controlZero 1` and fails `SpeedUnboundedBelow 1`. -/
theorem logBkmControl_class_nonvacuous :
    ∃ u : Navier.VelocityEvolution,
      Nonempty (LogBKMControl u 1) ∧ ¬ SpeedUnboundedBelow 1 u := by
  refine ⟨fun _ _ => (0 : Navier.Space), ⟨LogBKMControl.controlZero 1⟩, ?_⟩
  intro hu
  obtain ⟨t, x, _, _, hlarge⟩ := hu 1 zero_lt_one 1 zero_lt_one
  have hzero : ‖(fun _ _ => (0 : Navier.Space)) t x‖ = 0 := by simp
  rw [hzero] at hlarge
  linarith

/-!
## Part 4: Sharp Quantitative Blow-Up Lower Bound on the `CriticalMild` Frontier
-/

/-- **Exact algebraic normal form of the `CriticalMild` restart horizon.**
`criticalMildBoundedHorizon ν M = ν / (64 * (M + 1)^4)` for every `ν ≥ 0`. -/
theorem criticalMildBoundedHorizon_eq (ν : ℝ) (hν : 0 ≤ ν) (M : ℝ) :
    criticalMildBoundedHorizon ν M = ν / (64 * (M + 1) ^ (4 : ℕ)) := by
  unfold criticalMildBoundedHorizon criticalMildBoundedRadius
  rw [div_pow, Real.sq_sqrt hν]
  ring

/-- A nonnegative radius satisfies both scalar restart estimates exactly when
`64 * S * M² < ν`. The radius `2 * M` witnesses sufficiency. -/
theorem criticalMild_restart_budget_iff {ν M S : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hS : 0 ≤ S) :
    (∃ R : ℝ, 0 ≤ R ∧ M + (2 * Real.sqrt S / Real.sqrt ν) * R ^ 2 ≤ R ∧
      (4 * Real.sqrt S / Real.sqrt ν) * R < 1) ↔
    64 * S * M ^ 2 < ν := by
  have hνsqrt := Real.sqrt_pos.mpr hν
  have hsquare : (8 * Real.sqrt S * M) ^ 2 = 64 * S * M ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hS]
    norm_num
  have hthreshold : 8 * Real.sqrt S * M < Real.sqrt ν ↔ 64 * S * M ^ 2 < ν := by
    rw [← sq_lt_sq₀ (by positivity : 0 ≤ 8 * Real.sqrt S * M) hνsqrt.le,
      hsquare, Real.sq_sqrt hν.le]
  set c := 2 * Real.sqrt S / Real.sqrt ν with hc
  have hcoef : 4 * Real.sqrt S / Real.sqrt ν = 2 * c := by rw [hc]; ring
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcriterion : 4 * c * M < 1 ↔ 64 * S * M ^ 2 < ν := by
    rw [← hthreshold, hc]
    rw [show 4 * (2 * Real.sqrt S / Real.sqrt ν) * M =
      (8 * Real.sqrt S * M) / Real.sqrt ν by ring, div_lt_iff₀ hνsqrt, one_mul]
  constructor
  · rintro ⟨R, _, hb, hd⟩
    rw [hcoef] at hd
    apply hcriterion.mp
    have hmul := mul_le_mul_of_nonneg_left hb hc0
    have hstrict : 0 < (1 - 2 * c * R) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr hd)
    linarith only [hstrict, hmul]
  · intro h
    have hcrit := hcriterion.mpr h
    refine ⟨2 * M, by positivity, ?_, ?_⟩
    · linarith only [mul_le_mul_of_nonneg_right hcrit.le hM]
    · rw [hcoef]
      linarith only [hcrit]

/-- Glue an adjacent mild chart of prescribed length onto a finite
original-data chart. The exact agreement permits repeated restarts. -/
private theorem append_criticalMild_trajectory
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {t R S Q : ℝ} (ht : 0 ≤ t) (hS : 0 < S)
    (u : CriticalMildPathBall t R)
    (hu : ∀ τ : Icc (0 : ℝ) t,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension t ht u.1)
        (criticalMildPathBallExtension_divergenceFree ht u) τ.1 τ.2.1)
    (v : CriticalMildPathBall S Q)
    (hv : ∀ τ : Icc (0 : ℝ) S,
      v.1 τ = criticalMildImage ν hν (u.1 ⟨t, ⟨ht, le_rfl⟩⟩)
        (criticalMildPathExtension S hS.le v.1)
        (criticalMildPathBallExtension_divergenceFree hS.le v) τ.1 τ.2.1) :
    ∃ w : CriticalMildPathBall (t + S) (max R Q),
      criticalMildPathRestrict (by linarith : t ≤ t + S) w.1 = u.1 ∧
      ∀ τ : Icc (0 : ℝ) (t + S),
        w.1 τ = criticalMildImage ν hν a
          (criticalMildPathExtension (t + S) (add_nonneg ht hS.le) w.1)
          (criticalMildPathBallExtension_divergenceFree (add_nonneg ht hS.le) w)
          τ.1 τ.2.1 := by
  let b := u.1 ⟨t, ⟨ht, le_rfl⟩⟩
  have hbdf : LatticeDivergenceFree b :=
    criticalMildPathBall_divergenceFree u ⟨t, ⟨ht, le_rfl⟩⟩
  have hjoin : v.1 ⟨0, ⟨le_rfl, hS.le⟩⟩ = b := by
    have hz := hv ⟨0, ⟨le_rfl, hS.le⟩⟩
    rw [criticalMildImage_zero_nonlinear] at hz
    rw [Navier.Analysis.CriticalMildHeatFlowLinear.weightedHeatFlow_zero_of_divergenceFree
      ν hν.le b hbdf] at hz
    exact hz
  let w : CriticalMildPathBall (t + S) (max R Q) :=
    ⟨criticalMildTwoIntervalPath ht hS.le u v hjoin, by
      intro τ
      exact ⟨criticalMildTwoIntervalExtension_divergenceFree ht hS.le u v τ.1,
        norm_criticalMildTwoIntervalExtension_le_max ht hS.le u v τ.1⟩⟩
  refine ⟨w, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro τ
    change criticalMildTwoIntervalPath ht hS.le u v hjoin
        (criticalMildTimeInclusion (by linarith : t ≤ t + S) τ) = u.1 τ
    simpa [criticalMildTimeInclusion] using
      (criticalMildTwoIntervalPath_apply_of_le ht hS.le u v hjoin
        (criticalMildTimeInclusion (by linarith : t ≤ t + S) τ) τ.2.2)
  · intro τ
    simpa only [w] using criticalMildTwoIntervalPath_satisfies_original_mild
      ν hν a ht hS.le u v hjoin hu hv
      (criticalMildPathBallExtension_divergenceFree (add_nonneg ht hS.le) w) τ

/-- **Quantitative two-interval Banach restart extension.**  Every finite
original-data mild chart `u` on `[0, t]` with terminal value `b = u(t)` extends
compatibly to an original-data mild chart on
`[0, t + criticalMildBoundedHorizon ν ‖b‖] = [0, t + ν / (64 * (‖b‖ + 1)^4)]`. -/
theorem exists_criticalMild_quantitative_extension
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {t R : ℝ} (ht : 0 ≤ t) (u : CriticalMildPathBall t R)
    (hu : ∀ τ : Icc (0 : ℝ) t,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension t ht u.1)
        (criticalMildPathBallExtension_divergenceFree ht u) τ.1 τ.2.1) :
    let b : WeightedLatticeBanach := u.1 ⟨t, ⟨ht, le_rfl⟩⟩
    let S : ℝ := criticalMildBoundedHorizon ν ‖b‖
    ∃ hS : 0 < S,
      ∃ w : CriticalMildPathBall (t + S) (max R (criticalMildBoundedRadius ‖b‖)),
        criticalMildPathRestrict (by linarith : t ≤ t + S) w.1 = u.1 ∧
        ∀ τ : Icc (0 : ℝ) (t + S),
          w.1 τ = criticalMildImage ν hν a
            (criticalMildPathExtension (t + S) (add_nonneg ht hS.le) w.1)
            (criticalMildPathBallExtension_divergenceFree (add_nonneg ht hS.le) w)
            τ.1 τ.2.1 := by
  intro b S
  obtain ⟨hS, v, hv⟩ :=
    exists_criticalMild_trajectory_at_bounded_selector ν hν ‖b‖ (norm_nonneg b) b le_rfl
  exact ⟨hS, append_criticalMild_trajectory ν hν a ht hS u hu v hv⟩

/-- The restart estimates give a compatible extension of every positive
duration `S` such that `64 * S * ‖u(t)‖² < ν`. This includes every duration
when the terminal value is zero. -/
theorem exists_criticalMild_extension_of_small_square
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {t R S : ℝ} (ht : 0 ≤ t) (hS : 0 < S) (u : CriticalMildPathBall t R)
    (hu : ∀ τ : Icc (0 : ℝ) t,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension t ht u.1)
        (criticalMildPathBallExtension_divergenceFree ht u) τ.1 τ.2.1)
    (hsmall : 64 * S * ‖u.1 ⟨t, ⟨ht, le_rfl⟩⟩‖ ^ 2 < ν) :
    ∃ Q : ℝ, ∃ w : CriticalMildPathBall (t + S) (max R Q),
      criticalMildPathRestrict (by linarith : t ≤ t + S) w.1 = u.1 ∧
      ∀ τ : Icc (0 : ℝ) (t + S),
        w.1 τ = criticalMildImage ν hν a
          (criticalMildPathExtension (t + S) (add_nonneg ht hS.le) w.1)
          (criticalMildPathBallExtension_divergenceFree (add_nonneg ht hS.le) w)
          τ.1 τ.2.1 := by
  let b := u.1 ⟨t, ⟨ht, le_rfl⟩⟩
  obtain ⟨Q, hQ, hb, hc⟩ := (criticalMild_restart_budget_iff hν (norm_nonneg b) hS.le).mpr hsmall
  obtain ⟨v, hv⟩ := exists_criticalMild_trajectory ν hν b hS.le hQ hb hc
  exact ⟨Q, append_criticalMild_trajectory ν hν a ht hS u hu v hv⟩

/-- At finite maximal time the terminal lattice norm grows at least as
`(T* - t)^(-1/2)`, with coefficient `√ν / 8`. The strict-contraction
threshold is an open interval in the restart duration, so the lower bound
is non-strict. -/
theorem criticalMild_coherentChain_blowup_square_lower_bound
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (hbounded : BddAbove (reachableHorizons ν hν a))
    (C : CriticalMildCoherentChain ν hν a)
    {t : ℝ} (ht_dom : t ∈ C.domain) :
    let Tstar := criticalMildMaximalTime ν hν a
    t < Tstar ∧
      ν / (64 * (Tstar - t)) ≤ ‖C.totalExtension t‖ ^ 2 ∧
      Real.sqrt (ν / (64 * (Tstar - t))) ≤ ‖C.totalExtension t‖ := by
  intro Tstar
  obtain ⟨n, htn⟩ := ht_dom
  let u : CriticalMildPathBall t (C.radius n) :=
    criticalMildPathBallRestrict htn.2 (C.path n)
  have hu : ∀ τ : Icc (0 : ℝ) t,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension t htn.1 u.1)
        (criticalMildPathBallExtension_divergenceFree htn.1 u) τ.1 τ.2.1 :=
    criticalMildPathBallRestrict_satisfies_original_mild
      ν hν a htn.1 (C.horizon_nonneg n) htn.2 (C.path n) (C.mild n)
  have hval : u.1 ⟨t, ⟨htn.1, le_rfl⟩⟩ = C.totalExtension t := by
    rw [C.totalExtension_eq_stage n htn]
    rfl
  have htT : t < Tstar := reachableHorizon_lt_criticalMildMaximalTime ν hν a
    hbounded ⟨htn.1, C.radius n, u, hu⟩
  have hS := sub_pos.mpr htT
  have hden : 0 < 64 * (Tstar - t) := by positivity
  have hnorm : ν / (64 * (Tstar - t)) ≤ ‖C.totalExtension t‖ ^ 2 := by
    by_contra! hlt
    have hsmall := (lt_div_iff₀ hden).mp hlt
    obtain ⟨Q, w, _, hw⟩ := exists_criticalMild_extension_of_small_square
      ν hν a htn.1 hS u hu (by rw [hval, mul_comm]; exact hsmall)
    have hext : t + (Tstar - t) ∈ reachableHorizons ν hν a :=
      ⟨add_nonneg htn.1 hS.le, max (C.radius n) Q, w, hw⟩
    have hlt := reachableHorizon_lt_criticalMildMaximalTime ν hν a hbounded hext
    change t + (Tstar - t) < Tstar at hlt
    linarith
  exact ⟨htT, hnorm, (Real.sqrt_le_iff).mpr
    ⟨norm_nonneg _, hnorm⟩⟩

/-- **Quantitative reachability step.**  Any original-data mild chart on
`[0, t]` with terminal value `b = u(t)` makes
`t + ν / (64 * (‖b‖ + 1)^4)` a reachable horizon. -/
theorem add_criticalMildBoundedHorizon_mem_reachableHorizons
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {t R : ℝ} (ht : 0 ≤ t) (u : CriticalMildPathBall t R)
    (hu : ∀ τ : Icc (0 : ℝ) t,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension t ht u.1)
        (criticalMildPathBallExtension_divergenceFree ht u) τ.1 τ.2.1) :
    t + criticalMildBoundedHorizon ν ‖u.1 ⟨t, ⟨ht, le_rfl⟩⟩‖ ∈
      reachableHorizons ν hν a := by
  obtain ⟨hS, w, _, hw⟩ := exists_criticalMild_quantitative_extension ν hν a ht u hu
  exact ⟨add_nonneg ht hS.le, max R (criticalMildBoundedRadius ‖u.1 ⟨t, ⟨ht, le_rfl⟩⟩‖), w, hw⟩

/-- **Exact quantitative blow-up lower bound for a finite chart without extension
past `T*`.**  If an original-data mild chart `u` on `[0, t]` (`0 ≤ t < T*`)
admits no compatible original-data mild extension strictly past `T*`, then its
terminal value `b = u(t)` obeys:
1. `ν / (64 * (T* - t)) ≤ (‖b‖ + 1)^4`, and
2. `(ν / (64 * (T* - t)))^(1/4) ≤ ‖b‖ + 1`. -/
theorem criticalMild_chart_blowup_lower_bound
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {t Tstar R : ℝ} (ht : 0 ≤ t) (htT : t < Tstar)
    (u : CriticalMildPathBall t R)
    (hu : ∀ τ : Icc (0 : ℝ) t,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension t ht u.1)
        (criticalMildPathBallExtension_divergenceFree ht u) τ.1 τ.2.1)
    (hnoext : ¬ ∃ T' : ℝ, Tstar < T' ∧ ∃ R' : ℝ, ∃ w : CriticalMildPathBall T' R',
      ∃ htT' : t ≤ T',
        criticalMildPathRestrict htT' w.1 = u.1 ∧
        ∀ τ : Icc (0 : ℝ) T',
          w.1 τ = criticalMildImage ν hν a
            (criticalMildPathExtension T' (le_trans ht htT') w.1)
            (criticalMildPathBallExtension_divergenceFree (le_trans ht htT') w)
            τ.1 τ.2.1) :
    let b := u.1 ⟨t, ⟨ht, le_rfl⟩⟩
    ν / (64 * (Tstar - t)) ≤ (‖b‖ + 1) ^ (4 : ℕ) ∧
      (ν / (64 * (Tstar - t))) ^ ((1 : ℝ) / 4) ≤ ‖b‖ + 1 := by
  intro b
  obtain ⟨hS, w, hrestrict, hw⟩ :=
    exists_criticalMild_quantitative_extension ν hν a ht u hu
  have hle_Tstar : t + criticalMildBoundedHorizon ν ‖b‖ ≤ Tstar := by
    by_contra hgt
    push Not at hgt
    exact hnoext ⟨t + criticalMildBoundedHorizon ν ‖b‖, hgt,
      max R (criticalMildBoundedRadius ‖b‖), w, by linarith, hrestrict, hw⟩
  have hS_le : ν / (64 * (‖b‖ + 1) ^ (4 : ℕ)) ≤ Tstar - t := by
    rw [← criticalMildBoundedHorizon_eq ν hν.le ‖b‖]
    linarith
  have hb1 : 0 < ‖b‖ + 1 := by linarith [norm_nonneg b]
  have hden1 : 0 < 64 * (‖b‖ + 1) ^ (4 : ℕ) := by positivity
  have hden2 : 0 < 64 * (Tstar - t) := mul_pos (by norm_num) (sub_pos.mpr htT)
  have h4 : ν / (64 * (Tstar - t)) ≤ (‖b‖ + 1) ^ (4 : ℕ) := by
    rw [div_le_iff₀ hden2]
    have hmul := (div_le_iff₀ hden1).mp hS_le
    linarith
  refine ⟨h4, ?_⟩
  have hq_nn : 0 ≤ ν / (64 * (Tstar - t)) := div_nonneg hν.le hden2.le
  have hrpow := Real.rpow_le_rpow hq_nn h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hrhs : ((‖b‖ + 1) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = ‖b‖ + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb1.le]
    norm_num
  rwa [hrhs] at hrpow

/-- **Sharp quantitative blow-up lower bound at `criticalMildMaximalTime`.**
When `BddAbove (reachableHorizons ν hν a)`, let `T* = criticalMildMaximalTime ν hν a`.
For EVERY original-data mild chart `u` on `[0, t]` (`0 ≤ t`), its terminal value
`b = u(t)` strictly satisfies:
1. `t < T*`,
2. `ν / (64 * (T* - t)) < (‖b‖ + 1)^4`, and
3. `(ν / (64 * (T* - t)))^(1/4) < ‖b‖ + 1`. -/
theorem criticalMild_blowup_rate_lower_bound
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (hbounded : BddAbove (reachableHorizons ν hν a))
    {t R : ℝ} (ht : 0 ≤ t) (u : CriticalMildPathBall t R)
    (hu : ∀ τ : Icc (0 : ℝ) t,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension t ht u.1)
        (criticalMildPathBallExtension_divergenceFree ht u) τ.1 τ.2.1) :
    let Tstar := criticalMildMaximalTime ν hν a
    let b := u.1 ⟨t, ⟨ht, le_rfl⟩⟩
    t < Tstar ∧
      ν / (64 * (Tstar - t)) < (‖b‖ + 1) ^ (4 : ℕ) ∧
      (ν / (64 * (Tstar - t))) ^ ((1 : ℝ) / 4) < ‖b‖ + 1 := by
  intro Tstar b
  have hmem_t : t ∈ reachableHorizons ν hν a := ⟨ht, R, u, hu⟩
  have htT : t < Tstar :=
    reachableHorizon_lt_criticalMildMaximalTime ν hν a hbounded hmem_t
  have hmem_ext : t + criticalMildBoundedHorizon ν ‖b‖ ∈ reachableHorizons ν hν a :=
    add_criticalMildBoundedHorizon_mem_reachableHorizons ν hν a ht u hu
  have hext_lt : t + criticalMildBoundedHorizon ν ‖b‖ < Tstar :=
    reachableHorizon_lt_criticalMildMaximalTime ν hν a hbounded hmem_ext
  have hS_lt : ν / (64 * (‖b‖ + 1) ^ (4 : ℕ)) < Tstar - t := by
    rw [← criticalMildBoundedHorizon_eq ν hν.le ‖b‖]
    linarith
  have hb1 : 0 < ‖b‖ + 1 := by linarith [norm_nonneg b]
  have hden1 : 0 < 64 * (‖b‖ + 1) ^ (4 : ℕ) := by positivity
  have hden2 : 0 < 64 * (Tstar - t) := mul_pos (by norm_num) (sub_pos.mpr htT)
  have h4 : ν / (64 * (Tstar - t)) < (‖b‖ + 1) ^ (4 : ℕ) := by
    rw [div_lt_iff₀ hden2]
    have hmul := (div_lt_iff₀ hden1).mp hS_lt
    linarith
  have hq_nn : 0 ≤ ν / (64 * (Tstar - t)) := div_nonneg hν.le hden2.le
  have hrpow := Real.rpow_lt_rpow hq_nn h4 (by norm_num : (0 : ℝ) < 1 / 4)
  have hrhs : ((‖b‖ + 1) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = ‖b‖ + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb1.le]
    norm_num
  rw [hrhs] at hrpow
  exact ⟨htT, h4, hrpow⟩

/-- **Pointwise blow-up rate lower bound along ANY `CriticalMildCoherentChain`.**
Under `BddAbove (reachableHorizons ν hν a)`, at EVERY time `t ∈ C.domain`
(including every `t ∈ [0, T*)` when `C` covers `[0, T*)`), the trajectory value
`C.totalExtension t` obeys the exact quantitative Leray-type lower bound
`(‖C.totalExtension t‖ + 1)^4 > ν / (64 * (T* - t))` and
`‖C.totalExtension t‖ + 1 > (ν / (64 * (T* - t)))^(1/4)`. -/
theorem criticalMild_coherentChain_blowup_lower_bound
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (hbounded : BddAbove (reachableHorizons ν hν a))
    (C : CriticalMildCoherentChain ν hν a)
    {t : ℝ} (ht_dom : t ∈ C.domain) :
    let Tstar := criticalMildMaximalTime ν hν a
    t < Tstar ∧
      ν / (64 * (Tstar - t)) < (‖C.totalExtension t‖ + 1) ^ (4 : ℕ) ∧
      (ν / (64 * (Tstar - t))) ^ ((1 : ℝ) / 4) < ‖C.totalExtension t‖ + 1 := by
  obtain ⟨n, htn⟩ := ht_dom
  let u_t : CriticalMildPathBall t (C.radius n) :=
    criticalMildPathBallRestrict htn.2 (C.path n)
  have hu_t : ∀ τ : Icc (0 : ℝ) t,
      u_t.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension t htn.1 u_t.1)
        (criticalMildPathBallExtension_divergenceFree htn.1 u_t) τ.1 τ.2.1 :=
    fun τ => criticalMildPathBallRestrict_satisfies_original_mild
      ν hν a htn.1 (C.horizon_nonneg n) htn.2 (C.path n) (C.mild n) τ
  have hval : u_t.1 ⟨t, ⟨htn.1, le_rfl⟩⟩ = C.totalExtension t := by
    rw [C.totalExtension_eq_stage n htn]
    rfl
  simpa only [hval] using
    criticalMild_blowup_rate_lower_bound ν hν a hbounded htn.1 u_t hu_t

/-- **Contrapositive single-point continuation criterion.**  If an original-data
mild chart `u` on `[0, t]` (`0 ≤ t < T*`) satisfies
`(‖u(t)‖ + 1)^4 * (T* - t) < ν / 64`, then `u` extends strictly past `T*` to an
original-data mild chart on `[0, T']` with `T* < T'`. -/
theorem exists_criticalMild_extension_past_of_small_product
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    {t Tstar R : ℝ} (ht : 0 ≤ t) (u : CriticalMildPathBall t R)
    (hu : ∀ τ : Icc (0 : ℝ) t,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension t ht u.1)
        (criticalMildPathBallExtension_divergenceFree ht u) τ.1 τ.2.1)
    (hsmall : (‖u.1 ⟨t, ⟨ht, le_rfl⟩⟩‖ + 1) ^ (4 : ℕ) * (Tstar - t) < ν / 64) :
    ∃ T' : ℝ, Tstar < T' ∧
      ∃ R' : ℝ, ∃ w : CriticalMildPathBall T' R', ∃ htT' : t ≤ T',
        criticalMildPathRestrict htT' w.1 = u.1 ∧
        ∀ τ : Icc (0 : ℝ) T',
          w.1 τ = criticalMildImage ν hν a
            (criticalMildPathExtension T' (le_trans ht htT') w.1)
            (criticalMildPathBallExtension_divergenceFree (le_trans ht htT') w)
            τ.1 τ.2.1 := by
  let b := u.1 ⟨t, ⟨ht, le_rfl⟩⟩
  obtain ⟨hS, w, hrestrict, hw⟩ :=
    exists_criticalMild_quantitative_extension ν hν a ht u hu
  have hb4 : 0 < (‖b‖ + 1) ^ (4 : ℕ) := by
    have : 0 < ‖b‖ + 1 := by linarith [norm_nonneg b]
    positivity
  have hden : 0 < 64 * (‖b‖ + 1) ^ (4 : ℕ) := by positivity
  have hTstar_lt : Tstar < t + criticalMildBoundedHorizon ν ‖b‖ := by
    rw [criticalMildBoundedHorizon_eq ν hν.le ‖b‖]
    have hlt : Tstar - t < ν / (64 * (‖b‖ + 1) ^ (4 : ℕ)) := by
      rw [lt_div_iff₀ hden]
      have h64 : (‖b‖ + 1) ^ (4 : ℕ) * (Tstar - t) * 64 < ν := by
        linarith
      linarith
    linarith
  exact ⟨t + criticalMildBoundedHorizon ν ‖b‖, hTstar_lt,
    max R (criticalMildBoundedRadius ‖b‖), w, by linarith, hrestrict, hw⟩

/-- **Contrapositive sequence / liminf continuation criterion (strictly
tightening `CriticalMildTerminalNormBound`).**  Let `C : CriticalMildCoherentChain ν hν a`
cover `[0, T*)`.  If there exists a sequence `t_n ∈ [0, T*)` with
`t_n → T*⁻` and `(‖C.totalExtension (t_n)‖ + 1)^4 * (T* - t_n) < ν / 64`
(even at a single index, hence under any `liminf < ν / 64`), then there exists
an actual original-data mild chart reaching strictly past `T*` (extending `C`
from `[0, t_n]`), so `∃ T' ∈ reachableHorizons ν hν a, T* < T'`. -/
theorem criticalMild_extends_past_of_liminf_sequence
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (C : CriticalMildCoherentChain ν hν a)
    {Tstar : ℝ} (hcover : Set.Ico (0 : ℝ) Tstar ⊆ C.domain)
    {seq : ℕ → ℝ} (hseq_mem : ∀ n, seq n ∈ Set.Ico (0 : ℝ) Tstar)
    (_hseq_tend : Tendsto seq atTop (𝓝[<] Tstar))
    (hseq_small : ∃ n : ℕ,
      (‖C.totalExtension (seq n)‖ + 1) ^ (4 : ℕ) * (Tstar - seq n) < ν / 64) :
    ∃ T' ∈ reachableHorizons ν hν a, Tstar < T' := by
  obtain ⟨n, hn⟩ := hseq_small
  have hdom : seq n ∈ C.domain := hcover (hseq_mem n)
  obtain ⟨k, hk⟩ := hdom
  let u_n : CriticalMildPathBall (seq n) (C.radius k) :=
    criticalMildPathBallRestrict hk.2 (C.path k)
  have hu_n : ∀ τ : Icc (0 : ℝ) (seq n),
      u_n.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension (seq n) hk.1 u_n.1)
        (criticalMildPathBallExtension_divergenceFree hk.1 u_n) τ.1 τ.2.1 :=
    fun τ => criticalMildPathBallRestrict_satisfies_original_mild
      ν hν a hk.1 (C.horizon_nonneg k) hk.2 (C.path k) (C.mild k) τ
  have hval : u_n.1 ⟨seq n, ⟨hk.1, le_rfl⟩⟩ = C.totalExtension (seq n) := by
    rw [C.totalExtension_eq_stage k hk]
    rfl
  obtain ⟨T', hT'gt, R', w, htT', _, hw⟩ :=
    exists_criticalMild_extension_past_of_small_product ν hν a hk.1 u_n hu_n
      (by simpa only [hval] using hn)
  exact ⟨T', ⟨le_trans hk.1 htT', R', w, hw⟩, hT'gt⟩

/-- **Sub-critical `(T* - t)^(-α)` (`α < 1/4`) continuation criterion.**
Bridging the Osgood/Leray `1/4` critical scaling with `CriticalMild`: if
along `[0, T*)` (`T* > 0`) a coherent chain satisfies
`‖C.totalExtension t‖ + 1 ≤ K * (T* - t) ^ (-α)` with `α < 1/4` and `K > 0`,
then the solution extends strictly past `T*`.  In particular, a uniform
`CriticalMildTerminalNormBound` corresponds to `α = 0 < 1/4`. -/
theorem criticalMild_extends_past_of_subcritical_quarter_power
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (C : CriticalMildCoherentChain ν hν a)
    {Tstar K α : ℝ} (hTstar : 0 < Tstar) (hK : 0 < K) (hα : α < 1 / 4)
    (hcover : Set.Ico (0 : ℝ) Tstar ⊆ C.domain)
    (hsub : ∀ t ∈ Set.Ico (0 : ℝ) Tstar,
      ‖C.totalExtension t‖ + 1 ≤ K * (Tstar - t) ^ (-α)) :
    ∃ T' ∈ reachableHorizons ν hν a, Tstar < T' := by
  have hβ : 0 < 1 - 4 * α := by linarith
  -- Pick `δ ∈ (0, T*)` small enough that `K^4 * δ^(1 - 4α) < ν / 64`
  have htarget_pos : 0 < ν / (64 * K ^ (4 : ℕ)) := by positivity
  set δ₀ : ℝ := (ν / (128 * K ^ (4 : ℕ))) ^ (1 / (1 - 4 * α)) with hδ₀def
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos (by positivity) _
  set δ : ℝ := min (Tstar / 2) δ₀ with hδdef
  have hδ_pos : 0 < δ := lt_min (half_pos hTstar) hδ₀_pos
  have hδ_lt_T : δ < Tstar := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hTstar)
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_right _ _
  set t : ℝ := Tstar - δ with htdef
  have ht_mem : t ∈ Set.Ico (0 : ℝ) Tstar := ⟨by linarith, by linarith⟩
  have hTt : Tstar - t = δ := by ring
  have hdom : t ∈ C.domain := hcover ht_mem
  obtain ⟨k, hk⟩ := hdom
  let u_t : CriticalMildPathBall t (C.radius k) :=
    criticalMildPathBallRestrict hk.2 (C.path k)
  have hu_t : ∀ τ : Icc (0 : ℝ) t,
      u_t.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension t hk.1 u_t.1)
        (criticalMildPathBallExtension_divergenceFree hk.1 u_t) τ.1 τ.2.1 :=
    fun τ => criticalMildPathBallRestrict_satisfies_original_mild
      ν hν a hk.1 (C.horizon_nonneg k) hk.2 (C.path k) (C.mild k) τ
  have hval : u_t.1 ⟨t, ⟨hk.1, le_rfl⟩⟩ = C.totalExtension t := by
    rw [C.totalExtension_eq_stage k hk]
    rfl
  have hsmall : (‖u_t.1 ⟨t, ⟨hk.1, le_rfl⟩⟩‖ + 1) ^ (4 : ℕ) * (Tstar - t) < ν / 64 := by
    rw [hval, hTt]
    have h1 : (‖C.totalExtension t‖ + 1) ^ (4 : ℕ) ≤ (K * δ ^ (-α)) ^ (4 : ℕ) := by
      refine pow_le_pow_left₀ (by linarith [norm_nonneg (C.totalExtension t)]) ?_ 4
      simpa only [hTt] using hsub t ht_mem
    have h2 : (K * δ ^ (-α)) ^ (4 : ℕ) * δ = K ^ (4 : ℕ) * δ ^ (1 - 4 * α) := by
      rw [mul_pow, ← Real.rpow_natCast (δ ^ (-α)) 4, ← Real.rpow_mul hδ_pos.le]
      rw [mul_assoc, ← Real.rpow_add_one (ne_of_gt hδ_pos)]
      congr 2
      ring
    have h3 : δ ^ (1 - 4 * α) ≤ ν / (128 * K ^ (4 : ℕ)) := by
      calc δ ^ (1 - 4 * α)
          ≤ δ₀ ^ (1 - 4 * α) := Real.rpow_le_rpow hδ_pos.le hδ_le_δ₀ hβ.le
        _ = (ν / (128 * K ^ (4 : ℕ))) ^ ((1 / (1 - 4 * α)) * (1 - 4 * α)) := by
            rw [hδ₀def, ← Real.rpow_mul (by positivity)]
        _ = (ν / (128 * K ^ (4 : ℕ))) ^ (1 : ℝ) := by
            rw [one_div_mul_cancel (ne_of_gt hβ)]
        _ = ν / (128 * K ^ (4 : ℕ)) := Real.rpow_one _
    have h4 : K ^ (4 : ℕ) * δ ^ (1 - 4 * α) ≤ ν / 128 := by
      calc K ^ (4 : ℕ) * δ ^ (1 - 4 * α)
          ≤ K ^ (4 : ℕ) * (ν / (128 * K ^ (4 : ℕ))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = ν / 128 := by
            have hK4 : K ^ (4 : ℕ) ≠ 0 := by positivity
            field_simp
    calc (‖C.totalExtension t‖ + 1) ^ (4 : ℕ) * δ
        ≤ (K * δ ^ (-α)) ^ (4 : ℕ) * δ :=
          mul_le_mul_of_nonneg_right h1 hδ_pos.le
      _ = K ^ (4 : ℕ) * δ ^ (1 - 4 * α) := h2
      _ ≤ ν / 128 := h4
      _ < ν / 64 := by linarith
  obtain ⟨T', hT'gt, R', w, htT', _, hw⟩ :=
    exists_criticalMild_extension_past_of_small_product ν hν a hk.1 u_t hu_t hsmall
  exact ⟨T', ⟨le_trans hk.1 htT', R', w, hw⟩, hT'gt⟩

private theorem criticalMild_square_liminf_le_of_horizon_upper_bound
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (C : CriticalMildCoherentChain ν hν a) {T : ℝ}
    (hcover : Ico 0 T ⊆ C.domain)
    (hupper : ∀ s ∈ reachableHorizons ν hν a, s ≤ T) :
    ENNReal.ofReal (ν / 64) ≤
      liminf (fun t => ENNReal.ofReal ((T - t) * ‖C.totalExtension t‖ ^ (2 : ℕ)))
        (𝓝[Ico 0 T] T) := by
  have hbounded : BddAbove (reachableHorizons ν hν a) := ⟨T, hupper⟩
  have hnonempty : (reachableHorizons ν hν a).Nonempty :=
    ⟨C.horizon 0, C.horizon_nonneg 0, C.radius 0, C.path 0, C.mild 0⟩
  have hmax : criticalMildMaximalTime ν hν a ≤ T := csSup_le hnonempty hupper
  refine le_liminf_of_le ⟨⊤, fun _ _ => le_top⟩ ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨htmax, hsquare, _⟩ :=
    criticalMild_coherentChain_blowup_square_lower_bound ν hν a hbounded C (hcover ht)
  have hpos : 0 < 64 * (criticalMildMaximalTime ν hν a - t) :=
    mul_pos (by norm_num) (sub_pos.mpr htmax)
  have hscale := (div_le_iff₀ hpos).mp hsquare
  have hgap : (criticalMildMaximalTime ν hν a - t) * ‖C.totalExtension t‖ ^ (2 : ℕ)
      ≤ (T - t) * ‖C.totalExtension t‖ ^ (2 : ℕ) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right hmax t) (sq_nonneg _)
  exact ENNReal.ofReal_le_ofReal (by nlinarith only [hscale, hgap])

/-- At a finite maximal reachable horizon, the scaled squared weighted-lattice
norm has left liminf at least `ν / 64` on a coherent chain covering the
half-open interval. The extended nonnegative reals allow an infinite liminf. -/
theorem criticalMild_coherentChain_scaled_square_liminf_lower_bound
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (hbounded : BddAbove (reachableHorizons ν hν a))
    (C : CriticalMildCoherentChain ν hν a)
    (hcover : Ico 0 (criticalMildMaximalTime ν hν a) ⊆ C.domain) :
    let T := criticalMildMaximalTime ν hν a
    ENNReal.ofReal (ν / 64) ≤
      liminf (fun t => ENNReal.ofReal ((T - t) * ‖C.totalExtension t‖ ^ (2 : ℕ)))
        (𝓝[Ico 0 T] T) := by
  exact criticalMild_square_liminf_le_of_horizon_upper_bound ν hν a C hcover
    (fun _ hs => le_csSup hbounded hs)

/-- If the scaled squared weighted-lattice norm has left liminf below
`ν / 64` along the interval covered by the coherent chain, an original-data
mild chart reaches past the tested endpoint. -/
theorem criticalMild_extends_past_of_scaled_square_liminf_lt
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (C : CriticalMildCoherentChain ν hν a) {T : ℝ}
    (hcover : Ico 0 T ⊆ C.domain)
    (hsmall :
      liminf (fun t => ENNReal.ofReal ((T - t) * ‖C.totalExtension t‖ ^ (2 : ℕ)))
        (𝓝[Ico 0 T] T) < ENNReal.ofReal (ν / 64)) :
    ∃ s ∈ reachableHorizons ν hν a, T < s := by
  by_contra! hnever
  exact (not_le_of_gt hsmall)
    (criticalMild_square_liminf_le_of_horizon_upper_bound ν hν a C hcover hnever)

end Navier.Analysis.OsgoodBlowupRates

#print axioms Navier.Analysis.OsgoodBlowupRates.osgood_superlinear_monotone
#print axioms Navier.Analysis.OsgoodBlowupRates.osgood_superlinear_upper
#print axioms Navier.Analysis.OsgoodBlowupRates.osgood_superlinear_lifespan
#print axioms Navier.Analysis.OsgoodBlowupRates.leray_superlinear_inv_pow_le
#print axioms Navier.Analysis.OsgoodBlowupRates.leray_superlinear_blowup_rate
#print axioms Navier.Analysis.OsgoodBlowupRates.leray_superlinear_blowup_rate_of_tendsto
#print axioms Navier.Analysis.OsgoodBlowupRates.leray_riccati_blowup_rate
#print axioms Navier.Analysis.OsgoodBlowupRates.leray_enstrophy_blowup_rate
#print axioms Navier.Analysis.OsgoodBlowupRates.leray_h1_seminorm_blowup_rate
#print axioms Navier.Analysis.OsgoodBlowupRates.le_on_Ico_of_le_on_Ioo
#print axioms Navier.Analysis.OsgoodBlowupRates.subcritical_power_integral_le
#print axioms Navier.Analysis.OsgoodBlowupRates.bkmControl_of_subcritical_power
#print axioms Navier.Analysis.OsgoodBlowupRates.logBkmControl_of_subcritical_power
#print axioms Navier.Analysis.OsgoodBlowupRates.bkm_excludes_subcritical_power_blowup
#print axioms Navier.Analysis.OsgoodBlowupRates.logBkm_excludes_subcritical_power_blowup
#print axioms Navier.Analysis.OsgoodBlowupRates.bkm_breakdown_violates_subcritical_power
#print axioms Navier.Analysis.OsgoodBlowupRates.logBkm_breakdown_violates_subcritical_power
#print axioms Navier.Analysis.OsgoodBlowupRates.one_le_log_exp_mul_div
#print axioms Navier.Analysis.OsgoodBlowupRates.iterated_log_integral_le
#print axioms Navier.Analysis.OsgoodBlowupRates.bkm_excludes_iterated_log_blowup
#print axioms Navier.Analysis.OsgoodBlowupRates.logBkm_excludes_iterated_log_blowup
#print axioms Navier.Analysis.OsgoodBlowupRates.bkm_breakdown_violates_iterated_log
#print axioms Navier.Analysis.OsgoodBlowupRates.logBkm_breakdown_violates_iterated_log
#print axioms Navier.Analysis.OsgoodBlowupRates.not_logBkmControl_of_speedUnboundedBelow
#print axioms Navier.Analysis.OsgoodBlowupRates.not_logBkmControl_of_speedUnboundedAtOne
#print axioms Navier.Analysis.OsgoodBlowupRates.selected_candidate_forces_no_LogBKM_control_in_every_smooth_competitor
#print axioms Navier.Analysis.OsgoodBlowupRates.selected_candidate_admits_no_LogBKM_control
#print axioms Navier.Analysis.OsgoodBlowupRates.logBkmControl_class_nonvacuous
#print axioms Navier.Analysis.OsgoodBlowupRates.criticalMildBoundedHorizon_eq
#print axioms Navier.Analysis.OsgoodBlowupRates.criticalMild_restart_budget_iff
#print axioms Navier.Analysis.OsgoodBlowupRates.exists_criticalMild_quantitative_extension
#print axioms Navier.Analysis.OsgoodBlowupRates.exists_criticalMild_extension_of_small_square
#print axioms Navier.Analysis.OsgoodBlowupRates.criticalMild_coherentChain_blowup_square_lower_bound
#print axioms Navier.Analysis.OsgoodBlowupRates.add_criticalMildBoundedHorizon_mem_reachableHorizons
#print axioms Navier.Analysis.OsgoodBlowupRates.criticalMild_chart_blowup_lower_bound
#print axioms Navier.Analysis.OsgoodBlowupRates.criticalMild_blowup_rate_lower_bound
#print axioms Navier.Analysis.OsgoodBlowupRates.criticalMild_coherentChain_blowup_lower_bound
#print axioms Navier.Analysis.OsgoodBlowupRates.exists_criticalMild_extension_past_of_small_product
#print axioms Navier.Analysis.OsgoodBlowupRates.criticalMild_extends_past_of_liminf_sequence
#print axioms Navier.Analysis.OsgoodBlowupRates.criticalMild_extends_past_of_subcritical_quarter_power
#print axioms Navier.Analysis.OsgoodBlowupRates.criticalMild_coherentChain_scaled_square_liminf_lower_bound
#print axioms Navier.Analysis.OsgoodBlowupRates.criticalMild_extends_past_of_scaled_square_liminf_lt
