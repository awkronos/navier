import Navier.Analysis.CriticalMildHeatFlowLinear
import Navier.Analysis.CriticalMildFullPositiveTimeRegularity
import Navier.Analysis.CriticalMildSelfMap
import Navier.Analysis.CriticalMildPathFixedPoint
import Navier.Analysis.CriticalMildHeatFlow
import Navier.Analysis.PhysicalPeriodicGlobalControl
import Navier.Analysis.LeiLinCoerciveTerminal
import Navier.Analysis.ComplexFrequencyHeatLeray
import Navier.Analysis.PhysicalPeriodicTotalEnergyControl
import Navier.Analysis.PeriodicGlobalCriticalControl
import Navier.Analysis.PhysicalPeriodicHighTailFlux
import Navier.Analysis.CriticalMildZeroMode

/-!
# Decomposition of the sole analytic obligation for alternative B

`PeriodicOffZeroGraphResidual.PeriodicPhysicalGraphObligation` asks for a
horizon- and radius-independent bound `H` on the terminal half-generator
moment `∑ |k| ‖u(T)_k‖` of every physical mild chart from datum `a`.
This file decomposes that obligation into named pieces and proves every
piece that honestly closes:

* **Heat half** — closed (reused `heatHalfGeneratorMoment_weightedHeatFlow_le`
  for `T ≥ 1/ν`, and proved the contraction
  `heatHalfGeneratorMoment_weightedHeatFlow_contracted` for `T ≤ 1/ν`,
  which is what makes the bound uniform near `T = 0` given finite datum
  moment);
* **Duhamel half** — closed (`CriticalMildFullPositiveTimeRegularity`
  `criticalMildDuhamel_fullPositiveTime_graph`, plus the finite split
  `mildImage_terminal_moment_le` proved below);
* **Datum summability** — forced, not decorative: at `T = 0` the chart
  terminal slice is the datum itself (`criticalMildImage_zero_nonlinear` +
  `weightedHeatFlow_zero_of_divergenceFree`), so the unrefined obligation
  implies the datum has finite half-generator moment.  The refined
  obligation therefore carries it as a hypothesis;
* **The irreducible gap** — exactly two named a priori estimates:
  `UniformDiniIntegralBound` (a horizon/radius-independent bound on the
  mild Dini integral) and `UniformTerminalNormBound` (a uniform bound on
  the terminal lattice norm, i.e. the uniform `B¹_{1,1}` a priori bound).
  The assembly theorem below proves:
  datum summable + both bounds ⟹ refined obligation.
  Neither bound is in the literature for arbitrary-data periodic 3D
  Navier–Stokes: the Dini integral's natural majorizations grow like
  `log T` (prefix term `b/(T−b)` with `T−b ≤ 1`), and the uniform
  `B¹_{1,1}` bound is the BKM-endpoint a priori estimate — a proof of
  either (in the form stated, uniform over all mild charts) would be a
  major advance toward alternative B itself (Clay-level).  They are
  recorded as verified literature gaps, not discharged.

Given the refined obligation, the physical terminal critical-norm bound
follows with the explicit constant `C(ν)·(|a₀|+(1+ν)H)` (zero-mode
conservation from `CriticalMildZeroMode`, energy–graph split at the
singleton band `{0}`); that chain is re-derived below with the datum
hypotheses made explicit (the same proofs as
`PeriodicOffZeroGraphResidual`, whose terminal-bound theorem consumes
the datum hypothesis through the obligation itself).
-/

set_option autoImplicit false

noncomputable section

namespace Navier.Analysis.PeriodicGraphObligationDecomposition

open Set Navier MeasureTheory
open Navier.Analysis.ComplexLerayProjection
open Navier.Analysis.ComplexLerayNorm
open Navier.Analysis.CriticalMildSeries
open Navier.Analysis.CriticalMildWeightedBanach
open Navier.Analysis.CriticalMildHeatFlow
open Navier.Analysis.CriticalMildHeatFlowLinear
open Navier.Analysis.CriticalMildDuhamelBochner
open Navier.Analysis.CriticalMildPathIntegrand
open Navier.Analysis.CriticalMildSelfMap
open Navier.Analysis.CriticalMildPathFixedPoint
open Navier.Analysis.CriticalMildFullPositiveTimeRegularity
open Navier.Analysis.LeiLinCoerciveTerminal
open Navier.Analysis.ComplexFrequencyHeatLeray
open Navier.Analysis.PhysicalPeriodicGlobalControl
open Navier.Analysis.PhysicalPeriodicTotalEnergyControl
open Navier.Analysis.PeriodicGlobalCriticalControl
open Navier.Analysis.PhysicalPeriodicHighTailFlux
open Navier.Analysis.CriticalMildZeroMode

/-- **Gap piece 1** — a horizon- and radius-independent bound on the Dini
integral of the mild trajectory.  This is the quantitative form whose
finite-time versions are proved in
`CriticalMildFullPositiveTimeRegularity`; its uniformity in the
observation time is not established there (the explicit budget grows,
prefix term `b/(T−b)`) and is a verified literature gap: it is the
uniform-in-time integrability of the endpoint Dini density along
arbitrary-data mild charts. -/
def UniformDiniIntegralBound (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (B : ℝ) : Prop :=
  ∀ {T R : ℝ} (_hT : 0 < T)
    (u : ℝ → WeightedLatticeBanach) (_huc : Continuous u)
    (hu : ∀ s, LatticeDivergenceFree (u s))
    (_hR : 0 ≤ R) (_huR : ∀ s ∈ Set.Ioc (0 : ℝ) T, ‖u s‖ ≤ R)
    (_hmild : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) T),
      u s = criticalMildImage ν hν a u hu s hs.1),
    (∫ s in Set.Ioc 0 T, mildDiniDensity ν T u s) ≤ B

/-- **Gap piece 2** — a horizon- and radius-independent bound on the
terminal lattice norm: the uniform `B¹_{1,1}` a priori bound along
arbitrary-data mild charts.  The chart radius in the proved bounds
enters exactly through `ν⁻¹‖u T‖²`; this piece replaces it by a datum
constant.  No uniform `B¹_{1,1}` bound for arbitrary smooth periodic
data is known (it is weaker than the BKM endpoint but still beyond the
current literature) — a verified literature gap. -/
def UniformTerminalNormBound (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (B : ℝ) : Prop :=
  ∀ {T R : ℝ} (_hT : 0 < T)
    (u : ℝ → WeightedLatticeBanach) (_huc : Continuous u)
    (hu : ∀ s, LatticeDivergenceFree (u s))
    (_hR : 0 ≤ R) (_huR : ∀ s ∈ Set.Ioc (0 : ℝ) T, ‖u s‖ ≤ R)
    (_hmild : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) T),
      u s = criticalMildImage ν hν a u hu s hs.1),
    ‖u T‖ ≤ B

/-- The refined graph obligation: the same conclusion as
`PeriodicOffZeroGraphResidual.PeriodicPhysicalGraphObligation`, with the
datum hypotheses the `T = 0` chart forces made explicit
(divergence-free datum with finite half-generator moment — the class of
`ProblemStatements.PeriodicGlobalRegularity`, whose data are `C^∞`). -/
def RefinedPeriodicPhysicalGraphObligation (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (H : ℝ) : Prop :=
  LatticeDivergenceFree a →
  Summable (fun k : LatticeMode =>
    latticeModeSize k * ‖a k‖) →
  ∀ {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R),
    (∀ τ : Set.Icc (0 : ℝ) T, PhysicalAntiHermitian (u.1 τ)) →
    (∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1) →
    Summable (fun k : LatticeMode =>
      latticeModeSize k * ‖(u.1 ⟨T, ⟨hT, le_rfl⟩⟩) k‖) ∧
    heatHalfGeneratorMoment (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤ H

/-- Mode-wise contraction of the completed heat flow: the diagonal
heat–Leray multiplier has norm `≤ 1`, so every lattice coordinate
contracts. -/
theorem norm_weightedHeatFlow_apply_le
    (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (u : WeightedLatticeBanach) (m : LatticeMode) :
    ‖weightedHeatFlow ν t hν ht u m‖ ≤ ‖u m‖ := by
  rw [norm_apply_eq_weight_mul_amplitude, norm_apply_eq_weight_mul_amplitude]
  unfold weightedAmplitude
  rw [weightedLatticeCoefficient_weightedHeatFlow]
  exact mul_le_mul_of_nonneg_left
    (complexEuclideanNorm_complexFrequencyHeatLeray_le hν ht _ _)
    (add_nonneg zero_le_one (latticeModeSize_nonneg m))

/-- The half-generator moment of the heat flow is contracted by the
datum moment — the uniform-in-time heat bound needed near `T = 0`
(the `(νT)^{-1/2}` estimate of
`heatHalfGeneratorMoment_weightedHeatFlow_le` blows up there). -/
theorem heatHalfGeneratorMoment_weightedHeatFlow_contracted
    (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t)
    (u : WeightedLatticeBanach)
    (hu : Summable fun m : LatticeMode =>
      ‖complexFrequency (latticeFrequency m)‖ * ‖u m‖) :
    heatHalfGeneratorMoment (weightedHeatFlow ν t hν.le ht u) ≤
      heatHalfGeneratorMoment u := by
  unfold heatHalfGeneratorMoment
  refine Summable.tsum_le_tsum
    (fun m => mul_le_mul_of_nonneg_left
      (norm_weightedHeatFlow_apply_le ν t hν.le ht u m) (norm_nonneg _)) ?_ hu
  exact hu.of_nonneg_of_le
    (fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun m => mul_le_mul_of_nonneg_left
      (norm_weightedHeatFlow_apply_le ν t hν.le ht u m) (norm_nonneg _))

/-- The terminal-slice moment split for a mild trajectory: finiteness of
the moment plus the heat/Duhamel bookkeeping.  The heat part is kept as
the datum heat moment so both the `(νT)^{-1/2}` estimate and the
contraction can be consumed downstream. -/
theorem mildImage_terminal_moment_le
    (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (ha : LatticeDivergenceFree a)
    (u : ℝ → WeightedLatticeBanach) (huc : Continuous u)
    (hu : ∀ s, LatticeDivergenceFree (u s))
    {T R : ℝ} (hR : 0 ≤ R) (hT : 0 < T)
    (huR : ∀ s ∈ Set.Ioc (0 : ℝ) T, ‖u s‖ ≤ R)
    (hmild : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) T),
      u s = criticalMildImage ν hν a u hu s hs.1) :
    (Summable fun k : LatticeMode =>
      ‖complexFrequency (latticeFrequency k)‖ * ‖u T k‖) ∧
      heatHalfGeneratorMoment (u T) ≤
        heatHalfGeneratorMoment (weightedHeatFlow ν T hν.le hT.le a) +
          ((∫ s in Set.Ioc 0 T, mildDiniDensity ν T u s) + ν⁻¹ * ‖u T‖ ^ 2) := by
  have hD := criticalMildDuhamel_fullPositiveTime_graph ν hν a ha u huc hu hR hT huR hmild
  have hS := summable_halfGeneratorMoment_weightedHeatFlow ν T hν hT a ha
  have hTmem : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have hsplit : u T = weightedHeatFlow ν T hν.le hT.le a +
      criticalMildDuhamel ν hν u hu T := by
    rw [hmild T hTmem]
    rfl
  constructor
  · rw [hsplit]
    refine (hS.add hD.1).of_nonneg_of_le
      (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun k => ?_)
    change ‖complexFrequency (latticeFrequency k)‖ *
        ‖weightedHeatFlow ν T hν.le hT.le a k + criticalMildDuhamel ν hν u hu T k‖ ≤ _
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans_eq
      (mul_add _ _ _)
  · calc heatHalfGeneratorMoment (u T)
        = heatHalfGeneratorMoment (weightedHeatFlow ν T hν.le hT.le a +
            criticalMildDuhamel ν hν u hu T) := by rw [hsplit]
      _ ≤ heatHalfGeneratorMoment (weightedHeatFlow ν T hν.le hT.le a) +
            heatHalfGeneratorMoment (criticalMildDuhamel ν hν u hu T) :=
          heatHalfGeneratorMoment_add_le _ _ hS hD.1
      _ ≤ heatHalfGeneratorMoment (weightedHeatFlow ν T hν.le hT.le a) +
            ((∫ s in Set.Ioc 0 T, mildDiniDensity ν T u s) + ν⁻¹ * ‖u T‖ ^ 2) :=
          add_le_add le_rfl hD.2

/-- Chart form of the terminal-slice moment split: the chart trajectory
is fed into `mildImage_terminal_moment_le` through its clamp extension
(the extension agrees with the chart on the chart interval). -/
theorem chart_terminal_moment_le
    (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) (ha : LatticeDivergenceFree a)
    {T R : ℝ} (hT : 0 ≤ T) (hTpos : 0 < T) (u : CriticalMildPathBall T R)
    (hmild : ∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1) :
    (Summable fun k : LatticeMode =>
      ‖complexFrequency (latticeFrequency k)‖ * ‖(u.1 ⟨T, ⟨hT, le_rfl⟩⟩) k‖) ∧
      heatHalfGeneratorMoment (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤
        heatHalfGeneratorMoment (weightedHeatFlow ν T hν.le hT a) +
          ((∫ s in Set.Ioc 0 T,
              mildDiniDensity ν T (criticalMildPathExtension T hT u.1) s) +
            ν⁻¹ * ‖u.1 ⟨T, ⟨hT, le_rfl⟩⟩‖ ^ 2) := by
  have hendpoint : criticalMildPathExtension T hT u.1 T =
      u.1 ⟨T, ⟨hT, le_rfl⟩⟩ :=
    criticalMildPathExtension_apply T hT u.1 ⟨hT, le_rfl⟩
  have hhmild : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T),
      criticalMildPathExtension T hT u.1 s =
        criticalMildImage ν hν a (criticalMildPathExtension T hT u.1)
          (criticalMildPathBallExtension_divergenceFree hT u) s hs.1 := by
    intro s hs
    rw [criticalMildPathExtension_apply T hT u.1 hs]
    exact hmild ⟨s, hs⟩
  have hR : 0 ≤ R :=
    (norm_nonneg _).trans (criticalMildPathBall_norm_le u ⟨T, ⟨hT, le_rfl⟩⟩)
  have h := mildImage_terminal_moment_le ν hν a ha
    (criticalMildPathExtension T hT u.1)
    (continuous_criticalMildPathExtension T hT u.1)
    (criticalMildPathBallExtension_divergenceFree hT u)
    hR hTpos
    (fun s _ => criticalMildPathBallExtension_norm_le hT u s)
    hhmild
  rwa [hendpoint] at h

/-- The assembly: the two gap pieces plus the datum summability close
the refined obligation, with the explicit constant
`M(a) + ‖a‖ + B₁ + ν⁻¹B₂²`.  Large times use the `(νT)^{-1/2}` heat
estimate, small times the heat contraction; both meet at `νT = 1`. -/
theorem refinedGraphObligation_of_uniformDiniAndTerminalNorm
    (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach)
    (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hDini : UniformDiniIntegralBound ν hν a B₁)
    (hNorm : UniformTerminalNormBound ν hν a B₂) :
    RefinedPeriodicPhysicalGraphObligation ν hν a
      (heatHalfGeneratorMoment a + ‖a‖ + B₁ + ν⁻¹ * B₂ ^ 2) := by
  intro ha hsum T R hT u _hphys hmild
  rcases (le_iff_eq_or_lt.mp hT) with hT0 | hTpos
  · subst hT0
    have hzero : u.1 ⟨0, ⟨hT, le_rfl⟩⟩ = a := by
      have h0 := hmild ⟨0, ⟨hT, le_rfl⟩⟩
      exact h0.trans ((criticalMildImage_zero_nonlinear ν hν a _ _).trans
        (weightedHeatFlow_zero_of_divergenceFree ν hν.le a ha))
    refine ⟨?_, ?_⟩
    · rw [hzero]
      exact hsum
    · rw [hzero]
      have hnn : 0 ≤ ‖a‖ + B₁ + ν⁻¹ * B₂ ^ 2 := by positivity
      linarith [heatHalfGeneratorMoment_nonneg a]
  · obtain ⟨hsumT, hbound⟩ := chart_terminal_moment_le ν hν a ha hT hTpos u hmild
    refine ⟨hsumT, ?_⟩
    have hendpoint : criticalMildPathExtension T hT u.1 T =
        u.1 ⟨T, ⟨hT, le_rfl⟩⟩ :=
      criticalMildPathExtension_apply T hT u.1 ⟨hT, le_rfl⟩
    have hhmild : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T),
        criticalMildPathExtension T hT u.1 s =
          criticalMildImage ν hν a (criticalMildPathExtension T hT u.1)
            (criticalMildPathBallExtension_divergenceFree hT u) s hs.1 := by
      intro s hs
      rw [criticalMildPathExtension_apply T hT u.1 hs]
      exact hmild ⟨s, hs⟩
    have hR : 0 ≤ R :=
      (norm_nonneg _).trans (criticalMildPathBall_norm_le u ⟨T, ⟨hT, le_rfl⟩⟩)
    have hDiniT := hDini hTpos (criticalMildPathExtension T hT u.1)
      (continuous_criticalMildPathExtension T hT u.1)
      (criticalMildPathBallExtension_divergenceFree hT u)
      hR (fun s _ => criticalMildPathBallExtension_norm_le hT u s) hhmild
    have hNormT := hNorm hTpos (criticalMildPathExtension T hT u.1)
      (continuous_criticalMildPathExtension T hT u.1)
      (criticalMildPathBallExtension_divergenceFree hT u)
      hR (fun s _ => criticalMildPathBallExtension_norm_le hT u s) hhmild
    rw [hendpoint] at hNormT
    have hnormsq : ν⁻¹ * ‖u.1 ⟨T, ⟨hT, le_rfl⟩⟩‖ ^ 2 ≤ ν⁻¹ * B₂ ^ 2 :=
      mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) hB₂).2 hNormT) (inv_nonneg.mpr hν.le)
    by_cases hTge : 1 ≤ ν * T
    · have hsqrt : (1 : ℝ) ≤ Real.sqrt (ν * T) := Real.one_le_sqrt.mpr hTge
      have hinv : (Real.sqrt (ν * T))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt
      have hheatle : heatHalfGeneratorMoment
          (weightedHeatFlow ν T hν.le hT a) ≤ ‖a‖ := by
        refine (heatHalfGeneratorMoment_weightedHeatFlow_le ν T hν hTpos a ha).trans ?_
        calc (Real.sqrt (ν * T))⁻¹ * ‖a‖ ≤ 1 * ‖a‖ :=
              mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
          _ = ‖a‖ := one_mul _
      calc heatHalfGeneratorMoment (u.1 ⟨T, ⟨hT, le_rfl⟩⟩)
          ≤ heatHalfGeneratorMoment (weightedHeatFlow ν T hν.le hT a) +
              ((∫ s in Set.Ioc 0 T, mildDiniDensity ν T
                  (criticalMildPathExtension T hT u.1) s) +
                ν⁻¹ * ‖u.1 ⟨T, ⟨hT, le_rfl⟩⟩‖ ^ 2) := hbound
        _ ≤ ‖a‖ + (B₁ + ν⁻¹ * B₂ ^ 2) :=
            add_le_add hheatle (add_le_add hDiniT hnormsq)
        _ ≤ heatHalfGeneratorMoment a + ‖a‖ + B₁ + ν⁻¹ * B₂ ^ 2 := by
            have hnn := heatHalfGeneratorMoment_nonneg a
            linarith
    · have hheatle : heatHalfGeneratorMoment
          (weightedHeatFlow ν T hν.le hT a) ≤ heatHalfGeneratorMoment a :=
        heatHalfGeneratorMoment_weightedHeatFlow_contracted ν T hν hT a hsum
      calc heatHalfGeneratorMoment (u.1 ⟨T, ⟨hT, le_rfl⟩⟩)
          ≤ heatHalfGeneratorMoment (weightedHeatFlow ν T hν.le hT a) +
              ((∫ s in Set.Ioc 0 T, mildDiniDensity ν T
                  (criticalMildPathExtension T hT u.1) s) +
                ν⁻¹ * ‖u.1 ⟨T, ⟨hT, le_rfl⟩⟩‖ ^ 2) := hbound
        _ ≤ heatHalfGeneratorMoment a + (B₁ + ν⁻¹ * B₂ ^ 2) :=
            add_le_add hheatle (add_le_add hDiniT hnormsq)
        _ ≤ heatHalfGeneratorMoment a + ‖a‖ + B₁ + ν⁻¹ * B₂ ^ 2 := by
            have hnn := norm_nonneg a
            linarith

/-- The packaged remainder: the refined obligation for alternative B is
equivalent (modulo this lane's proved assembly, in the ⟸ direction) to
the conjunction of the two named gap bounds.  Either bound, proved in
the form stated (uniform over all mild charts of arbitrary data), would
be a major advance toward the periodic 3D problem; neither is claimed. -/
def UniformGraphMomentRemainder (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach) : Prop :=
  ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
    UniformDiniIntegralBound ν hν a B₁ ∧
    UniformTerminalNormBound ν hν a B₂

theorem refinedGraphObligation_of_uniformGraphMomentRemainder
    (ν : ℝ) (hν : 0 < ν)
    (a : WeightedLatticeBanach)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hDini : UniformDiniIntegralBound ν hν a B₁)
    (hNorm : UniformTerminalNormBound ν hν a B₂) :
    RefinedPeriodicPhysicalGraphObligation ν hν a
      (heatHalfGeneratorMoment a + ‖a‖ + B₁ + ν⁻¹ * B₂ ^ 2) :=
  refinedGraphObligation_of_uniformDiniAndTerminalNorm ν hν a B₁ B₂ hB₁ hB₂ hDini hNorm

/-- The extension of a physical chart is physical at every time:
clamped values are chart values (same proof as
`PeriodicOffZeroGraphResidual`, re-derived so this file stays
self-contained). -/
theorem physicalAntiHermitian_criticalMildPathExtension
    {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R)
    (hphys : ∀ τ : Set.Icc (0 : ℝ) T, PhysicalAntiHermitian (u.1 τ))
    (s : ℝ) :
    PhysicalAntiHermitian (criticalMildPathExtension T hT u.1 s) := by
  have hclamp : criticalMildPathExtension T hT u.1 s =
      u.1 (Set.projIcc (0 : ℝ) T hT s) := rfl
  rw [hclamp]
  exact hphys _

/-- Energy half of the terminal estimate for physical charts
(`PeriodicOffZeroGraphResidual` re-derived). -/
theorem offZeroSpectralEnergy_chart_terminal_le
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (ha : LatticeDivergenceFree a)
    {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R)
    (hphys : ∀ τ : Set.Icc (0 : ℝ) T, PhysicalAntiHermitian (u.1 τ))
    (hmild : ∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1) :
    offZeroSpectralEnergy (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤
      rawHighSpectralEnergy 0 a := by
  have hR : 0 ≤ R :=
    (norm_nonneg (u.1 ⟨T, ⟨hT, le_rfl⟩⟩)).trans
      (criticalMildPathBall_norm_le u ⟨T, ⟨hT, le_rfl⟩⟩)
  have hendpoint : criticalMildPathExtension T hT u.1 T =
      u.1 ⟨T, ⟨hT, le_rfl⟩⟩ :=
    criticalMildPathExtension_apply T hT u.1 ⟨hT, le_rfl⟩
  have hhmild : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T),
      criticalMildPathExtension T hT u.1 s =
        criticalMildImage ν hν a
          (criticalMildPathExtension T hT u.1)
          (criticalMildPathBallExtension_divergenceFree hT u) s hs.1 := by
    intro s hs
    rw [criticalMildPathExtension_apply T hT u.1 hs]
    exact hmild ⟨s, hs⟩
  have h := mild_offZeroEnergy_le_initial ν hν a ha
    (criticalMildPathExtension T hT u.1)
    (continuous_criticalMildPathExtension T hT u.1)
    (criticalMildPathBallExtension_divergenceFree hT u)
    (physicalAntiHermitian_criticalMildPathExtension hT u hphys)
    hR ⟨hT, le_rfl⟩
    (fun s _ => criticalMildPathBallExtension_norm_le hT u s)
    hhmild
  rwa [hendpoint] at h

/-- The off-zero amplitude energy of any field is summable
(`PeriodicOffZeroGraphResidual` re-derived). -/
theorem summable_offZero_amplitudeSq (u : WeightedLatticeBanach) :
    Summable (fun k : LatticeMode => amplitudeOffZero u k ^ 2) := by
  refine (summable_rawSpectralEnergyDensity u).of_nonneg_of_le
    (fun k => sq_nonneg _) (fun k => ?_)
  by_cases hk : k = 0
  · simp [amplitudeOffZero, hk, rawSpectralEnergyDensity]
    exact sq_nonneg _
  · simp [amplitudeOffZero, hk, rawSpectralEnergyDensity]

/-- The off-zero mixed quantity at the terminal slice of a physical chart
is bounded by `(1 + ν) * H` (`PeriodicOffZeroGraphResidual`
re-derived): the energy input cancels exactly at the singleton band
`{0}`. -/
theorem offZeroMixed_chart_terminal_le
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (ha : LatticeDivergenceFree a)
    {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R)
    (hphys : ∀ τ : Set.Icc (0 : ℝ) T, PhysicalAntiHermitian (u.1 τ))
    (hmild : ∀ τ : Set.Icc (0 : ℝ) T,
      u.1 τ = criticalMildImage ν hν a
        (criticalMildPathExtension T hT u.1)
        (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1)
    {H : ℝ}
    (hsumHalf : Summable (fun k : LatticeMode =>
      latticeModeSize k * ‖(u.1 ⟨T, ⟨hT, le_rfl⟩⟩) k‖))
    (hHalfBound : heatHalfGeneratorMoment (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤ H) :
    offZeroMixedCriticalQty ν (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤ (1 + ν) * H := by
  have hnn : 0 ≤ rawHighSpectralEnergy 0 a := by
    unfold rawHighSpectralEnergy
    refine tsum_nonneg fun k => ?_
    split_ifs
    · exact sq_nonneg _
    · exact le_refl 0
  have henergy : offZeroSpectralEnergy (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤
      Real.sqrt (rawHighSpectralEnergy 0 a) ^ 2 := by
    rw [Real.sq_sqrt hnn]
    exact offZeroSpectralEnergy_chart_terminal_le ν hν a ha hT u hphys hmild
  have hsplit := offZeroMixedCriticalQty_le_energy_halfGenerator_split
    ν (Real.sqrt (rawHighSpectralEnergy 0 a)) H 1 hν.le
    (Real.sqrt_nonneg _) one_pos ({0} : Finset LatticeMode)
    (fun k hk => one_le_latticeModeSize_of_ne_zero
      (Finset.mem_singleton.not.mp hk))
    (u.1 ⟨T, ⟨hT, le_rfl⟩⟩)
    (summable_offZero_amplitudeSq _)
    henergy hsumHalf hHalfBound
  have hK : Real.sqrt
      (∑ k ∈ ({0} : Finset LatticeMode),
        ((latticeModeSize k)⁻¹ + ν * latticeModeSize k) ^ 2) *
        Real.sqrt (rawHighSpectralEnergy 0 a) +
      ((1 : ℝ)⁻¹ ^ 3 + ν * (1 : ℝ)⁻¹) * H = (1 + ν) * H := by
    simp [latticeModeSize_zero]
  rwa [hK] at hsplit

/-- Physical-chart form of the off-zero terminal bound from the refined
graph obligation (constant `(1 + ν) * H`). -/
theorem physicalOffZeroTerminalBound_of_refined
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (ha : LatticeDivergenceFree a)
    (hsum : Summable (fun k : LatticeMode => latticeModeSize k * ‖a k‖))
    (H : ℝ)
    (href : RefinedPeriodicPhysicalGraphObligation ν hν a H) :
    ∀ {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R),
      (∀ τ : Set.Icc (0 : ℝ) T, PhysicalAntiHermitian (u.1 τ)) →
      (∀ τ : Set.Icc (0 : ℝ) T,
        u.1 τ = criticalMildImage ν hν a
          (criticalMildPathExtension T hT u.1)
          (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1) →
      offZeroMixedCriticalQty ν (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤ (1 + ν) * H := by
  intro T R hT u hphys hmild
  obtain ⟨hsumHalf, hHalfBound⟩ := href ha hsum hT u hphys hmild
  exact offZeroMixed_chart_terminal_le ν hν a ha hT u hphys hmild
    hsumHalf hHalfBound

/-- … and hence the physical terminal critical-norm bound
`C(ν) · (|a₀| + (1 + ν)H)`, consuming exact zero-mode conservation.
This is the exact constant the obligation was isolated to produce. -/
theorem criticalMildPhysicalTerminalNormBound_of_refined
    (ν : ℝ) (hν : 0 < ν) (a : WeightedLatticeBanach)
    (ha : LatticeDivergenceFree a)
    (hsum : Summable (fun k : LatticeMode => latticeModeSize k * ‖a k‖))
    (H : ℝ)
    (href : RefinedPeriodicPhysicalGraphObligation ν hν a H) :
    ∀ {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R),
      (∀ τ : Set.Icc (0 : ℝ) T, PhysicalAntiHermitian (u.1 τ)) →
      (∀ τ : Set.Icc (0 : ℝ) T,
        u.1 τ = criticalMildImage ν hν a
          (criticalMildPathExtension T hT u.1)
          (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1) →
      ‖u.1 ⟨T, ⟨hT, le_rfl⟩⟩‖ ≤
        coerciveConstant ν * (weightedAmplitude a 0 + (1 + ν) * H) := by
  have hoff : ∀ {T R : ℝ} (hT : 0 ≤ T) (u : CriticalMildPathBall T R),
      (∀ τ : Set.Icc (0 : ℝ) T, PhysicalAntiHermitian (u.1 τ)) →
      (∀ τ : Set.Icc (0 : ℝ) T,
        u.1 τ = criticalMildImage ν hν a
          (criticalMildPathExtension T hT u.1)
          (criticalMildPathBallExtension_divergenceFree hT u) τ.1 τ.2.1) →
      offZeroMixedCriticalQty ν (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤ (1 + ν) * H :=
    physicalOffZeroTerminalBound_of_refined ν hν a ha hsum H href
  intro T R hT u hphys hmild
  have hmix : mixedCriticalQty ν (u.1 ⟨T, ⟨hT, le_rfl⟩⟩) ≤
      weightedAmplitude a 0 + (1 + ν) * H := by
    rw [mixedCriticalQty_eq_zero_amplitude_add_offZero,
      criticalMildChart_terminal_zero_amplitude_eq_initial ν hν a hT u hmild]
    exact add_le_add (le_refl _) (hoff hT u hphys hmild)
  exact (norm_weightedLattice_le_of_mixed hν _).trans
    (mul_le_mul_of_nonneg_left hmix (coerciveConstant_pos hν).le)

#print axioms Navier.Analysis.PeriodicGraphObligationDecomposition.norm_weightedHeatFlow_apply_le
#print axioms Navier.Analysis.PeriodicGraphObligationDecomposition.heatHalfGeneratorMoment_weightedHeatFlow_contracted
#print axioms Navier.Analysis.PeriodicGraphObligationDecomposition.mildImage_terminal_moment_le
#print axioms Navier.Analysis.PeriodicGraphObligationDecomposition.chart_terminal_moment_le
#print axioms Navier.Analysis.PeriodicGraphObligationDecomposition.refinedGraphObligation_of_uniformDiniAndTerminalNorm
#print axioms Navier.Analysis.PeriodicGraphObligationDecomposition.refinedGraphObligation_of_uniformGraphMomentRemainder
#print axioms Navier.Analysis.PeriodicGraphObligationDecomposition.physicalAntiHermitian_criticalMildPathExtension
#print axioms Navier.Analysis.PeriodicGraphObligationDecomposition.offZeroSpectralEnergy_chart_terminal_le
#print axioms Navier.Analysis.PeriodicGraphObligationDecomposition.summable_offZero_amplitudeSq
#print axioms Navier.Analysis.PeriodicGraphObligationDecomposition.offZeroMixed_chart_terminal_le
#print axioms Navier.Analysis.PeriodicGraphObligationDecomposition.physicalOffZeroTerminalBound_of_refined
#print axioms Navier.Analysis.PeriodicGraphObligationDecomposition.criticalMildPhysicalTerminalNormBound_of_refined

end Navier.Analysis.PeriodicGraphObligationDecomposition
