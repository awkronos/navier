/-
Original work, lane MF-NAVIER-OPEN (campaign MATH-FULLSOLVE-0101, 2027-01-01).

# The potential half of transport T2, and the unconditional BKM rate bound

`BKMEnvBoundedSchedule.vorticityRateBound_aB_of_stageZero` leaves
`VorticityRateBound (uSel aB)` conditional on two stage-zero slice rows.  The
direct row is `BKMEnvStageZeroDirect.stageZeroDirectRow_aB`.  The potential row
`hA0` asks for jets of order `≤ 2` of the cut stage of

  `selectedPotentialStages 0 = finalPotential + initialPotential`

at EVERY spatial point, and the repository has no jet bound for
`TailGaugePotential.finalPotential` near the endpoint `(1, 0)`: only its curl
`FinalSlowBase.velocity` is controlled there
(`ActualBaseVelocityBounds.velocity_finite_rate`).

This module does not prove `hA0` in that format.  It proves the statement the
format was a sufficient condition for — the cylinder-sup power bound `hA` of
`BKMEnvBoundedSchedule.vorticityRateBound_aB_of_cylSums` — by splitting the
late strip `[3/4, 1) × supportCylinder` into two regions.

* **Near the endpoint** (`near_rate`).  On a past neighbourhood of `(1, 0)`
  both cutoffs are identically one, so `cutVelocity (ASum aB)` is
  `FinalSlowBase.velocity + curl initialPotential + curl (positive sum)`, and
  its curl is bounded by the endpoint rate of the base VELOCITY (order one),
  the `PhysicalJets` bound of the initial potential and the `_free` envelope of
  the positive-stage sum.  No jet of `finalPotential` is used.
* **Away from the endpoint** (`far_bound`).  The rest of the strip lies in a
  compact set avoiding `(1, 0)`, on which the jets of `finalPotential` are
  bounded by a constant (`AwayExtensionBounds`, from
  `TailGaugePotential.finalPotential_awayExtensions`); the Leibniz rule for the
  two cutoffs and the same two other inputs finish.

`vorticityRateBound_aB` is then unconditional, and so are both divergence
statements for the constructed forced field `uSel aB`.

SCOPE.  `uSel aB` is the compactly supported velocity of the constructed FORCED
candidate on the bounded schedule `aB`.  Nothing here concerns unforced
Navier–Stokes, and alternatives A and B remain open.
-/
import Navier.Analysis.BKMEnvStageZeroDirect
import Navier.Construction.AwayExtensionBounds
import Navier.Construction.InitializedPhysicalBackground

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff
open Navier Navier.Analysis.BKMVorticityIntegralDivergence
open Navier.Analysis.BKMProfileGronwallPair Navier.Analysis.BKMProfileRateBound
open Navier.Construction ProblemStatement SpatialCurl
open Navier.Construction.CorrectionInitialization
open Navier.Construction.CorrectionInitialization.ActualPrimary
open Navier.Analysis.BKMEnvAxis
open Navier.Analysis.BKMEnvBoundedSchedule

namespace Navier.Analysis.BKMEnvStageZeroPotential

local notation "qh" => PhysicalWaveSum.physicalQ h
local notation "Cyl" => (SpatialLocalization.supportCylinder : Set ProblemStatement.Space)
local notation "Fin0" => TailGaugePotential.finalPotential certificate modulation upper budgetSel
local notation "Ini0" => ActualCandidateAssembly.initialPotential budgetSel thresholdSel
local notation "Vel0" => FinalSlowBase.velocity certificate modulation upper budgetSel
local notation "SplusA" =>
  SolenoidalDiagonal.potentialSum (fun j => (aB j : ℝ)) (PhysicalWaveSum.physicalQ h)
    (CutStageEstimates.positiveStages ActualCandidateAssembly.selectedPotentialStages)
local notation "Stage0A" =>
  SolenoidalDiagonal.cutStage (fun j => (aB j : ℝ)) (PhysicalWaveSum.physicalQ h)
    ActualCandidateAssembly.selectedPotentialStages 0
local notation "smulL" =>
  (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] ProblemStatement.Space →L[ℝ] ProblemStatement.Space)

/-! ## Rate producers for an arbitrary filter -/

/-- A `PhysicalJets` record gives a finite jet rate at orders `≤ 2` along any
filter that eventually stays in the record's validity region.  The logarithmic
factor is absorbed into one `q` power (`BKMEnvStageZeroDirect.logAbsorb`). -/
theorem finiteRate_of_physicalJets {f : SpaceTime → ProblemStatement.Space} {qbig : ℝ}
    (J : GermEndpointInputs.PhysicalJets h qbig f) {l : Filter SpaceTime}
    (hl : ∀ᶠ w in l, w ∈ CutStageEstimates.physicalSublevel h qbig ∧ |w.1| ≤ 1 ∧ qh w ≤ 1) :
    ∃ L : ℝ, 0 ≤ L ∧ DiagonalResidual.FiniteJetRate l qh f 2 (-L) := by
  have hh := outgoing.data.h_pos
  have hh1 := outgoing.data.h_lt_half
  have hq01 : ∀ᶠ w in l, 0 < qh w ∧ qh w ≤ 1 :=
    hl.mono fun w hw => ⟨PhysicalWaveSum.physicalQ_pos hh hh1 hw.1.1, hw.2.2⟩
  have key : ∀ m : ℕ, ∃ L : ℝ, 0 ≤ L ∧ DiagonalResidual.JetRate l qh f m (-L) := by
    intro m
    obtain ⟨C, p, e, hb⟩ := J.bound m
    obtain ⟨C'', hC'', hlog⟩ :=
      BKMEnvStageZeroDirect.logAbsorb (P := max p 0) (le_max_right _ _)
    refine ⟨max 0 (1 - e), le_max_left _ _,
      ⟨|C| * C'', mul_nonneg (abs_nonneg _) hC'', ?_⟩⟩
    filter_upwards [hl] with w hw
    have hq0 : 0 < qh w := PhysicalWaveSum.physicalQ_pos hh hh1 hw.1.1
    have hq1 : qh w ≤ 1 := hw.2.2
    have hlog1 : (1 : ℝ) ≤ 1 + |Real.log (qh w)| := le_add_of_nonneg_right (abs_nonneg _)
    have hlog0 : (0 : ℝ) ≤ 1 + |Real.log (qh w)| := le_trans zero_le_one hlog1
    calc ‖iteratedFDeriv ℝ m f w‖
        ≤ C * (1 + |Real.log (qh w)|) ^ p * qh w ^ e := hb w hw.1 hw.2.1 hq1
      _ ≤ |C| * (1 + |Real.log (qh w)|) ^ (max p 0) * qh w ^ e := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq0.le _)
          exact mul_le_mul (le_abs_self C)
            (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _))
            (Real.rpow_nonneg hlog0 _) (abs_nonneg _)
      _ ≤ |C| * (C'' * qh w ^ (-1 : ℝ)) * qh w ^ e := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq0.le _)
          exact mul_le_mul_of_nonneg_left (hlog (qh w) hq0 hq1) (abs_nonneg _)
      _ = |C| * C'' * qh w ^ (e - 1) := by
          rw [show e - 1 = (-1 : ℝ) + e by ring, Real.rpow_add hq0]
          ring
      _ ≤ |C| * C'' * qh w ^ (-(max 0 (1 - e))) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) hC'')
          exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1
            (by have := le_max_right (0 : ℝ) (1 - e); linarith)
  obtain ⟨L0, hL0, h0⟩ := key 0
  obtain ⟨L1, hL1, h1⟩ := key 1
  obtain ⟨L2, hL2, h2⟩ := key 2
  refine ⟨L0 + L1 + L2, by linarith, ?_⟩
  apply DiagonalResidual.finiteJetRate_of_jetRate (hq01.mono fun _ hx => hx.1)
  intro m hm
  interval_cases m
  · exact h0.weaken hq01 (by linarith)
  · exact h1.weaken hq01 (by linarith)
  · exact h2.weaken hq01 (by linarith)

/-- The composed `q`-cutoff loses at most two `q` powers at orders `≤ 2`. -/
theorem finiteRate_cutoff {a : ℝ} (ha : 0 ≤ a) {l : Filter SpaceTime}
    (hl : ∀ᶠ w in l, w ∈ PhysicalWaveSum.preterminal ∧ qh w ≤ 1) :
    DiagonalResidual.FiniteJetRate l qh
      (fun z => SmoothCutoffs.scaledCutoff a (qh z)) 2 (-2) := by
  have hh := outgoing.data.h_pos
  have hh1 := outgoing.data.h_lt_half
  apply DiagonalResidual.finiteJetRate_of_jetRate
    (hl.mono fun w hw => PhysicalWaveSum.physicalQ_pos hh hh1 hw.1)
  intro m hm
  obtain ⟨C, hC, hc⟩ := CutStageEstimates.physical_cutoff_jet_bound hh hh1 m
  refine ⟨C, hC.le, ?_⟩
  filter_upwards [hl] with w hw
  have hq0 : 0 < qh w := PhysicalWaveSum.physicalQ_pos hh hh1 hw.1
  refine (hc a ha w hw.1 hw.2).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  apply Real.rpow_le_rpow_of_exponent_ge hq0 hw.2
  have hm' : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  linarith

/-! ## Smoothness inventory -/

private theorem sublevel_subset_past :
    CutStageEstimates.physicalSublevel h qbigSel ⊆ BaseResidual.past :=
  fun _ hw => ⟨hw.1, mem_univ _⟩

private theorem sublevel_open : IsOpen (CutStageEstimates.physicalSublevel h qbigSel) :=
  CutStageEstimates.physicalSublevel_open outgoing.data.h_pos outgoing.data.h_lt_half qbigSel

private theorem fin0_smooth_sub :
    ContDiffOn ℝ ∞ Fin0 (CutStageEstimates.physicalSublevel h qbigSel) :=
  (TailGaugePotential.finalPotential_smooth certificate modulation upper budgetSel).mono
    sublevel_subset_past

private theorem vel0_smooth_sub :
    ContDiffOn ℝ ∞ Vel0 (CutStageEstimates.physicalSublevel h qbigSel) :=
  (FinalSlowBase.velocity_smooth certificate modulation upper budgetSel).mono
    sublevel_subset_past

private theorem ini0_smooth_sub :
    ContDiffOn ℝ ∞ Ini0 (CutStageEstimates.physicalSublevel h qbigSel) :=
  ActualCandidateAssembly.initialPotential_smooth budgetSel thresholdSel

private theorem splus_smooth_sub :
    ContDiffOn ℝ ∞ SplusA (CutStageEstimates.physicalSublevel h qbigSel) :=
  positivePotentialSum_aB_contDiffOn.mono fun _ hw => hw.1

/-- The `PhysicalJets` record of the initial potential correction at the
selected cap: the actual initial wave plus the initial stream mean. -/
theorem ini0_physicalJets : GermEndpointInputs.PhysicalJets h qbigSel Ini0 :=
  (GermEndpointInputs.actual_initial_potential_jets budgetSel thresholdSel
    (ActualCandidateConstruction.firstBand budgetSel thresholdSel)
    (ActualCandidateConstruction.firstBand_four _ _) le_rfl).congr
    outgoing.data.h_pos outgoing.data.h_lt_half (fun _ _ => rfl)

/-- The stage-zero cut stage, displayed as a bilinear pairing of the `q`-cutoff
with `finalPotential + initialPotential`. -/
private theorem stage0A_eq :
    Stage0A = fun x => smulL (SmoothCutoffs.scaledCutoff (aB 0 : ℝ) (qh x)) (Fin0 x + Ini0 x) := by
  funext x
  rfl

private theorem aB0_ge_one : (1 : ℝ) ≤ (aB 0 : ℝ) := by
  exact_mod_cast aB_selected.1

private theorem aB0_pos : (0 : ℝ) < (aB 0 : ℝ) := lt_of_lt_of_le zero_lt_one aB0_ge_one

/-! ## The cut-curl-curl consumer -/

/-- **From jets of the potential to the curl of the cut velocity.**  On a set
of late points over the support cylinder, a finite jet rate of order `2` for a
preterminally smooth potential `P` gives the same rate (order `0`) for
`spatialCurl (cutVelocity P)`: the spatial cutoff has bounded jets on the
compact strip, and each spatial curl costs one jet order. -/
theorem curlCut_rate {S : Set SpaceTime}
    (hS : ∀ w ∈ S, w.1 ∈ Icc (3 / 4 : ℝ) 1 ∧ w.1 < 1 ∧ w.2 ∈ Cyl)
    {P : VelocityField} (hP : ContDiffOn ℝ ∞ P PhysicalWaveSum.preterminal) {r : ℝ}
    (hr : DiagonalResidual.FiniteJetRate (𝓟 S) qh P 2 r) :
    DiagonalResidual.FiniteJetRate (𝓟 S) qh
      (spatialCurl (SpatialLocalization.cutVelocity P)) 0 (0 + r) := by
  have hh := outgoing.data.h_pos
  have hh1 := outgoing.data.h_lt_half
  have hχ : ContDiff ℝ ∞ (fun z : SpaceTime => SpatialLocalization.spatialCutoff z.2) :=
    SpatialLocalization.spatialCutoff_contDiff.comp contDiff_snd
  have hK : IsCompact (Icc (3 / 4 : ℝ) 1 ×ˢ Cyl) :=
    isCompact_Icc.prod SpatialLocalization.isCompact_supportCylinder
  have rχ : DiagonalResidual.FiniteJetRate (𝓟 S) qh
      (fun z : SpaceTime => SpatialLocalization.spatialCutoff z.2) 2 0 :=
    BaseResidual.finiteRate_compact hχ hK
      (eventually_principal.mpr fun w hw => ⟨(hS w hw).1, (hS w hw).2.2⟩) 2
  have hlU : ∀ᶠ z in 𝓟 S, z ∈ PhysicalWaveSum.preterminal :=
    eventually_principal.mpr fun w hw => (hS w hw).2.1
  have hq : ∀ᶠ z in 𝓟 S, 0 < qh z :=
    eventually_principal.mpr fun w hw =>
      PhysicalWaveSum.physicalQ_pos hh hh1 (hS w hw).2.1
  have rcut0 := BaseResidual.finiteRate_bilinear rχ hr PhysicalWaveSum.preterminal_open hlU hq
      hχ.contDiffOn hP smulL
  have rcut : DiagonalResidual.FiniteJetRate (𝓟 S) qh
      (SpatialLocalization.cutPotential P) (1 + 1) (0 + r) := rcut0
  have hcutsm : ContDiffOn ℝ ∞ (SpatialLocalization.cutPotential P)
      PhysicalWaveSum.preterminal := hχ.contDiffOn.smul hP
  have r1 : DiagonalResidual.FiniteJetRate (𝓟 S) qh
      (SpatialLocalization.cutVelocity P) (0 + 1) (0 + r) :=
    BaseResidual.spatialCurl_finiteRate PhysicalWaveSum.preterminal_open hlU hcutsm rcut
  have hvsm : ContDiffOn ℝ ∞ (SpatialLocalization.cutVelocity P)
      PhysicalWaveSum.preterminal :=
    InitializedPhysicalBackground.spatialCurl_smoothOn PhysicalWaveSum.preterminal_open hcutsm
  exact BaseResidual.spatialCurl_finiteRate PhysicalWaveSum.preterminal_open hlU hvsm r1

/-! ## Near the endpoint -/

/-- **The endpoint rate of the cut vorticity.**  Along the past endpoint filter
at `(1, 0)` the curl of `cutVelocity (ASum aB)` has a finite negative-power
rate in `physicalQ h`.  Only the base VELOCITY is differentiated. -/
theorem near_rate :
    ∃ L : ℝ, 0 ≤ L ∧ DiagonalResidual.FiniteJetRate ActualBaseVelocityBounds.endpoint qh
      (spatialCurl (SpatialLocalization.cutVelocity (ASum aB))) 0 (-L) := by
  have hh := outgoing.data.h_pos
  have hh1 := outgoing.data.h_lt_half
  have hpast : ∀ᶠ z in ActualBaseVelocityBounds.endpoint, z ∈ PhysicalWaveSum.preterminal :=
    ActualBaseVelocityBounds.endpoint_past
  have hq01 : ∀ᶠ z in ActualBaseVelocityBounds.endpoint, 0 < qh z ∧ qh z ≤ 1 :=
    ActualBaseVelocityBounds.endpoint_q_small hh hh1
  have hsub : ∀ᶠ z in ActualBaseVelocityBounds.endpoint,
      z ∈ CutStageEstimates.physicalSublevel h qbigSel :=
    InitializedPhysicalBackground.endpoint_sublevel hh hh1
      (ActualCandidateConstruction.qbig_pos budgetSel thresholdSel)
  have hcpos : (0 : ℝ) < 1 / (2 * (aB 0 : ℝ)) := by
    have := aB0_pos
    positivity
  have hsub2 : ∀ᶠ z in ActualBaseVelocityBounds.endpoint,
      z ∈ CutStageEstimates.physicalSublevel h (1 / (2 * (aB 0 : ℝ))) :=
    InitializedPhysicalBackground.endpoint_sublevel hh hh1 hcpos
  have hplat : ∀ᶠ z in ActualBaseVelocityBounds.endpoint,
      z.2 ∈ SpatialLocalization.plateau := by
    have hmem : (Prod.snd : SpaceTime → ProblemStatement.Space) ⁻¹' SpatialLocalization.plateau ∈
        𝓝 ((1 : ℝ), (0 : ProblemStatement.Space)) :=
      continuous_snd.continuousAt.preimage_mem_nhds
        (SpatialLocalization.isOpen_plateau.mem_nhds SpatialLocalization.zero_mem_plateau)
    exact nhdsWithin_le_nhds hmem
  have htpos : ∀ᶠ z in ActualBaseVelocityBounds.endpoint, (0 : ℝ) < z.1 := by
    have hmem : (Prod.fst : SpaceTime → ℝ) ⁻¹' Ioi (0 : ℝ) ∈
        𝓝 ((1 : ℝ), (0 : ProblemStatement.Space)) :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by norm_num))
    exact nhdsWithin_le_nhds hmem
  -- the three input rates
  have hV : DiagonalResidual.FiniteJetRate ActualBaseVelocityBounds.endpoint qh Vel0 1
      (-ActualBaseVelocityBounds.heatLoss 1) :=
    ActualBaseVelocityBounds.velocity_finite_rate certificate modulation upper budgetSel 1
  obtain ⟨LI, hLI, hI⟩ := finiteRate_of_physicalJets ini0_physicalJets
    (l := ActualBaseVelocityBounds.endpoint) (by
      filter_upwards [hsub, hpast, htpos, hq01] with z hz1 hz2 hz3 hz4
      have hz2' : z.1 < 1 := hz2
      exact ⟨hz1, abs_le.mpr ⟨by linarith, hz2'.le⟩, hz4.2⟩)
  obtain ⟨c₁, β, hc₁, hβ, henv⟩ := negPowerEnvelope_aB_potential_free
  have hS : DiagonalResidual.FiniteJetRate ActualBaseVelocityBounds.endpoint qh SplusA
      (1 + 1) (-β) :=
    ⟨c₁, hc₁.le, hpast.mono fun w hw m hm => henv m hm w hw⟩
  have hI' : DiagonalResidual.FiniteJetRate ActualBaseVelocityBounds.endpoint qh Ini0
      (1 + 1) (-LI) := hI
  -- one curl each
  have hI1 : DiagonalResidual.FiniteJetRate ActualBaseVelocityBounds.endpoint qh
      (spatialCurl Ini0) 1 (-LI) :=
    BaseResidual.spatialCurl_finiteRate sublevel_open hsub ini0_smooth_sub hI'
  have hS1 : DiagonalResidual.FiniteJetRate ActualBaseVelocityBounds.endpoint qh
      (spatialCurl SplusA) 1 (-β) :=
    BaseResidual.spatialCurl_finiteRate PhysicalWaveSum.preterminal_open hpast
      positivePotentialSum_aB_contDiffOn hS
  have hL0 : 0 ≤ ActualBaseVelocityBounds.heatLoss 1 :=
    ActualBaseVelocityBounds.heatLoss_nonneg 1
  set L : ℝ := ActualBaseVelocityBounds.heatLoss 1 + LI + β with hLdef
  have hcI : ContDiffOn ℝ ∞ (spatialCurl Ini0) (CutStageEstimates.physicalSublevel h qbigSel) :=
    InitializedPhysicalBackground.spatialCurl_smoothOn sublevel_open ini0_smooth_sub
  have hcS : ContDiffOn ℝ ∞ (spatialCurl SplusA)
      (CutStageEstimates.physicalSublevel h qbigSel) :=
    InitializedPhysicalBackground.spatialCurl_smoothOn sublevel_open splus_smooth_sub
  have hVI : DiagonalResidual.FiniteJetRate ActualBaseVelocityBounds.endpoint qh
      (fun x => Vel0 x + spatialCurl Ini0 x) 1 (-L) :=
    BaseResidual.finiteRate_add
      (BaseResidual.finiteRate_weaken hV hq01 (by linarith))
      (BaseResidual.finiteRate_weaken hI1 hq01 (by linarith))
      sublevel_open hsub vel0_smooth_sub hcI
  have hG : DiagonalResidual.FiniteJetRate ActualBaseVelocityBounds.endpoint qh
      (fun x => (Vel0 x + spatialCurl Ini0 x) + spatialCurl SplusA x) 1 (-L) :=
    BaseResidual.finiteRate_add hVI
      (BaseResidual.finiteRate_weaken hS1 hq01 (by linarith))
      sublevel_open hsub (vel0_smooth_sub.add hcI) hcS
  -- the open set on which both cutoffs are one
  set UN : Set SpaceTime :=
    (CutStageEstimates.physicalSublevel h qbigSel ∩
      CutStageEstimates.physicalSublevel h (1 / (2 * (aB 0 : ℝ)))) ∩
      (Prod.snd : SpaceTime → ProblemStatement.Space) ⁻¹' SpatialLocalization.plateau
    with hUNdef
  have hUNopen : IsOpen UN :=
    (sublevel_open.inter
      (CutStageEstimates.physicalSublevel_open hh hh1 (1 / (2 * (aB 0 : ℝ))))).inter
      (SpatialLocalization.isOpen_plateau.preimage continuous_snd)
  have hUNev : ∀ᶠ z in ActualBaseVelocityBounds.endpoint, z ∈ UN := by
    filter_upwards [hsub, hsub2, hplat] with z hz1 hz2 hz3
    exact ⟨⟨hz1, hz2⟩, hz3⟩
  have hEq : EqOn (fun x => (Vel0 x + spatialCurl Ini0 x) + spatialCurl SplusA x)
      (SpatialLocalization.cutVelocity (ASum aB)) UN := by
    intro w hw
    obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hw
    have hpre : w ∈ PhysicalWaveSum.preterminal := hw1.1
    have hqc : ContinuousAt qh w := (PhysicalWaveSum.physicalQ_smoothAt hh hh1 hpre).continuousAt
    have hqpos : 0 < qh w := PhysicalWaveSum.physicalQ_pos hh hh1 hpre
    have hqlt : qh w < 1 / (2 * (aB 0 : ℝ)) := hw2.2
    have habs : |(aB 0 : ℝ) * qh w| < 1 / 2 := by
      rw [abs_of_pos (mul_pos aB0_pos hqpos)]
      calc (aB 0 : ℝ) * qh w < (aB 0 : ℝ) * (1 / (2 * (aB 0 : ℝ))) :=
            mul_lt_mul_of_pos_left hqlt aB0_pos
        _ = 1 / 2 := by
            have hne : (aB 0 : ℝ) ≠ 0 := aB0_pos.ne'
            rw [mul_one_div, mul_comm (2 : ℝ) _, ← div_div, div_self hne]
    have hcut1 : ∀ᶠ z in 𝓝 w, SmoothCutoffs.scaledCutoff (aB 0 : ℝ) (qh z) = 1 :=
      hqc.tendsto.eventually (SmoothCutoffs.scaledCutoff_eventually_one habs)
    have hgerm : SpatialLocalization.cutPotential (ASum aB) =ᶠ[𝓝 w]
        fun z => (Fin0 z + Ini0 z) + SplusA z := by
      filter_upwards [SpatialLocalization.cutPotential_eventuallyEq (ASum aB) hw3,
        MixedDiagonalSchedule.physical_initial_split_germ hh hh1 aB_selected.2.2.2.1
          ActualCandidateAssembly.selectedPotentialStages hpre, hcut1] with z hz1 hz2 hz3
      calc SpatialLocalization.cutPotential (ASum aB) z = ASum aB z := hz1
        _ = Stage0A z + SplusA z := hz2
        _ = (Fin0 z + Ini0 z) + SplusA z := by
            show SmoothCutoffs.scaledCutoff (aB 0 : ℝ) (qh z) •
                ActualCandidateAssembly.selectedPotentialStages 0 z + SplusA z = _
            rw [hz3, one_smul]
            rfl
    have h1 : SpatialLocalization.cutVelocity (ASum aB) w =
        spatialCurl (fun z => (Fin0 z + Ini0 z) + SplusA z) w :=
      SolenoidalDiagonal.spatialCurl_eq_of_eventuallyEq hgerm
    have h2 : spatialCurl (fun z => (Fin0 z + Ini0 z) + SplusA z) w =
        spatialCurl (fun z => Fin0 z + Ini0 z) w + spatialCurl SplusA w :=
      InitializedPhysicalBackground.spatialCurl_add_on sublevel_open
        (fin0_smooth_sub.add ini0_smooth_sub) splus_smooth_sub hw1
    have h3 : spatialCurl (fun z => Fin0 z + Ini0 z) w =
        spatialCurl Fin0 w + spatialCurl Ini0 w :=
      InitializedPhysicalBackground.spatialCurl_add_on sublevel_open
        fin0_smooth_sub ini0_smooth_sub hw1
    have h4 : spatialCurl Fin0 w = Vel0 w :=
      TailGaugePotential.finalPotential_sameCurl certificate modulation upper budgetSel hpre
    show (Vel0 w + spatialCurl Ini0 w) + spatialCurl SplusA w =
      SpatialLocalization.cutVelocity (ASum aB) w
    rw [h1, h2, h3, h4]
  have hcv : DiagonalResidual.FiniteJetRate ActualBaseVelocityBounds.endpoint qh
      (SpatialLocalization.cutVelocity (ASum aB)) (0 + 1) (-L) :=
    BaseResidual.finiteRate_congr_on hG hUNopen hUNev hEq
  have hGsm : ContDiffOn ℝ ∞ (fun x => (Vel0 x + spatialCurl Ini0 x) + spatialCurl SplusA x)
      UN :=
    ((vel0_smooth_sub.add hcI).add hcS).mono fun _ hw => hw.1.1
  have hcvsm : ContDiffOn ℝ ∞ (SpatialLocalization.cutVelocity (ASum aB)) UN :=
    hGsm.congr fun w hw => (hEq hw).symm
  exact ⟨L, by linarith,
    BaseResidual.spatialCurl_finiteRate hUNopen hUNev hcvsm hcv⟩

/-! ## Away from the endpoint -/

/-- **The far half.**  Off an open neighbourhood `N₀` of the endpoint `(1, 0)`
the curl of `cutVelocity (ASum aB)` is bounded on the late strip over the
support cylinder by a negative power of the remaining time. -/
theorem far_bound {N₀ : Set SpaceTime} (hN₀ : IsOpen N₀)
    (h10 : ((1 : ℝ), (0 : ProblemStatement.Space)) ∈ N₀) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ t ∈ Ico (3 / 4 : ℝ) 1, ∀ x ∈ Cyl, (t, x) ∉ N₀ →
      ‖spatialCurl (SpatialLocalization.cutVelocity (ASum aB)) (t, x)‖ ≤
        C * (1 - t) ^ (-L) := by
  have hh := outgoing.data.h_pos
  have hh1 := outgoing.data.h_lt_half
  set K : Set SpaceTime := (Icc (3 / 4 : ℝ) 1 ×ˢ Cyl) \ N₀ with hKdef
  have hKc : IsCompact K :=
    (isCompact_Icc.prod SpatialLocalization.isCompact_supportCylinder).diff hN₀
  obtain ⟨MF, hMF, hfin⟩ :=
    AwayExtensionBounds.exists_jet_bound_le_two_of_awayExtensions
      (f := Fin0)
      (TailGaugePotential.finalPotential_smooth certificate modulation upper budgetSel)
      (TailGaugePotential.finalPotential_awayExtensions certificate modulation upper budgetSel)
      hKc (fun z hz => hz.1.1.2) (fun hmem => hmem.2 h10)
  obtain ⟨c₁, β, hc₁, hβ, henv⟩ := negPowerEnvelope_aB_potential_free
  have hgap : 1 / (aB 0 : ℝ) < qbigSel := aB_selected.2.2.2.2.2.1 0
  have hPsm : ContDiffOn ℝ ∞ (ASum aB) PhysicalWaveSum.preterminal :=
    aB_selected.2.2.2.2.2.2.1.potential
  -- the region where the `q`-cutoff can be nonzero
  set S1 : Set SpaceTime := {w | w ∈ K ∧ w.1 < 1 ∧ (aB 0 : ℝ) * qh w ≤ 1} with hS1def
  -- the region where the stage-zero cut stage has a zero germ
  set S2 : Set SpaceTime := {w | w ∈ K ∧ w.1 < 1 ∧ 1 < (aB 0 : ℝ) * qh w} with hS2def
  have hS1q : ∀ w ∈ S1, 0 < qh w ∧ qh w ≤ 1 ∧
      w ∈ CutStageEstimates.physicalSublevel h qbigSel ∧ |w.1| ≤ 1 := by
    intro w hw
    have hpre : w ∈ PhysicalWaveSum.preterminal := hw.2.1
    have hq0 : 0 < qh w := PhysicalWaveSum.physicalQ_pos hh hh1 hpre
    have hqle : qh w ≤ 1 / (aB 0 : ℝ) := (le_div_iff₀' aB0_pos).mpr hw.2.2
    have hq1 : qh w ≤ 1 := hqle.trans (div_le_one_of_le₀ aB0_ge_one (Nat.cast_nonneg _))
    have ht34 : (3 / 4 : ℝ) ≤ w.1 := hw.1.1.1.1
    have ht1 : w.1 < 1 := hw.2.1
    exact ⟨hq0, hq1, ⟨hpre, hqle.trans_lt hgap⟩, abs_le.mpr ⟨by linarith, ht1.le⟩⟩
  have hl1sub : ∀ᶠ w in 𝓟 S1, w ∈ CutStageEstimates.physicalSublevel h qbigSel :=
    eventually_principal.mpr fun w hw => (hS1q w hw).2.2.1
  have hl1q01 : ∀ᶠ w in 𝓟 S1, 0 < qh w ∧ qh w ≤ 1 :=
    eventually_principal.mpr fun w hw => ⟨(hS1q w hw).1, (hS1q w hw).2.1⟩
  -- `finalPotential`: bounded jets on `S1`
  have rFin : DiagonalResidual.FiniteJetRate (𝓟 S1) qh Fin0 2 0 := by
    refine ⟨MF, hMF, eventually_principal.mpr fun w hw m hm => ?_⟩
    rw [Real.rpow_zero, mul_one]
    exact hfin w hw.1 hw.2.1 m hm
  -- `initialPotential`: the `PhysicalJets` rate on `S1`
  obtain ⟨LI, hLI, rIni⟩ := finiteRate_of_physicalJets ini0_physicalJets (l := 𝓟 S1)
    (eventually_principal.mpr fun w hw =>
      ⟨(hS1q w hw).2.2.1, (hS1q w hw).2.2.2, (hS1q w hw).2.1⟩)
  have rA0 : DiagonalResidual.FiniteJetRate (𝓟 S1) qh (fun x => Fin0 x + Ini0 x) 2 (-LI) :=
    BaseResidual.finiteRate_add
      (BaseResidual.finiteRate_weaken rFin hl1q01 (by linarith)) rIni
      sublevel_open hl1sub fin0_smooth_sub ini0_smooth_sub
  have rCut : DiagonalResidual.FiniteJetRate (𝓟 S1) qh
      (fun z => SmoothCutoffs.scaledCutoff (aB 0 : ℝ) (qh z)) 2 (-2) :=
    finiteRate_cutoff aB0_pos.le
      (eventually_principal.mpr fun w hw => ⟨hw.2.1, (hS1q w hw).2.1⟩)
  have hcutSmooth : ContDiffOn ℝ ∞
      (fun y => SmoothCutoffs.scaledCutoff (aB 0 : ℝ) (qh y))
      (CutStageEstimates.physicalSublevel h qbigSel) :=
    (SmoothCutoffs.scaledCutoff_contDiff _).comp_contDiffOn
      (fun w hw => (PhysicalWaveSum.physicalQ_smoothAt hh hh1 hw.1).contDiffWithinAt)
  have rS00 := BaseResidual.finiteRate_bilinear rCut rA0 sublevel_open hl1sub
      (hl1q01.mono fun _ hx => hx.1) hcutSmooth (fin0_smooth_sub.add ini0_smooth_sub) smulL
  have rS0 : DiagonalResidual.FiniteJetRate (𝓟 S1) qh Stage0A 2 (-2 + -LI) := by
    rw [stage0A_eq]
    exact rS00
  obtain ⟨C0, hC0, hb0⟩ := rS0
  have hb0' := eventually_principal.mp hb0
  -- the raw sum on `S1`
  have rP1 : DiagonalResidual.FiniteJetRate (𝓟 S1) qh (ASum aB) 2 (-(2 + LI + β)) := by
    refine ⟨C0 + c₁, by linarith, eventually_principal.mpr fun w hw m hm => ?_⟩
    have hpre : w ∈ PhysicalWaveSum.preterminal := hw.2.1
    have hq0 : 0 < qh w := (hS1q w hw).1
    have hq1 : qh w ≤ 1 := (hS1q w hw).2.1
    have hsplit := norm_potentialSum_aB_le_split
      (A := ActualCandidateAssembly.selectedPotentialStages)
      selectedPotentialStages_smooth_physicalSublevel (k := m) hpre
      (hb0' w hw m hm) (henv m hm w hpre)
    refine hsplit.trans ?_
    rw [add_mul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith)) hC0
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith)) hc₁.le
  -- the raw sum on `S2`: the stage-zero cut stage has a zero germ
  have rP2 : DiagonalResidual.FiniteJetRate (𝓟 S2) qh (ASum aB) 2 (-β) := by
    refine ⟨c₁, hc₁.le, eventually_principal.mpr fun w hw m hm => ?_⟩
    have hpre : w ∈ PhysicalWaveSum.preterminal := hw.2.1
    have hzero := CutStageEstimates.cut_product_eventually_zero
      (PhysicalWaveSum.physicalQ_smoothAt hh hh1 hpre).continuousAt
      (ActualCandidateAssembly.selectedPotentialStages 0) (aB 0 : ℝ) hw.2.2
    have hjet : iteratedFDeriv ℝ m Stage0A w =
        iteratedFDeriv ℝ m (fun _ : SpaceTime => (0 : ProblemStatement.Space)) w :=
      (SolenoidalDiagonal.iteratedFDeriv_eventuallyEq hzero m).self_of_nhds
    rw [iteratedFDeriv_ASum_aB_split m hpre, hjet, iteratedFDeriv_fun_zero, Pi.zero_apply,
      zero_add]
    exact henv m hm w hpre
  have hSstrip : ∀ {S : Set SpaceTime}, (∀ w ∈ S, w ∈ K ∧ w.1 < 1) →
      ∀ w ∈ S, w.1 ∈ Icc (3 / 4 : ℝ) 1 ∧ w.1 < 1 ∧ w.2 ∈ Cyl :=
    fun hS w hw => ⟨(hS w hw).1.1.1, (hS w hw).2, (hS w hw).1.1.2⟩
  obtain ⟨CA, hCA, hbA⟩ := curlCut_rate (S := S1) (hSstrip (S := S1) fun w hw => ⟨hw.1, hw.2.1⟩) hPsm rP1
  obtain ⟨CB, hCB, hbB⟩ := curlCut_rate (S := S2) (hSstrip (S := S2) fun w hw => ⟨hw.1, hw.2.1⟩) hPsm rP2
  have hbA' := eventually_principal.mp hbA
  have hbB' := eventually_principal.mp hbB
  refine ⟨CA + CB, 2 + LI + β, by linarith, by linarith, fun t ht x hx hnot => ?_⟩
  have hK : ((t, x) : SpaceTime) ∈ K := ⟨⟨⟨ht.1, ht.2.le⟩, hx⟩, hnot⟩
  have h1t : (0 : ℝ) < 1 - t := by linarith [ht.2]
  have h1t1 : 1 - t ≤ 1 := by linarith [ht.1]
  have h1tq : 1 - t ≤ qh (t, x) :=
    BKMProfileEnvelope.one_sub_le_physicalQ hh hh1 ht.2 x
  have hrp : 0 ≤ (1 - t) ^ (-(2 + LI + β)) := Real.rpow_nonneg h1t.le _
  by_cases hc : (aB 0 : ℝ) * qh (t, x) ≤ 1
  · have hb := hbA' (t, x) ⟨hK, ht.2, hc⟩ 0 le_rfl
    rw [norm_iteratedFDeriv_zero, zero_add] at hb
    calc ‖spatialCurl (SpatialLocalization.cutVelocity (ASum aB)) (t, x)‖
        ≤ CA * qh (t, x) ^ (-(2 + LI + β)) := hb
      _ ≤ CA * (1 - t) ^ (-(2 + LI + β)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos h1t h1tq (by linarith)) hCA
      _ ≤ (CA + CB) * (1 - t) ^ (-(2 + LI + β)) :=
          mul_le_mul_of_nonneg_right (by linarith) hrp
  · have hc' : 1 < (aB 0 : ℝ) * qh (t, x) := lt_of_not_ge hc
    have hb := hbB' (t, x) ⟨hK, ht.2, hc'⟩ 0 le_rfl
    rw [norm_iteratedFDeriv_zero, zero_add] at hb
    calc ‖spatialCurl (SpatialLocalization.cutVelocity (ASum aB)) (t, x)‖
        ≤ CB * qh (t, x) ^ (-β) := hb
      _ ≤ CB * (1 - t) ^ (-β) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos h1t h1tq (by linarith)) hCB
      _ ≤ CB * (1 - t) ^ (-(2 + LI + β)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge h1t h1t1 (by linarith)) hCB
      _ ≤ (CA + CB) * (1 - t) ^ (-(2 + LI + β)) :=
          mul_le_mul_of_nonneg_right (by linarith) hrp

/-! ## The cylinder-sup row and the unconditional rate bound -/

/-- **Pointwise power bound on the whole late strip.**  The curl of
`cutVelocity (ASum aB)` is bounded on `[3/4, 1) × supportCylinder` by a
negative power of the remaining time. -/
theorem cylCurl_pointwise :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ t ∈ Ico (3 / 4 : ℝ) 1, ∀ x ∈ Cyl,
      ‖spatialCurl (SpatialLocalization.cutVelocity (ASum aB)) (t, x)‖ ≤
        C * (1 - t) ^ (-L) := by
  have hh := outgoing.data.h_pos
  have hh1 := outgoing.data.h_lt_half
  obtain ⟨LN, hLN, CN, hCN, hev⟩ := near_rate
  have hq01 := ActualBaseVelocityBounds.endpoint_q_small hh hh1
  have hboth : {z : SpaceTime | (∀ m ≤ 0,
      ‖iteratedFDeriv ℝ m (spatialCurl (SpatialLocalization.cutVelocity (ASum aB))) z‖ ≤
        CN * qh z ^ (-LN)) ∧ (0 < qh z ∧ qh z ≤ 1)} ∈
      𝓝[SpacetimeEndpoint.openPast 1] ((1 : ℝ), (0 : ProblemStatement.Space)) :=
    hev.and hq01
  obtain ⟨N₀, hN₀open, h10, hsubN⟩ := mem_nhdsWithin.mp hboth
  obtain ⟨CF, LF, hCF, hLF, hfar⟩ := far_bound hN₀open h10
  refine ⟨CN + CF, LN + LF, by linarith, by linarith, fun t ht x hx => ?_⟩
  have h1t : (0 : ℝ) < 1 - t := by linarith [ht.2]
  have h1t1 : 1 - t ≤ 1 := by linarith [ht.1]
  have hrp : 0 ≤ (1 - t) ^ (-(LN + LF)) := Real.rpow_nonneg h1t.le _
  by_cases hmem : ((t, x) : SpaceTime) ∈ N₀
  · obtain ⟨hb, hq0, _⟩ := hsubN ⟨hmem, ⟨ht.2, mem_univ _⟩⟩
    have hb0 := hb 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at hb0
    have h1tq : 1 - t ≤ qh (t, x) :=
      BKMProfileEnvelope.one_sub_le_physicalQ hh hh1 ht.2 x
    calc ‖spatialCurl (SpatialLocalization.cutVelocity (ASum aB)) (t, x)‖
        ≤ CN * qh (t, x) ^ (-LN) := hb0
      _ ≤ CN * (1 - t) ^ (-LN) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos h1t h1tq (by linarith)) hCN
      _ ≤ CN * (1 - t) ^ (-(LN + LF)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge h1t h1t1 (by linarith)) hCN
      _ ≤ (CN + CF) * (1 - t) ^ (-(LN + LF)) :=
          mul_le_mul_of_nonneg_right (by linarith) hrp
  · calc ‖spatialCurl (SpatialLocalization.cutVelocity (ASum aB)) (t, x)‖
        ≤ CF * (1 - t) ^ (-LF) := hfar t ht x hx hmem
      _ ≤ CF * (1 - t) ^ (-(LN + LF)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge h1t h1t1 (by linarith)) hCF
      _ ≤ (CN + CF) * (1 - t) ^ (-(LN + LF)) :=
          mul_le_mul_of_nonneg_right (by linarith) hrp

/-- Raising the rate on the late strip: `0 < 1 - t ≤ 1`. -/
private theorem strip_exponent_le {c : ℝ} (hc : 0 ≤ c) {b b' : ℝ} (hbb : b ≤ b')
    {t : ℝ} (ht : t ∈ Ico (3 / 4 : ℝ) 1) :
    c * (1 - t) ^ (-b) ≤ c * (1 - t) ^ (-b') :=
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (by linarith [ht.2]) (by linarith [ht.1])
      (by linarith)) hc

/-- **The vorticity-rate estimate for the constructed forced field, with no
remaining hypothesis.**  `VorticityRateBound (uSel aB)`: the peak-vorticity
profile of the compactly supported velocity of the bounded-schedule candidate
satisfies `V u t ≤ C₂ · exp (∫₀ᵗ V u)` on `[0, 1)`. -/
theorem vorticityRateBound_aB : VorticityRateBound (uSel aB) := by
  obtain ⟨CA, LA, hCA, hLA, hptA⟩ := cylCurl_pointwise
  obtain ⟨β0, d0, hd0, hrowB⟩ := BKMEnvStageZeroDirect.stageZeroDirectRow_aB
  obtain ⟨d₁, βB, hd₁, hβB, henvB⟩ := negPowerEnvelope_aB_direct_free
  set β : ℝ := max LA (max β0 βB) with hβdef
  have hLAβ : LA ≤ β := le_max_left _ _
  have hβ0β : β0 ≤ β := (le_max_left _ _).trans (le_max_right _ _)
  have hβBβ : βB ≤ β := (le_max_right _ _).trans (le_max_right _ _)
  have ht₀ : (3 / 4 : ℝ) ∈ Ico (3 / 4 : ℝ) (1 : ℝ) := ⟨le_rfl, by norm_num⟩
  -- the direct raw slice-jet envelope at the common rate
  have hjetB := rawJetsBSum_of_splitJets (β := β) (c₀ := d0) (c₁ := d₁) (t₀ := 3 / 4)
    (fun t ht k hk x => (hrowB t ht k hk x).trans (strip_exponent_le hd0 hβ0β ht))
    (fun t ht k hk x =>
      (BKMEnvCut.norm_iteratedFDeriv_slice_le
        (f := SolenoidalDiagonal.potentialSum (fun j => (aB j : ℝ))
          (PhysicalWaveSum.physicalQ h)
          (CutStageEstimates.positiveStages ActualCandidateAssembly.selectedDirectStages))
        PhysicalWaveSum.preterminal_open positiveDirectSum_aB_contDiffOn
        t (fun _ => ht.2) x k).trans
        ((negPowerEnvelope_to_stripJetBound (t₀ := 3 / 4) hβB hd₁.le henvB t ht k hk x).trans
          (strip_exponent_le hd₁.le hβBβ ht)))
  have hcB : 0 ≤ (2 : ℝ) * ‖curlLinear‖ * BKMEnvCut.cutJetBound * (d0 + d₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
      BKMEnvCut.cutJetBound_nonneg) (by linarith)
  refine vorticityRateBound_aB_of_cylSums (β := β) hCA hcB ht₀ ?_ ?_
  · intro t ht
    have hbound : 0 ≤ CA * (1 - t) ^ (-β) :=
      mul_nonneg hCA (Real.rpow_nonneg (by linarith [ht.2]) _)
    refine Real.iSup_le (fun x => Real.iSup_le (fun hx => ?_) hbound) hbound
    exact (hptA t ht x hx).trans (strip_exponent_le hCA hLAβ ht)
  · intro t ht
    exact BKMEnvCut.cutPotential_cylSup_le_rawJets
      ⟨(show (0 : ℝ) ≤ 3 / 4 by norm_num).trans ht.1, ht.2⟩
      (BSum_aB_slice_smooth ht.2) (by linarith) (hjetB t ht)

/-- **The vorticity integral of the constructed forced field is unbounded.**
No `B` bounds `∫₀ᵗ V (uSel aB)` on `[0, 1)`. -/
theorem vorticity_integral_divergence_aB :
    ¬ ∃ B : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∫ s in (0 : ℝ)..t, V (uSel aB) s ≤ B := by
  obtain ⟨forcing, hc⟩ := aB_candidate
  exact vorticity_integral_divergence_of_rate_bound
    (R3CompactCandidate.of_localized_fields hc) vorticityRateBound_aB

/-- **The BKM vorticity integral of the constructed forced field diverges.**
`∫⁻ t in [0, 1], ofReal (V (uSel aB) t) = ⊤`, unconditionally. -/
theorem lintegral_vorticity_divergence_aB :
    ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (V (uSel aB) t) = ⊤ := by
  obtain ⟨forcing, hc⟩ := aB_candidate
  exact lintegral_vorticity_integral_divergence_of_rate_bound
    (R3CompactCandidate.of_localized_fields hc) vorticityRateBound_aB

end Navier.Analysis.BKMEnvStageZeroPotential

#print axioms Navier.Analysis.BKMEnvStageZeroPotential.near_rate
#print axioms Navier.Analysis.BKMEnvStageZeroPotential.far_bound
#print axioms Navier.Analysis.BKMEnvStageZeroPotential.cylCurl_pointwise
#print axioms Navier.Analysis.BKMEnvStageZeroPotential.vorticityRateBound_aB
#print axioms Navier.Analysis.BKMEnvStageZeroPotential.vorticity_integral_divergence_aB
#print axioms Navier.Analysis.BKMEnvStageZeroPotential.lintegral_vorticity_divergence_aB
