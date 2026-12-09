/-
Transport T2, direct half: the stage-zero slice-jet row `hB0` of
`BKMEnvBoundedSchedule.vorticityRateBound_aB_of_stageZero` at the selected
schedule `aB`, discharged from the actual initial angular family.

`selectedDirectStages 0` is definitionally the initial direct field
`ActualCandidateAssembly.initialDirect`, which is the angular field of the
actual initial angular family `ActualMeanPhysicalData.initialAngularFamily`.
That family has a genuine `PhysicalJets` bound (`GermEndpointInputs.
initial_direct_jets`): its jets on the physical sublevel are bounded by a
constant times a logarithmic factor times a power of `physicalQ h`.  The cut
product `scaledCutoff (aB 0) (physicalQ h) • initialDirect` is then bounded by
Leibniz (`CutStageEstimates.smul_jet_bound`) with the cutoff jets from
`physical_cutoff_jet_bound`; past `1 / (aB 0)` the cut field has a zero germ
(`cut_product_eventually_zero`), so those jets are exactly zero.  The
logarithmic factor is absorbed into one extra `q` power, and `1 - t ≤
physicalQ h` repoints the result at the remaining-time base.  The slice leg
is `BKMEnvCut.norm_iteratedFDeriv_slice_le` with the preterminal smoothness
of the `aB` cut stage (`cutStage_aB_contDiffOn`).

The potential half `hA0` is NOT discharged here: it needs the same bound for
`selectedPotentialStages 0 = finalPotential + initialPotential`, and no
`PhysicalJets` bound for `TailGaugePotential.finalPotential` exists in the
library (only endpoint-filter `JetRate` bounds for its curl).  This file is
exactly one of the composer's two named rows.
-/
import Navier.Analysis.BKMEnvBoundedSchedule
import Navier.Analysis.BKMProfileEnvelope
import Navier.Construction.GermEndpointInputs
import Navier.Construction.DiagonalScale

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff
open Navier.Construction ProblemStatement
open Navier.Construction.CorrectionInitialization
open Navier.Construction.CorrectionInitialization.ActualPrimary
open Navier.Analysis.BKMEnvAxis
open Navier.Analysis.BKMEnvBoundedSchedule

namespace Navier.Analysis.BKMEnvStageZeroDirect

/-- Logarithmic absorption: `(1 + |log q|)^P ≤ C'' · q⁻¹` on `(0, 1]`.
From `tendsto_logPowerWeight` at `r = 1` (the weight tends to `0` at `0⁺`,
hence is at most `1` near `0`) and monotonicity on `[δ, 1]`. -/
theorem logAbsorb {P : ℝ} (hP : 0 ≤ P) :
    ∃ C'' : ℝ, 0 ≤ C'' ∧ ∀ q : ℝ, 0 < q → q ≤ 1 →
      (1 + |Real.log q|) ^ P ≤ C'' * q ^ (-1 : ℝ) := by
  have hT := Navier.Construction.DiagonalScale.tendsto_logPowerWeight (1 : ℝ) P (1 : ℝ)
    (by norm_num : (0 : ℝ) < 1)
  have h1 : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      Navier.Construction.DiagonalScale.logPowerWeight (1 : ℝ) P (1 : ℝ) q ∈
        Metric.closedBall (0 : ℝ) 1 :=
    hT.eventually (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)
  rw [eventually_nhdsWithin_iff] at h1
  rw [Metric.eventually_nhds_iff] at h1
  obtain ⟨ε, hε, hε1⟩ := h1
  refine ⟨max 1 ((1 + |Real.log (min ε 1)|) ^ P), by positivity, ?_⟩
  intro q hq0 hq1
  by_cases hqδ : q < min ε 1
  · have hmem : Navier.Construction.DiagonalScale.logPowerWeight (1 : ℝ) P (1 : ℝ) q ∈
        Metric.closedBall (0 : ℝ) 1 := by
      apply hε1
      · rw [Real.dist_eq, sub_zero, abs_of_pos hq0]
        exact lt_of_lt_of_le hqδ (min_le_left _ _)
      · exact hq0
    have hqw : (1 + |Real.log q|) ^ P * q ≤ 1 := by
      have hnn : (0 : ℝ) ≤ (1 + |Real.log q|) ^ P * q := by
        apply mul_nonneg (Real.rpow_nonneg (by positivity) _) hq0.le
      have hle : |Navier.Construction.DiagonalScale.logPowerWeight (1 : ℝ) P (1 : ℝ) q| ≤ 1 := by
        simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hmem
      have hle1 : Navier.Construction.DiagonalScale.logPowerWeight (1 : ℝ) P (1 : ℝ) q ≤ 1 :=
        (le_abs_self _).trans hle
      have hqa : Navier.Construction.DiagonalScale.logPowerWeight (1 : ℝ) P (1 : ℝ) q =
          (1 + |Real.log q|) ^ P * q := by
        rw [Navier.Construction.DiagonalScale.logPowerWeight]
        simp only [one_mul, Real.rpow_one]
      rwa [hqa] at hle1
    have hqdel : (1 + |Real.log q|) ^ P ≤ q ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← one_div]
      exact (le_div_iff₀ hq0).mpr hqw
    calc
      (1 + |Real.log q|) ^ P ≤ q ^ (-1 : ℝ) := hqdel
      _ ≤ max 1 ((1 + |Real.log (min ε 1)|) ^ P) * q ^ (-1 : ℝ) := by
          nth_rewrite 1 [← one_mul (q ^ (-1 : ℝ))]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hq0.le _)
  · have hδq : min ε 1 ≤ q := le_of_not_gt hqδ
    have hδpos : (0 : ℝ) < min ε 1 := lt_min hε zero_lt_one
    have hlog : (1 + |Real.log q|) ^ P ≤ (1 + |Real.log (min ε 1)|) ^ P := by
      apply Real.rpow_le_rpow
      · positivity
      · have h1' : Real.log q ≤ 0 := Real.log_nonpos hq0.le hq1
        have h2' : Real.log (min ε 1) ≤ 0 :=
          Real.log_nonpos hδpos.le (min_le_right _ _)
        have h3' : Real.log (min ε 1) ≤ Real.log q :=
          Real.log_le_log hδpos hδq
        have e1 : |Real.log q| = - Real.log q := abs_of_nonpos h1'
        have e2 : |Real.log (min ε 1)| = - Real.log (min ε 1) := abs_of_nonpos h2'
        rw [e1, e2]
        linarith
      · exact hP
    have hqinv : (1 : ℝ) ≤ q ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      exact (one_le_inv₀ hq0).mpr hq1
    calc
      (1 + |Real.log q|) ^ P ≤ (1 + |Real.log (min ε 1)|) ^ P := hlog
      _ ≤ max 1 ((1 + |Real.log (min ε 1)|) ^ P) := le_max_right _ _
      _ ≤ max 1 ((1 + |Real.log (min ε 1)|) ^ P) * q ^ (-1 : ℝ) := by
          nth_rewrite 1 [← mul_one (max 1 ((1 + |Real.log (min ε 1)|) ^ P))]
          exact mul_le_mul_of_nonneg_left hqinv (by positivity)

/-- The spacetime form of the direct stage-zero row: jets of the `aB` cut
stage of `selectedDirectStages 0` on the late strip, bounded by a constant
times the remaining-time negative power. -/
theorem stageZeroDirect_spacetime_aB :
    ∃ β0 c0 : ℝ, 0 ≤ c0 ∧ ∀ t ∈ Ico (3 / 4 : ℝ) 1, ∀ m ≤ 2,
      ∀ x : ProblemStatement.Space,
        ‖iteratedFDeriv ℝ m
          (SolenoidalDiagonal.cutStage (fun j => (aB j : ℝ)) (PhysicalWaveSum.physicalQ h)
            ActualCandidateAssembly.selectedDirectStages 0) (t, x)‖ ≤
            c0 * (1 - t) ^ (-β0) := by
  have h1a0 : 1 ≤ aB 0 := aB_selected.1
  have hposa : ∀ j, 0 < aB j := aB_selected.2.1
  have hgap : ∀ j, 1 / (aB j : ℝ) < qbigSel := aB_selected.2.2.2.2.2.1
  have haB0 : (1 : ℝ) ≤ (aB 0 : ℝ) := by exact_mod_cast h1a0
  have haB0pos : (0 : ℝ) < (aB 0 : ℝ) := by exact_mod_cast hposa 0
  -- The stage-0 direct field is the actual initial angular family field.
  have hA0id : ActualCandidateAssembly.selectedDirectStages 0 =
      (ActualMeanPhysicalData.initialAngularFamily ActualCandidateConstruction.selectedBudget
        ActualCandidateConstruction.selectedThreshold
        (ActualCandidateConstruction.firstBand ActualCandidateConstruction.selectedBudget
          ActualCandidateConstruction.selectedThreshold)).angularField := by
    have e1 : ActualCandidateAssembly.selectedDirectStages 0 =
        ActualCandidateAssembly.initialDirect ActualCandidateConstruction.selectedBudget
          ActualCandidateConstruction.selectedThreshold := by
      show ActualCandidateAssembly.directStages ActualCandidateConstruction.selectedBudget
          ActualCandidateConstruction.selectedThreshold
          ActualCandidateConstruction.selectedThreshold_geometry 0 = _
      exact ActualCandidateAssembly.directStages_zero _ _ _
    have e2 : ActualCandidateAssembly.initialDirect ActualCandidateConstruction.selectedBudget
          ActualCandidateConstruction.selectedThreshold =
        DirectAngularDiagonal.angularField
          (ActualCandidateAssembly.initialDirectData
            ActualCandidateConstruction.selectedBudget
            ActualCandidateConstruction.selectedThreshold).scalar :=
      (ActualCandidateAssembly.initialDirectData_field _ _).symm
    have e3 : DirectAngularDiagonal.angularField
          (ActualCandidateAssembly.initialDirectData
            ActualCandidateConstruction.selectedBudget
            ActualCandidateConstruction.selectedThreshold).scalar =
        (ActualMeanPhysicalData.initialAngularFamily
          ActualCandidateConstruction.selectedBudget
          ActualCandidateConstruction.selectedThreshold
          (ActualCandidateConstruction.firstBand ActualCandidateConstruction.selectedBudget
            ActualCandidateConstruction.selectedThreshold)).angularField :=
      ActualMeanStageData.initialAngularData_field _ _ _ _ le_rfl
    exact e1.trans (e2.trans e3)
  -- Its `PhysicalJets` bound at `qbigSel`.
  have hJ : GermEndpointInputs.PhysicalJets h qbigSel
      ((ActualMeanPhysicalData.initialAngularFamily ActualCandidateConstruction.selectedBudget
        ActualCandidateConstruction.selectedThreshold
        (ActualCandidateConstruction.firstBand ActualCandidateConstruction.selectedBudget
          ActualCandidateConstruction.selectedThreshold)).angularField) :=
    GermEndpointInputs.initial_direct_jets ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold
      (ActualCandidateConstruction.firstBand ActualCandidateConstruction.selectedBudget
        ActualCandidateConstruction.selectedThreshold)
      (ActualCandidateConstruction.firstBand_four _ _) le_rfl
  obtain ⟨C0, p0, e0, hb0⟩ := hJ.bound 0
  obtain ⟨C1, p1, e1, hb1⟩ := hJ.bound 1
  obtain ⟨C2, p2, e2, hb2⟩ := hJ.bound 2
  set Cmax : ℝ := max (max |C0| |C1|) |C2| with hCmax
  set pmax : ℝ := max (max p0 p1) p2 with hpmax
  set P' : ℝ := max pmax 0 with hP'
  set emin : ℝ := min (min e0 e1) e2 with hemin
  have hCmax0 : (0 : ℝ) ≤ Cmax := le_trans (abs_nonneg _) (le_max_right _ _)
  have hP'0 : (0 : ℝ) ≤ P' := le_max_right _ _
  have hp0 : p0 ≤ P' := le_trans (le_max_of_le_left (le_max_left _ _)) (le_max_left _ _)
  have hp1 : p1 ≤ P' :=
    le_trans (le_trans (le_max_right p0 p1) (le_max_left (max p0 p1) p2))
      (le_max_left (max (max p0 p1) p2) 0)
  have hp2 : p2 ≤ P' := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC0 : |C0| ≤ Cmax := le_max_of_le_left (le_max_left _ _)
  have hC1 : |C1| ≤ Cmax := le_max_of_le_left (le_max_right |C0| |C1|)
  have hC2 : |C2| ≤ Cmax := le_max_right _ _
  have he0 : emin ≤ e0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have he1 : emin ≤ e1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have he2 : emin ≤ e2 := min_le_right _ _
  -- One common raw bound at orders `≤ 2` on the sublevel.
  have hraw : ∀ r ≤ 2, ∀ w ∈ CutStageEstimates.physicalSublevel h qbigSel,
      |w.1| ≤ 1 → PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ r
        ((ActualMeanPhysicalData.initialAngularFamily ActualCandidateConstruction.selectedBudget
          ActualCandidateConstruction.selectedThreshold
          (ActualCandidateConstruction.firstBand ActualCandidateConstruction.selectedBudget
            ActualCandidateConstruction.selectedThreshold)).angularField) w‖ ≤
        Cmax * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ P' *
          PhysicalWaveSum.physicalQ h w ^ emin := by
    intro r hr w hw ht hq1
    have hq0 := PhysicalWaveSum.physicalQ_pos outgoing.data.h_pos outgoing.data.h_lt_half hw.1
    have hlog1 : (1 : ℝ) ≤ 1 + |Real.log (PhysicalWaveSum.physicalQ h w)| :=
      le_add_of_nonneg_right (abs_nonneg _)
    have hlognn : (0 : ℝ) ≤ (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ P' :=
      Real.rpow_nonneg (by positivity) _
    have hlogle : ∀ p ≤ P', (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ p ≤
        (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ P' :=
      fun p hp => Real.rpow_le_rpow_of_exponent_le hlog1 hp
    have hpowle : ∀ e, emin ≤ e → PhysicalWaveSum.physicalQ h w ^ e ≤
        PhysicalWaveSum.physicalQ h w ^ emin :=
      fun e he => Real.rpow_le_rpow_of_exponent_ge hq0 hq1 he
    have hcomb : ∀ C p e : ℝ, |C| ≤ Cmax → p ≤ P' → emin ≤ e →
        C * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ p *
            PhysicalWaveSum.physicalQ h w ^ e ≤
          Cmax * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ P' *
            PhysicalWaveSum.physicalQ h w ^ emin := by
      intro C p e hC hp he
      have hlognnp : (0 : ℝ) ≤ (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ p :=
        Real.rpow_nonneg (by positivity) _
      have h1 : C * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ p ≤
          Cmax * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ P' := by
        calc C * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ p ≤
              |C| * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ p :=
            mul_le_mul_of_nonneg_right (le_abs_self C) hlognnp
          _ ≤ Cmax * (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ P' :=
            mul_le_mul hC (hlogle p hp) hlognnp hCmax0
      exact mul_le_mul h1 (hpowle e he) (Real.rpow_nonneg hq0.le _)
        (mul_nonneg hCmax0 hlognn)
    interval_cases r
    · exact (hb0 w hw ht hq1).trans (hcomb C0 p0 e0 hC0 hp0 he0)
    · exact (hb1 w hw ht hq1).trans (hcomb C1 p1 e1 hC1 hp1 he1)
    · exact (hb2 w hw ht hq1).trans (hcomb C2 p2 e2 hC2 hp2 he2)
  -- Cutoff jet constants at orders `≤ 2`.
  obtain ⟨Q0, hQ0, hcut0⟩ := CutStageEstimates.physical_cutoff_jet_bound
    outgoing.data.h_pos outgoing.data.h_lt_half 0
  obtain ⟨Q1, hQ1, hcut1⟩ := CutStageEstimates.physical_cutoff_jet_bound
    outgoing.data.h_pos outgoing.data.h_lt_half 1
  obtain ⟨Q2, hQ2, hcut2⟩ := CutStageEstimates.physical_cutoff_jet_bound
    outgoing.data.h_pos outgoing.data.h_lt_half 2
  set Qmax : ℝ := max (max Q0 Q1) Q2 with hQmax
  have hQmax0 : (0 : ℝ) ≤ Qmax :=
    le_trans hQ0.le (le_max_of_le_left (le_max_left _ _))
  have hQ0' : Q0 ≤ Qmax := le_max_of_le_left (le_max_left _ _)
  have hQ1' : Q1 ≤ Qmax := le_max_of_le_left (le_max_right Q0 Q1)
  have hQ2' : Q2 ≤ Qmax := le_max_right _ _
  -- Logarithmic absorption at `P'`.
  obtain ⟨C'', hC'', hlog⟩ := logAbsorb hP'0
  set β0 : ℝ := max 0 (3 - emin) with hβ0
  set c0 : ℝ := max 0 (4 * Qmax * Cmax * C'') with hc0
  have hc00 : (0 : ℝ) ≤ c0 := le_max_left _ _
  refine ⟨β0, c0, hc00, ?_⟩
  intro t ht m hm x
  have ht1 : t < 1 := ht.2
  have hwpre : (t, x) ∈ PhysicalWaveSum.preterminal := ht1
  have hqpos : (0 : ℝ) < PhysicalWaveSum.physicalQ h (t, x) :=
    PhysicalWaveSum.physicalQ_pos outgoing.data.h_pos outgoing.data.h_lt_half hwpre
  have h1t : (0 : ℝ) < 1 - t := by linarith
  have h1tq : 1 - t ≤ PhysicalWaveSum.physicalQ h (t, x) :=
    BKMProfileEnvelope.one_sub_le_physicalQ outgoing.data.h_pos outgoing.data.h_lt_half ht1 x
  by_cases hbig : 1 / (aB 0 : ℝ) < PhysicalWaveSum.physicalQ h (t, x)
  · -- Past the cutoff scale: zero germ, jets exactly zero.
    have haq : (1 : ℝ) < (aB 0 : ℝ) * PhysicalWaveSum.physicalQ h (t, x) := by
      have h1 := (div_lt_iff₀ haB0pos).mp hbig
      rwa [mul_comm] at h1
    have hzero := CutStageEstimates.cut_product_eventually_zero
      (PhysicalWaveSum.physicalQ_smoothAt outgoing.data.h_pos outgoing.data.h_lt_half
        hwpre).continuousAt
      ((ActualMeanPhysicalData.initialAngularFamily ActualCandidateConstruction.selectedBudget
        ActualCandidateConstruction.selectedThreshold
        (ActualCandidateConstruction.firstBand ActualCandidateConstruction.selectedBudget
          ActualCandidateConstruction.selectedThreshold)).angularField)
      (aB 0 : ℝ) haq
    have hjet : iteratedFDeriv ℝ m
        (SolenoidalDiagonal.cutStage (fun j => (aB j : ℝ)) (PhysicalWaveSum.physicalQ h)
          ActualCandidateAssembly.selectedDirectStages 0) (t, x) =
        iteratedFDeriv ℝ m (fun _ : ProblemStatement.SpaceTime => (0 : ProblemStatement.Space))
          (t, x) := by
      show iteratedFDeriv ℝ m
          (fun y => SmoothCutoffs.scaledCutoff (aB 0 : ℝ)
            (PhysicalWaveSum.physicalQ h y) •
            ActualCandidateAssembly.selectedDirectStages 0 y) (t, x) =
        iteratedFDeriv ℝ m (fun _ : ProblemStatement.SpaceTime => (0 : ProblemStatement.Space))
          (t, x)
      rw [hA0id]
      exact (SolenoidalDiagonal.iteratedFDeriv_eventuallyEq hzero m).self_of_nhds
    rw [hjet, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg hc00 (Real.rpow_nonneg h1t.le _)
  · -- Inside the cutoff scale: Leibniz bound.
    push_neg at hbig
    have hq1 : PhysicalWaveSum.physicalQ h (t, x) ≤ 1 :=
      hbig.trans (div_le_one_of_le₀ haB0 (Nat.cast_nonneg _))
    have hwsub : (t, x) ∈ CutStageEstimates.physicalSublevel h qbigSel :=
      ⟨hwpre, hbig.trans_lt (hgap 0)⟩
    have htabs : |(t, x).1| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht1.le]⟩
    have hcutSmooth : ContDiffOn ℝ ∞
        (fun y => SmoothCutoffs.scaledCutoff (aB 0 : ℝ) (PhysicalWaveSum.physicalQ h y))
        (CutStageEstimates.physicalSublevel h qbigSel) :=
      (SmoothCutoffs.scaledCutoff_contDiff _).comp_contDiffOn
        (fun w hw => (PhysicalWaveSum.physicalQ_smoothAt outgoing.data.h_pos
          outgoing.data.h_lt_half hw.1).contDiffWithinAt)
    have hleib : ‖iteratedFDeriv ℝ m
        (SolenoidalDiagonal.cutStage (fun j => (aB j : ℝ)) (PhysicalWaveSum.physicalQ h)
          ActualCandidateAssembly.selectedDirectStages 0) (t, x)‖ ≤
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i
            (fun y => SmoothCutoffs.scaledCutoff (aB 0 : ℝ)
              (PhysicalWaveSum.physicalQ h y)) (t, x)‖ *
          ‖iteratedFDeriv ℝ (m - i)
            ((ActualMeanPhysicalData.initialAngularFamily
              ActualCandidateConstruction.selectedBudget
              ActualCandidateConstruction.selectedThreshold
              (ActualCandidateConstruction.firstBand ActualCandidateConstruction.selectedBudget
                ActualCandidateConstruction.selectedThreshold)).angularField) (t, x)‖ := by
      show ‖iteratedFDeriv ℝ m
          (fun y => SmoothCutoffs.scaledCutoff (aB 0 : ℝ)
            (PhysicalWaveSum.physicalQ h y) •
            ActualCandidateAssembly.selectedDirectStages 0 y) (t, x)‖ ≤
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i
            (fun y => SmoothCutoffs.scaledCutoff (aB 0 : ℝ)
              (PhysicalWaveSum.physicalQ h y)) (t, x)‖ *
          ‖iteratedFDeriv ℝ (m - i)
            ((ActualMeanPhysicalData.initialAngularFamily
              ActualCandidateConstruction.selectedBudget
              ActualCandidateConstruction.selectedThreshold
              (ActualCandidateConstruction.firstBand ActualCandidateConstruction.selectedBudget
                ActualCandidateConstruction.selectedThreshold)).angularField) (t, x)‖
      rw [hA0id]
      exact CutStageEstimates.smul_jet_bound
        (CutStageEstimates.physicalSublevel_open outgoing.data.h_pos outgoing.data.h_lt_half
          qbigSel) hcutSmooth hJ.smooth hwsub m
    refine hleib.trans ?_
    have hterm : ∀ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i
          (fun y => SmoothCutoffs.scaledCutoff (aB 0 : ℝ)
            (PhysicalWaveSum.physicalQ h y)) (t, x)‖ *
        ‖iteratedFDeriv ℝ (m - i)
          ((ActualMeanPhysicalData.initialAngularFamily
            ActualCandidateConstruction.selectedBudget
            ActualCandidateConstruction.selectedThreshold
            (ActualCandidateConstruction.firstBand ActualCandidateConstruction.selectedBudget
              ActualCandidateConstruction.selectedThreshold)).angularField) (t, x)‖ ≤
        (m.choose i : ℝ) * (Qmax * Cmax *
          ((1 + |Real.log (PhysicalWaveSum.physicalQ h (t, x))|) ^ P' *
            PhysicalWaveSum.physicalQ h (t, x) ^ (emin - 2))) := by
      intro i hi
      have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hmi : m - i ≤ 2 := by omega
      have him2 : i ≤ 2 := le_trans him hm
      have hcut : ‖iteratedFDeriv ℝ i
          (fun y => SmoothCutoffs.scaledCutoff (aB 0 : ℝ)
            (PhysicalWaveSum.physicalQ h y)) (t, x)‖ ≤
          Qmax * PhysicalWaveSum.physicalQ h (t, x) ^ (-(i : ℝ)) := by
        interval_cases i
        · exact (hcut0 (aB 0 : ℝ) (by exact_mod_cast (hposa 0).le) (t, x) hwpre hq1).trans
            (mul_le_mul_of_nonneg_right hQ0'
              (Real.rpow_nonneg hqpos.le _))
        · exact (hcut1 (aB 0 : ℝ) (by exact_mod_cast (hposa 0).le) (t, x) hwpre hq1).trans
            (mul_le_mul_of_nonneg_right hQ1'
              (Real.rpow_nonneg hqpos.le _))
        · exact (hcut2 (aB 0 : ℝ) (by exact_mod_cast (hposa 0).le) (t, x) hwpre hq1).trans
            (mul_le_mul_of_nonneg_right hQ2'
              (Real.rpow_nonneg hqpos.le _))
      have hA0 := hraw (m - i) hmi (t, x) hwsub htabs hq1
      have hpow : PhysicalWaveSum.physicalQ h (t, x) ^ (-(i : ℝ)) *
            PhysicalWaveSum.physicalQ h (t, x) ^ emin ≤
          PhysicalWaveSum.physicalQ h (t, x) ^ (emin - 2) := by
        have h2 : PhysicalWaveSum.physicalQ h (t, x) ^ (-(i : ℝ)) ≤
            PhysicalWaveSum.physicalQ h (t, x) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hqpos hq1
            (by have : (i : ℝ) ≤ 2 := by exact_mod_cast (le_trans him hm)
                linarith)
        calc
          PhysicalWaveSum.physicalQ h (t, x) ^ (-(i : ℝ)) *
                PhysicalWaveSum.physicalQ h (t, x) ^ emin ≤
              PhysicalWaveSum.physicalQ h (t, x) ^ (-2 : ℝ) *
                PhysicalWaveSum.physicalQ h (t, x) ^ emin :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hqpos.le _)
          _ = PhysicalWaveSum.physicalQ h (t, x) ^ (emin - 2) := by
              rw [← Real.rpow_add hqpos]
              congr 1
              ring
      calc
        (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i
              (fun y => SmoothCutoffs.scaledCutoff (aB 0 : ℝ)
                (PhysicalWaveSum.physicalQ h y)) (t, x)‖ *
            ‖iteratedFDeriv ℝ (m - i)
              ((ActualMeanPhysicalData.initialAngularFamily
                ActualCandidateConstruction.selectedBudget
                ActualCandidateConstruction.selectedThreshold
                (ActualCandidateConstruction.firstBand
                  ActualCandidateConstruction.selectedBudget
                  ActualCandidateConstruction.selectedThreshold)).angularField) (t, x)‖ ≤
          (m.choose i : ℝ) * (Qmax * PhysicalWaveSum.physicalQ h (t, x) ^ (-(i : ℝ))) *
              (Cmax * (1 + |Real.log (PhysicalWaveSum.physicalQ h (t, x))|) ^ P' *
                PhysicalWaveSum.physicalQ h (t, x) ^ emin) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg _)
            · exact hA0
            · exact norm_nonneg _
            · positivity
        _ = (m.choose i : ℝ) * (Qmax * Cmax *
              ((1 + |Real.log (PhysicalWaveSum.physicalQ h (t, x))|) ^ P' *
                (PhysicalWaveSum.physicalQ h (t, x) ^ (-(i : ℝ)) *
                  PhysicalWaveSum.physicalQ h (t, x) ^ emin))) := by ring
        _ ≤ (m.choose i : ℝ) * (Qmax * Cmax *
              ((1 + |Real.log (PhysicalWaveSum.physicalQ h (t, x))|) ^ P' *
                PhysicalWaveSum.physicalQ h (t, x) ^ (emin - 2))) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hQmax0 hCmax0)
            exact mul_le_mul_of_nonneg_left hpow
              (Real.rpow_nonneg (by positivity) _)
    calc
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i
              (fun y => SmoothCutoffs.scaledCutoff (aB 0 : ℝ)
                (PhysicalWaveSum.physicalQ h y)) (t, x)‖ *
            ‖iteratedFDeriv ℝ (m - i)
              ((ActualMeanPhysicalData.initialAngularFamily
                ActualCandidateConstruction.selectedBudget
                ActualCandidateConstruction.selectedThreshold
                (ActualCandidateConstruction.firstBand
                  ActualCandidateConstruction.selectedBudget
                  ActualCandidateConstruction.selectedThreshold)).angularField) (t, x)‖ ≤
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (Qmax * Cmax *
            ((1 + |Real.log (PhysicalWaveSum.physicalQ h (t, x))|) ^ P' *
              PhysicalWaveSum.physicalQ h (t, x) ^ (emin - 2))) :=
        Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ m * (Qmax * Cmax *
            ((1 + |Real.log (PhysicalWaveSum.physicalQ h (t, x))|) ^ P' *
              PhysicalWaveSum.physicalQ h (t, x) ^ (emin - 2))) := by
          rw [← Finset.sum_mul]
          congr 1
          have h := Nat.sum_range_choose m
          exact_mod_cast h
      _ ≤ 4 * (Qmax * Cmax *
            ((1 + |Real.log (PhysicalWaveSum.physicalQ h (t, x))|) ^ P' *
              PhysicalWaveSum.physicalQ h (t, x) ^ (emin - 2))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc
            (2 : ℝ) ^ m ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hm
            _ = 4 := by norm_num
      _ ≤ c0 * (1 - t) ^ (-β0) := by
          have hL := hlog (PhysicalWaveSum.physicalQ h (t, x)) hqpos hq1
          have hLq : (1 + |Real.log (PhysicalWaveSum.physicalQ h (t, x))|) ^ P' *
                PhysicalWaveSum.physicalQ h (t, x) ≤ C'' := by
            have h1 : (1 + |Real.log (PhysicalWaveSum.physicalQ h (t, x))|) ^ P' *
                  PhysicalWaveSum.physicalQ h (t, x) ≤
                (C'' * PhysicalWaveSum.physicalQ h (t, x) ^ (-1 : ℝ)) *
                  PhysicalWaveSum.physicalQ h (t, x) :=
              mul_le_mul_of_nonneg_right hL hqpos.le
            have h2 : (C'' * PhysicalWaveSum.physicalQ h (t, x) ^ (-1 : ℝ)) *
                  PhysicalWaveSum.physicalQ h (t, x) = C'' := by
              rw [Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hqpos.ne', mul_one]
            rwa [h2] at h1
          have hqsplit : PhysicalWaveSum.physicalQ h (t, x) ^ (emin - 2) =
              PhysicalWaveSum.physicalQ h (t, x) ^ (emin - 3) *
                PhysicalWaveSum.physicalQ h (t, x) := by
            rw [show emin - 2 = (emin - 3) + 1 by ring,
              Real.rpow_add_one hqpos.ne']
          have hpow3 : PhysicalWaveSum.physicalQ h (t, x) ^ (emin - 3) ≤
              (1 - t) ^ (-β0) := by
            by_cases hemin3 : emin ≤ 3
            · have hβ : β0 = 3 - emin := max_eq_right (by linarith)
              rw [hβ]
              have hneg : -(3 - emin) = emin - 3 := by ring
              rw [hneg]
              exact Real.rpow_le_rpow_of_nonpos h1t h1tq (by linarith)
            · push_neg at hemin3
              have hβ : β0 = 0 := max_eq_left (by linarith)
              rw [hβ]
              simp only [neg_zero, Real.rpow_zero]
              exact (Real.rpow_le_rpow hqpos.le hq1 (by linarith)).trans_eq
                (Real.one_rpow _)
          have hstep : Qmax * Cmax *
                ((1 + |Real.log (PhysicalWaveSum.physicalQ h (t, x))|) ^ P' *
                  PhysicalWaveSum.physicalQ h (t, x) ^ (emin - 2)) ≤
              Qmax * Cmax * C'' * (1 - t) ^ (-β0) := by
            rw [hqsplit]
            calc
              Qmax * Cmax *
                  ((1 + |Real.log (PhysicalWaveSum.physicalQ h (t, x))|) ^ P' *
                    (PhysicalWaveSum.physicalQ h (t, x) ^ (emin - 3) *
                      PhysicalWaveSum.physicalQ h (t, x))) =
                Qmax * Cmax *
                  (((1 + |Real.log (PhysicalWaveSum.physicalQ h (t, x))|) ^ P' *
                    PhysicalWaveSum.physicalQ h (t, x)) *
                    PhysicalWaveSum.physicalQ h (t, x) ^ (emin - 3)) := by ring
              _ ≤ Qmax * Cmax * (C'' * (1 - t) ^ (-β0)) := by
                  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hQmax0 hCmax0)
                  exact mul_le_mul hLq hpow3 (Real.rpow_nonneg hqpos.le _) hC''
              _ = Qmax * Cmax * C'' * (1 - t) ^ (-β0) := by ring
          calc
            4 * (Qmax * Cmax *
                  ((1 + |Real.log (PhysicalWaveSum.physicalQ h (t, x))|) ^ P' *
                    PhysicalWaveSum.physicalQ h (t, x) ^ (emin - 2))) ≤
                4 * (Qmax * Cmax * C'' * (1 - t) ^ (-β0)) :=
              mul_le_mul_of_nonneg_left hstep (by norm_num)
            _ = (4 * Qmax * Cmax * C'') * (1 - t) ^ (-β0) := by ring
            _ ≤ c0 * (1 - t) ^ (-β0) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1t.le _)

/-- **Transport T2, direct row `hB0`.**  The stage-zero slice-jet bound of
`vorticityRateBound_aB_of_stageZero` for the selected direct stages, at
`t₀ = 3 / 4`.  Feeds the composer verbatim as its `hB0` hypothesis. -/
theorem stageZeroDirectRow_aB :
    ∃ β0 d0 : ℝ, 0 ≤ d0 ∧ ∀ t ∈ Ico (3 / 4 : ℝ) 1, ∀ k ≤ 2,
      ∀ x : ProblemStatement.Space,
        ‖iteratedFDeriv ℝ k (fun x : ProblemStatement.Space =>
          SolenoidalDiagonal.cutStage (fun j => (aB j : ℝ)) (PhysicalWaveSum.physicalQ h)
            ActualCandidateAssembly.selectedDirectStages 0 (t, x)) x‖ ≤
              d0 * (1 - t) ^ (-β0) := by
  obtain ⟨β0, c0, hc0, hsp⟩ := stageZeroDirect_spacetime_aB
  refine ⟨β0, c0, hc0, fun t ht k hk x => ?_⟩
  exact (BKMEnvCut.norm_iteratedFDeriv_slice_le
    (SolenoidalDiagonal.cutStage (fun j => (aB j : ℝ)) (PhysicalWaveSum.physicalQ h)
      ActualCandidateAssembly.selectedDirectStages 0)
    PhysicalWaveSum.preterminal_open
    (BKMEnvBoundedSchedule.cutStage_aB_contDiffOn
      BKMEnvBoundedSchedule.selectedDirectStages_smooth_physicalSublevel 0)
    t (fun y => ht.2) x k).trans (hsp t ht k hk x)

end Navier.Analysis.BKMEnvStageZeroDirect

#print axioms Navier.Analysis.BKMEnvStageZeroDirect.logAbsorb
#print axioms Navier.Analysis.BKMEnvStageZeroDirect.stageZeroDirect_spacetime_aB
#print axioms Navier.Analysis.BKMEnvStageZeroDirect.stageZeroDirectRow_aB
