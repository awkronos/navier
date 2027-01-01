import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Navier.Analysis.ClassRestartDecomposition
import Navier.Analysis.RegularUniqueness
import Navier.Analysis.RestartPaste
import Navier.Analysis.EnvelopePropagation

/-!
# Full-class weak–strong uniqueness: the envelope reduction (ledger `F-026`)

`Analysis.ClassRestartDecomposition.FullClassRestartUniqueness` is the restart
uniqueness statement the full-class engine `DatumHorizonIndependentRestart N`
silently contains (F-023), and the crown route
`wholeSpaceGlobalRegularity_of_classBudgetRestart` consumes it through
`RestartUniquenessIn trivialClass` (`restartUniquenessIn_trivial_iff`).  On the
`R` route the analogous field is already landed with one named obligation —
`Analysis.RestartAgreementOpen.agreement_of_open_datum`, whose residue is
`RightContinuousAtStart` of the `H³` producer — and the time-continuity gap the
full class suffers from is mechanized by
`Analysis.CarrierTimeContinuityObstruction` (escaping-bump witness: the full
`SolvesBefore` clauses entail neither `L²` time continuity nor any integrable
spatial envelope for it).  What did NOT exist anywhere in the tree was the
crown-side reduction for the FULL class itself: a theorem stating exactly which
analytic primitive `FullClassRestartUniqueness` reduces to.  This file lands
that reduction.

* §1 `gronwall_zero_subinterval`: the repository's zero-Gronwall engine
  (`RegularUniqueness.gronwall_zero`, constant coefficient) generalized to a
  continuous nonnegative coefficient with a SUBINTERVAL-RELATIVE inequality
  `f t ≤ f s + ∫ₛᵗ a·f`.  Subinterval-relativity is the form energy identities
  of weak–strong estimates produce (the estimate runs between any two overlap
  times); the zero start `f 0 = 0` then kills `f` on all of `[0, T]` by a
  uniform-continuity marching argument over the running integral of `a` — no
  differentiability of `f`, no product-measure Fubini.

* §2 `WeakStrongEnergyEnvelope`: the named primitive.  For a `SolvesBefore`
  member `u` and a `SolvesFrom` strip `w` with `w T₀ = u T₀`, the gap energy
  `Y(r) = kineticEnergy (fun s x => u (T₀+s) x - w (T₀+s) x) r` is continuous,
  nonnegative, and obeys the §1 envelope with a continuous nonnegative rate `a`
  on `[0, R]` — the Serrin-type leg whose classical instance is
  `∇(competitor) ∈ L¹ᵗ L^∞ˣ`.

* §3 `fullClassAgreement_of_envelope` and
  `fullClassRestartUniqueness_of_envelope`: the reduction, kernel-checked:
  `FullClassRestartUniqueness` follows from the single named primitive
  `FullClassWeakStrongEnvelope`; F-026's residue is exactly that envelope.
  Named consumers: `datumRestartIn_of_budget_propagation_uniqueness` (first
  leaf of the class-restart engine, at `C = trivialClass` via
  `restartUniquenessIn_trivial_of_envelope`) and through it
  `wholeSpaceGlobalRegularity_of_classBudgetRestart`.

## What is NOT claimed

The envelope is not proved here for Navier–Stokes — that is the analytic
content of classical weak–strong uniqueness, and
`CarrierTimeContinuityObstruction.not_exists_integrable_envelope_escapingCarrier`
shows the carrier clauses alone cannot supply the continuity leg (no integrable
spatial envelope exists for the escaping-bump witness).  Serrin's theorem
[SERRIN1962; ESS2003 as cited in `docs/CITATIONS.md`] anchors that the envelope
form is satisfiable in genuine solution classes — a primitive, not a
restatement of the goal.  No `sorry`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff ENNReal NNReal

namespace Navier.Analysis.FullClassWeakStrong

open Navier Navier.Analysis.CriticalControlDecomposition
open Navier.Analysis.ClassRestartDecomposition
open Navier.Analysis.RestartPaste
open Navier.Analysis.RegularUniqueness

/-! ## §1 the subinterval zero-Gronwall engine -/

private lemma sq_le_sq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr hab) (by linarith : 0 ≤ b + a)
  nlinarith

private theorem intervalIntegrable_of_continuousOn {g : ℝ → ℝ} {u v T : ℝ}
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hvT : v ≤ T)
    (hg : ContinuousOn g (Icc (0 : ℝ) T)) : IntervalIntegrable g volume u v :=
  (hg.mono (by
    intro x hx
    simp only [mem_uIcc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith [huv]⟩)).intervalIntegrable

/-- **Zero Gronwall, subinterval-relative, variable rate.**  A continuous
nonnegative-coefficient integral inequality that holds from EVERY start time,
with `f(0) = 0` and `f ≥ 0`, kills `f` on all of `[0, T]`.  Generalizes
`Navier.Analysis.RegularUniqueness.gronwall_zero` (constant coefficient,
start-anchored) to the form the weak–strong energy identity produces.  Proof:
the running integral `A = ∫₀· a` is uniformly continuous on the compact
interval; a grid of `N` equal steps has `A`-oscillation `< 1/2` on every step;
on each step a maximum of `f` (attained on the compact step interval) satisfies
`S ≤ S · (1/2)`, forcing `S = 0`, and the induction marches across `[0, T]`.
No differentiability of `f` and no product-measure Fubini. -/
theorem gronwall_zero_subinterval {a f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (haC : ContinuousOn a (Icc (0 : ℝ) T)) (ha0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ a t)
    (hfC : ContinuousOn f (Icc (0 : ℝ) T)) (hf0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ f t)
    (hf0start : f 0 = 0)
    (henv : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      f t ≤ f s + ∫ r in s..t, a r * f r) :
    ∀ t ∈ Icc (0 : ℝ) T, f t = 0 := by
  classical
  rcases eq_or_lt_of_le hT with hT0 | hTpos
  · subst hT0
    intro t ht
    rw [le_antisymm ht.2 ht.1]
    exact hf0start
  · have hAc : ContinuousOn (fun t => ∫ r in (0 : ℝ)..t, a r) (Icc (0 : ℝ) T) :=
      Navier.Analysis.EnvelopePropagation.continuousOn_runningIntegral hT haC
    have hAuc : UniformContinuousOn (fun t => ∫ r in (0 : ℝ)..t, a r) (Icc (0 : ℝ) T) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hAc
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hAuc ((1 : ℝ) / 2) (by norm_num)
    obtain ⟨N, hN⟩ : ∃ N : ℕ, T / δ < N := exists_nat_gt (T / δ)
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have h01 : (0 : ℝ) ≤ T / δ := div_nonneg hT (le_of_lt hδ)
      linarith [hN]
    have hmesh : (T : ℝ) / N < δ := by
      have hmul : T < (N : ℝ) * δ := by
        rw [div_lt_iff₀ hδ] at hN
        exact hN
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hosc : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → t - s < δ →
        (∫ r in (0 : ℝ)..t, a r) - ∫ r in (0 : ℝ)..s, a r < (1 : ℝ) / 2 := by
      intro s t hs st tT hlt
      have hd := huc s ⟨hs, st.trans tT⟩ t ⟨by linarith, tT⟩
        (by rw [Real.dist_eq, abs_sub_comm]; simp only [abs_of_nonneg (sub_nonneg.mpr st)]; exact hlt)
      have := abs_lt.mp hd
      linarith
    have hgrid : ∀ i : ℕ, i ≤ N →
        ∀ t ∈ Icc (0 : ℝ) ((i : ℝ) * (T / N)), f t = 0 := by
      intro i
      induction i with
      | zero =>
          intro _ t ht
          rw [Nat.cast_zero, zero_mul] at ht
          rw [le_antisymm ht.2 ht.1]
          exact hf0start
      | succ k ih =>
          intro hle t ht
          set s0 : ℝ := (k : ℝ) * (T / N) with hs0def
          by_cases hle' : t ≤ s0
          · exact ih (by omega) t ⟨ht.1, hle'⟩
          · have htbnd : t ≤ ((k + 1 : ℕ) : ℝ) * (T / N) := ht.2
            have hstepT : ((k + 1 : ℕ) : ℝ) * (T / N) ≤ T := by
              have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hle
              calc ((k + 1 : ℕ) : ℝ) * (T / N) ≤ (N : ℝ) * (T / N) := by gcongr
                _ = T := by field_simp [hNpos.ne']
            have hyTle : t ≤ T := htbnd.trans hstepT
            have hs0nonneg : 0 ≤ s0 := by rw [hs0def]; positivity
            have hfs0 : f s0 = 0 := ih (by omega) s0 ⟨hs0nonneg, le_refl _⟩
            have hsn : s0 ≤ t := by linarith
            have hbd : BddAbove (f '' Icc s0 t) :=
              isCompact_Icc.bddAbove_image
                (hfC.mono (Icc_subset_Icc hs0nonneg hyTle))
            set S : ℝ := sSup (f '' Icc s0 t) with hSdef
            have hmem0 : f s0 ∈ f '' Icc s0 t :=
              Set.mem_image_of_mem f ⟨le_refl _, hsn⟩
            have hSge0 : 0 ≤ S := by
              have h0 := le_csSup hbd hmem0
              linarith [h0, hfs0]
            have hfy : ∀ y ∈ Icc s0 t, f y ≤ S := by
              intro y hy
              exact le_csSup hbd (Set.mem_image_of_mem f hy)
            have hbound : ∀ y ∈ Icc s0 t, f y ≤
                S * ((∫ r in (0 : ℝ)..y, a r) - ∫ r in (0 : ℝ)..s0, a r) := by
              intro y hy
              have hy0 : 0 ≤ y := by linarith [hy.1, hs0nonneg]
              have hyT : y ≤ T := by linarith [hy.2]
              have hys0 : s0 ≤ y := hy.1
              have hlen : y - s0 < δ := by
                have h2 : t - s0 ≤ (T : ℝ) / N := by
                  rw [hs0def]
                  calc t - (k : ℝ) * (T / N) ≤
                      ((k + 1 : ℕ) : ℝ) * (T / N) - (k : ℝ) * (T / N) := by gcongr
                    _ = T / N := by push_cast; ring
                linarith [hy.2, h2]
              have hos : (∫ r in (0 : ℝ)..y, a r) - ∫ r in (0 : ℝ)..s0, a r < (1 : ℝ) / 2 :=
                hosc s0 y hs0nonneg hys0 hyT hlen
              have hadd : ∫ r in s0..y, a r =
                  (∫ r in (0 : ℝ)..y, a r) - ∫ r in (0 : ℝ)..s0, a r := by
                have h1 := intervalIntegral.integral_add_adjacent_intervals
                  (μ := volume)
                  (intervalIntegrable_of_continuousOn (le_refl 0) hs0nonneg
                    (hsn.trans hyTle) haC)
                  (intervalIntegrable_of_continuousOn hs0nonneg hys0 hyT haC)
                linarith
              calc f y ≤ f s0 + ∫ r in s0..y, a r * f r :=
                  henv s0 y hs0nonneg hys0 hyT
                _ = ∫ r in s0..y, a r * f r := by rw [hfs0, zero_add]
                _ ≤ ∫ r in s0..y, a r * S := by
                    refine intervalIntegral.integral_mono_on hys0
                      (intervalIntegrable_of_continuousOn hs0nonneg hys0 hyT
                        (ContinuousOn.mul haC hfC))
                      (intervalIntegrable_of_continuousOn hs0nonneg hys0 hyT
                        (ContinuousOn.mul haC continuousOn_const)) ?_
                    intro x hx
                    refine mul_le_mul_of_nonneg_left (hfy x ⟨hx.1, hx.2.trans hy.2⟩)
                      (ha0 x ⟨by linarith [hx.1, hs0nonneg], by linarith [hx.2, hyT]⟩)
                _ = S * ∫ r in s0..y, a r := by
                    rw [← intervalIntegral.integral_const_mul]
                    congr 1
                    funext r
                    rw [mul_comm]
                _ ≤ S * ((∫ r in (0 : ℝ)..y, a r) - ∫ r in (0 : ℝ)..s0, a r) := by
                    rw [← hadd]
            have hSle : S ≤ S * ((1 : ℝ) / 2) := by
              refine csSup_le ⟨f s0, hmem0⟩ ?_
              rintro z ⟨y, hy, rfl⟩
              have hyT : y ≤ T := by linarith [hy.2]
              have hos : (∫ r in (0 : ℝ)..y, a r) - ∫ r in (0 : ℝ)..s0, a r < (1 : ℝ) / 2 :=
                hosc s0 y hs0nonneg hy.1 hyT (by
                  have h2 : t - s0 ≤ (T : ℝ) / N := by
                    rw [hs0def]
                    calc t - (k : ℝ) * (T / N) ≤
                        ((k + 1 : ℕ) : ℝ) * (T / N) - (k : ℝ) * (T / N) := by gcongr
                      _ = T / N := by push_cast; ring
                  linarith [hy.2, h2])
              exact (hbound y hy).trans
                (mul_le_mul_of_nonneg_left hos.le hSge0)
            have hS0 : S ≤ 0 := by linarith
            have hOt : 0 ≤ (∫ r in (0 : ℝ)..t, a r) - ∫ r in (0 : ℝ)..s0, a r := by
              have h1 := intervalIntegral.integral_add_adjacent_intervals
                (μ := volume)
                (intervalIntegrable_of_continuousOn (le_refl 0) hs0nonneg
                  (hsn.trans hyTle) haC)
                (intervalIntegrable_of_continuousOn hs0nonneg hsn hyTle haC)
              have hn : 0 ≤ ∫ r in s0..t, a r :=
                intervalIntegral.integral_nonneg hsn (fun x hx =>
                  ha0 x ⟨by linarith [hx.1, hs0nonneg], by linarith [hx.2, hyTle]⟩)
              linarith
            have hft : f t ≤ 0 :=
              (hbound t ⟨hsn, le_refl _⟩).trans
                (mul_nonpos_of_nonpos_of_nonneg hS0 hOt)
            exact le_antisymm hft (hf0 t ⟨ht.1, hyTle⟩)
    intro t ht
    have hNT : (T : ℝ) = ((N : ℝ) * (T / N)) := by field_simp [hNpos.ne']
    refine hgrid N (le_refl N) t ?_
    rw [← hNT]
    exact ht

/-! ## §2 the named envelope primitive -/

/-- **Weak-strong energy envelope, full class.**  For a `SolvesBefore` member
`u` and a `SolvesFrom` strip `w` with `w T₀ = u T₀`, the gap energy `Y` is
continuous and nonnegative on `[0, R]` and obeys a variable-coefficient
integral Gronwall inequality from every start time with a continuous
nonnegative rate `a`.

This is exactly the field that full-class restart uniqueness needs and the
carrier clauses cannot supply: the continuity leg is the `L²`-in-time content
that `Analysis.CarrierTimeContinuityObstruction` shows is NOT structural (its
escaping bump satisfies every `SolvesBefore` smoothness and finite-energy
clause while failing `L²` right-continuity, and admits no integrable spatial
envelope — `not_exists_integrable_envelope_escapingCarrier`); the rate `a` is
the Serrin leg `∇(competitor) ∈ L¹ᵗ L^∞ˣ` [SERRIN1962; ESS2003].  Both legs
are content, not rephrasing. -/
def WeakStrongEnergyEnvelope (u w : VelocityEvolution) (T₀ R : ℝ) (a : ℝ → ℝ) : Prop :=
  let Y := fun r : ℝ =>
    kineticEnergy (fun s x => u (T₀ + s) x - w (T₀ + s) x) r
  ContinuousOn a (Icc (0 : ℝ) R) ∧
    (∀ t ∈ Icc (0 : ℝ) R, 0 ≤ a t) ∧
    ContinuousOn Y (Icc (0 : ℝ) R) ∧
    (∀ r ∈ Icc (0 : ℝ) R, 0 ≤ Y r) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ R →
      Y t ≤ Y s + ∫ r in s..t, a r * Y r)

/-! ## §3 the reduction -/

/-- A continuous function that vanishes almost everywhere vanishes everywhere. -/
private theorem continuous_zero {E : Type*} [NormedAddCommGroup E]
    {g : Space → E} (hg : Continuous g) (hae : g =ᵐ[volume] 0) : g = fun _ => 0 := by
  classical
  funext x
  by_contra hcontra
  have hx : g x ≠ 0 := hcontra
  have hopen : IsOpen {y : Space | g y ≠ 0} :=
    (isClosed_singleton.preimage hg).isOpen_compl
  have hnt : {y : Space | g y ≠ 0} ∈ 𝓝 x := hopen.mem_nhds hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnt
  have hμ := (MeasureTheory.ae_iff (μ := volume)).mp hae
  have hμ' : volume {y : Space | g y ≠ 0} = 0 := hμ
  have hpos : 0 < volume (Metric.ball x ε) :=
    Metric.measure_ball_pos volume x hε
  have hlt' : 0 < volume {y : Space | g y ≠ 0} := lt_of_lt_of_le hpos (measure_mono hball)
  rw [hμ'] at hlt'
  exact lt_irrefl _ hlt'

/-- **Full-class agreement from the envelope.**  For a `SolvesBefore` member `u`
and a `SolvesFrom` strip `w` started from the slice `u T₀`, the §1 engine kills
the gap energy on `[0, R]`; finite-energy slices and the pointwise
`L²`-domination upgrade the a.e. slice equality to pointwise equality — the
full-class statement, no `R` clause, no class hypothesis anywhere.
`R ≤ T − T₀`, `R ≤ L` keep every shifted slice inside its carrier's life. -/
theorem fullClassAgreement_of_envelope
    {ν T₀ T L R : ℝ} (hν : 0 < ν) (hT₀ : 0 ≤ T₀) (hT₀T : T₀ < T)
    {u : VelocityEvolution} {p : PressureEvolution}
    {w : VelocityEvolution} {q : PressureEvolution}
    (hsol : SolvesBefore ν T u p) (hw : SolvesFrom ν T₀ L w q) (hw0 : w T₀ = u T₀)
    (hR : 0 ≤ R) (hRT : R ≤ T - T₀) (hRL : R ≤ L)
    {a : ℝ → ℝ} (henv : WeakStrongEnergyEnvelope u w T₀ R a) :
    ∀ r ∈ Ico (0 : ℝ) R, u (T₀ + r) = w (T₀ + r) := by
  classical
  obtain ⟨haC, ha0, hYC, hYnonneg, hYenv⟩ := henv
  set Y : ℝ → ℝ := fun r =>
    kineticEnergy (fun s x => u (T₀ + s) x - w (T₀ + s) x) r with hYdef
  have hY0start : Y 0 = 0 := by
    unfold Y Navier.kineticEnergy
    have h1 : (fun s (x : Space) => u (T₀ + s) x - w (T₀ + s) x) 0 = fun _ => 0 := by
      funext y
      have h2 : u T₀ = w T₀ := Eq.symm hw0
      simp only [add_zero, h2, sub_self]
    rw [h1]
    simp
  have hkill : ∀ t ∈ Icc (0 : ℝ) R, Y t = 0 :=
    gronwall_zero_subinterval hR haC ha0 hYC hYnonneg hY0start hYenv
  intro r hr
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hu, _, _, _⟩ := hsol.classical
  have hru : (T₀ + r) ∈ Ico (0 : ℝ) T := by
    refine Set.mem_Ico.mpr ⟨?_, ?_⟩
    · linarith [hT₀, hr1]
    · have h1 : T₀ + R ≤ T := by linarith [hRT]
      linarith [hr2]
  have hrw : (T₀ + r) ∈ Ico T₀ (T₀ + L) := by
    refine Set.mem_Ico.mpr ⟨by linarith [hT₀, hr1], ?_⟩
    have h1 : T₀ + R ≤ T₀ + L := by linarith [hRL]
    linarith [hr2]
  have hYr : Y r = 0 := hkill r ⟨hr1, hr2.le⟩
  have hcu : ContDiff ℝ ∞ (u (T₀ + r)) := contDiff_slice hu hru
  have hcw : ContDiff ℝ ∞ (w (T₀ + r)) := by
    rw [← contDiffOn_univ]
    refine hw.vel_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn ?_
    intro y _
    exact ⟨hrw, Set.mem_univ _⟩
  have hgv : Continuous (fun x : Space => u (T₀ + r) x - w (T₀ + r) x) :=
    Continuous.sub (hcu.continuous) (hcw.continuous)
  have hu2 : Integrable (fun x : Space => ‖u (T₀ + r) x‖ ^ 2) volume :=
    hsol.finite_energy (T₀ + r) hru.1 hru.2
  have hw2 : Integrable (fun x : Space => ‖w (T₀ + r) x‖ ^ 2) volume :=
    hw.finite_energy (T₀ + r) hrw.1 hrw.2
  have hdom : ∀ x : Space,
      ∑ i : Fin 3, (u (T₀ + r) x i - w (T₀ + r) x i) ^ 2 ≤
        6 * ‖u (T₀ + r) x‖ ^ 2 + 6 * ‖w (T₀ + r) x‖ ^ 2 := by
    intro x
    calc ∑ i : Fin 3, (u (T₀ + r) x i - w (T₀ + r) x i) ^ 2 ≤
        ∑ i : Fin 3, ‖u (T₀ + r) x - w (T₀ + r) x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [← sq_abs (u (T₀ + r) x i - w (T₀ + r) x i)]
            refine sq_le_sq (abs_nonneg _) ?_
            simpa [Real.norm_eq_abs] using
              norm_le_pi_norm (u (T₀ + r) x - w (T₀ + r) x) i
      _ = 3 * ‖u (T₀ + r) x - w (T₀ + r) x‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 3 * (‖u (T₀ + r) x‖ + ‖w (T₀ + r) x‖) ^ 2 := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ 3 * (2 * ‖u (T₀ + r) x‖ ^ 2 + 2 * ‖w (T₀ + r) x‖ ^ 2) := by
          gcongr
          nlinarith [sq_nonneg (‖u (T₀ + r) x‖ - ‖w (T₀ + r) x‖)]
      _ = 6 * ‖u (T₀ + r) x‖ ^ 2 + 6 * ‖w (T₀ + r) x‖ ^ 2 := by ring
  have h3 : ∀ i : Fin 3, Continuous (fun x : Space =>
      (u (T₀ + r) x i - w (T₀ + r) x i) ^ 2) := by
    intro i
    exact Continuous.pow ((continuous_apply i).comp hgv) 2
  have hmeas : Measurable (fun x : Space =>
      ∑ i : Fin 3, (u (T₀ + r) x i - w (T₀ + r) x i) ^ 2) := by
    classical
    have heq : (fun x : Space => ∑ i : Fin 3, (u (T₀ + r) x i - w (T₀ + r) x i) ^ 2) =
        fun x => ((u (T₀ + r) x 0 - w (T₀ + r) x 0) ^ 2 +
          (u (T₀ + r) x 1 - w (T₀ + r) x 1) ^ 2) +
            (u (T₀ + r) x 2 - w (T₀ + r) x 2) ^ 2 := by
      funext x
      simp [Fin.sum_univ_three]
    rw [heq]
    refine Measurable.add (Measurable.add ?_ ?_) ?_
    · exact (h3 0).measurable
    · exact (h3 1).measurable
    · exact (h3 2).measurable
  have hmes : AEStronglyMeasurable (fun x : Space =>
      ∑ i : Fin 3, (u (T₀ + r) x i - w (T₀ + r) x i) ^ 2) volume :=
    hmeas.aestronglyMeasurable
  have hintg : Integrable (fun x : Space =>
      ∑ i : Fin 3, (u (T₀ + r) x i - w (T₀ + r) x i) ^ 2) volume := by
    classical
    refine ((hu2.const_mul 6).add (hw2.const_mul 6)).mono' hmes
      (Filter.Eventually.of_forall fun x => by
        simp only [Pi.add_apply,
          Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _),
          Real.norm_of_nonneg (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6)
            (sq_nonneg _)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg _)))]
        exact hdom x)
  have hzero_int : ∫ x : Space, ∑ i : Fin 3, (u (T₀ + r) x i - w (T₀ + r) x i) ^ 2 = 0 := by
    have hident : Y r = ∫ x : Space,
        ∑ i : Fin 3, (u (T₀ + r) x i - w (T₀ + r) x i) ^ 2 := by
      unfold Y Navier.kineticEnergy
      rfl
    rw [← hident]
    exact hYr
  have hae : (fun x : Space => ∑ i : Fin 3, (u (T₀ + r) x i - w (T₀ + r) x i) ^ 2)
      =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _) hintg).mp hzero_int
  have hae' : (fun x : Space => u (T₀ + r) x - w (T₀ + r) x) =ᵐ[volume] (fun x => 0) := by
    refine hae.mono ?_
    intro x hx
    funext i
    have hz : (u (T₀ + r) x i - w (T₀ + r) x i) ^ 2 ≤
        ∑ j : Fin 3, (u (T₀ + r) x j - w (T₀ + r) x j) ^ 2 :=
      Finset.single_le_sum
        (f := fun j => (u (T₀ + r) x j - w (T₀ + r) x j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hsum : ∑ j : Fin 3, (u (T₀ + r) x j - w (T₀ + r) x j) ^ 2 = 0 := by
      simpa using hx
    have hle0 : (u (T₀ + r) x i - w (T₀ + r) x i) ^ 2 ≤ 0 := hz.trans hsum.le
    exact sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))
  have hpt : (fun x : Space => u (T₀ + r) x - w (T₀ + r) x) = fun x => 0 :=
    continuous_zero hgv hae'
  funext x
  exact sub_eq_zero.mp (congrFun hpt x)

/-- **The primitive for all competitors** — F-026's named residue: every
admissible full-class pair `(u, w)` with common slice at `T₀` carries a §2
envelope on every sub-radius. -/
def FullClassWeakStrongEnvelope : Prop :=
  ∀ (ν : ℝ) (hν : 0 < ν) (T₀ T L R : ℝ) (hT₀ : 0 ≤ T₀) (hT₀T : T₀ < T) (hL : 0 < L)
    (hR : 0 ≤ R) (hRT : R ≤ T - T₀) (hRL : R ≤ L)
    (u : VelocityEvolution) (p : PressureEvolution)
    (w : VelocityEvolution) (q : PressureEvolution),
    SolvesBefore ν T u p → SolvesFrom ν T₀ L w q → w T₀ = u T₀ →
      ∃ a : ℝ → ℝ, WeakStrongEnergyEnvelope u w T₀ R a

/-- **F-026 reduced.**  `FullClassRestartUniqueness` — the statement the
full-class engine silently contains (F-023), needed by
`datumRestartIn_of_budget_propagation_uniqueness` — follows from the single
analytic primitive `FullClassWeakStrongEnvelope` of §2.  The crown's
uniqueness leaf is now a named variable-coefficient Gronwall envelope whose
two legs (rate integrability / gap-energy continuity) are individually
identified: the first is the Serrin estimate, the second is the content
`Analysis.CarrierTimeContinuityObstruction` proves NOT structural for the
full class. -/
theorem fullClassRestartUniqueness_of_envelope (h : FullClassWeakStrongEnvelope) :
    FullClassRestartUniqueness := by
  intro ν hν T₀ T L hT₀ hT₀T hL u p w q hsol hw hw0 t ht htT htL
  set r := t - T₀ with hrdef
  have hr0 : 0 ≤ r := by rw [hrdef]; linarith
  have hrT : r < T - T₀ := by rw [hrdef]; linarith
  have hrL : r < L := by rw [hrdef]; linarith
  set R : ℝ := (r + min (T - T₀) L) / 2 with hRdef
  have hmin : r < min (T - T₀) L := lt_min hrT hrL
  have hrR : r < R := by rw [hRdef]; linarith
  have hR0 : 0 ≤ R := by rw [hRdef]; linarith [min_le_left (T - T₀) L]
  have hRT : R ≤ T - T₀ := by
    rw [hRdef]
    linarith [min_le_left (T - T₀) L]
  have hRL : R ≤ L := by
    rw [hRdef]
    linarith [min_le_right (T - T₀) L]
  obtain ⟨a, henv⟩ := h ν hν T₀ T L R hT₀ hT₀T hL hR0 hRT hRL u p w q hsol hw hw0
  have hagree := fullClassAgreement_of_envelope hν hT₀ hT₀T hsol hw hw0 hR0 hRT hRL henv r
    ⟨hr0, hrR⟩
  rw [show T₀ + r = t by rw [hrdef]; linarith] at hagree
  exact hagree

/-- The same through the class-threaded leaf the engine actually consumes. -/
theorem restartUniquenessIn_trivial_of_envelope (h : FullClassWeakStrongEnvelope) :
    RestartUniquenessIn trivialClass :=
  restartUniquenessIn_trivial_iff.mpr (fullClassRestartUniqueness_of_envelope h)

end Navier.Analysis.FullClassWeakStrong

set_option pp.fullNames true in
#check @Navier.Analysis.FullClassWeakStrong.gronwall_zero_subinterval
set_option pp.fullNames true in
#check @Navier.Analysis.FullClassWeakStrong.fullClassAgreement_of_envelope
set_option pp.fullNames true in
#check @Navier.Analysis.FullClassWeakStrong.fullClassRestartUniqueness_of_envelope
set_option pp.fullNames true in
#check @Navier.Analysis.FullClassWeakStrong.restartUniquenessIn_trivial_of_envelope
set_option pp.fullNames true in
#print axioms Navier.Analysis.FullClassWeakStrong.gronwall_zero_subinterval
set_option pp.fullNames true in
#print axioms Navier.Analysis.FullClassWeakStrong.fullClassAgreement_of_envelope
set_option pp.fullNames true in
#print axioms Navier.Analysis.FullClassWeakStrong.fullClassRestartUniqueness_of_envelope
set_option pp.fullNames true in
#print axioms Navier.Analysis.FullClassWeakStrong.restartUniquenessIn_trivial_of_envelope
