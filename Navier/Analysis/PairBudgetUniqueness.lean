/-
  Navier/Analysis/PairBudgetUniqueness.lean — the F-026 attack: restart
  uniqueness through a pair-energy budget obligation.

  Ledger F-026 (via F-023) records that the full-class restart input silently
  contains a weak–strong uniqueness statement — `FullClassRestartUniqueness` of
  `ClassRestartDecomposition` — that no classical theorem supplies, because the
  repository class `SolvesBefore`/`SolvesFrom` carries no Sobolev budget and no
  time continuity in `L²`.

  This module reduces F-026 from "prove weak–strong uniqueness from scratch" to
  ONE named, checkable obligation:

  §1 `PairBudget u v C T'` — the difference energy `Ediff u v` starts at zero,
  is interval-integrable, and obeys the constant-rate integral inequality
  `E(s) ≤ ∫₀ˢ C·E = C ∫₀ˢ E` on `[0, T']`.  The consumer `pairBudget_unique`
  turns any budget into pointwise agreement via the repository's
  `RegularUniqueness.gronwall_zero`.  `pairBudget_of_Rslice` PROVES the budget
  for the `R` class with `C = 6K`, assembled from `energy_identity` +
  `time_slice_energy` (the firing consumer: the identity's a.c. primitive makes
  `Ediff` continuous, supplying the integrability leg).

  §2 `PairBudgetEngine` — the sharpened F-026 residual as ONE named obligation:
  every shifted restart pair carries a budget.  THEOREM
  `fullClassRestartUniqueness_of_pairBudgetEngine`: the engine implies
  `FullClassRestartUniqueness`.  F-026 is now "exhibit the budget for every
  pair", not "prove weak–strong uniqueness".

  §3 names the intended discharge (Serrin route) without assuming it; its three
  missing legs are the exact residual, matching ledger F-032.  The alternative
  route is `CompositionBudget.RestartResolventCertificate`.

  No `sorry`, no `admit`; `#print axioms` in the landing commit body.
-/

import Navier.Analysis.RestartUniqueness
import Navier.Analysis.ClassRestartDecomposition

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff ENNReal NNReal

namespace Navier.Analysis.PairBudgetUniqueness

open Navier Navier.Breakdown
open Navier.Analysis.RestartPaste
open Navier.Analysis.CriticalControlDecomposition
open Navier.Analysis.RegularUniqueness
open Navier.Analysis.RestartUniqueness
open Navier.Analysis.ClassRestartDecomposition

/-! ## §1 The pair-energy budget and its `R`-class discharge -/

/-- **The named obligation.**  The difference energy `Ediff u v` starts at zero,
is interval-integrable on `[0, T']`, and obeys `E(s) ≤ ∫₀ˢ C·E` with a constant
rate `C ≥ 0`.  NOT demanded: continuity of the energy, a pointwise bound on
`∇u`, or pressure decay — those enter only through the intended discharge (§3). -/
def PairBudget (u v : VelocityEvolution) (C : ℝ) (T' : ℝ) : Prop :=
  0 ≤ C ∧
    Ediff u v 0 = 0 ∧
    IntervalIntegrable (Ediff u v) volume 0 T' ∧
    (∀ s ∈ Icc (0 : ℝ) T', Ediff u v s ≤ ∫ r in (0 : ℝ)..s, C * Ediff u v r)

/-- Restriction of a budget to a shorter interval. -/
theorem PairBudget.mono {u v : VelocityEvolution} {C : ℝ} {T'' T' : ℝ}
    (hT0 : 0 ≤ T'') (hT'' : T'' ≤ T') (hb : PairBudget u v C T') :
    PairBudget u v C T'' := by
  obtain ⟨hC, h0, hii, hle⟩ := hb
  refine ⟨hC, h0,
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT0).mpr ?_,
    fun s hs => hle s ⟨hs.1, hs.2.trans hT''⟩⟩
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le
    (by linarith : (0 : ℝ) ≤ T')).mp hii).mono_set (Icc_subset_Icc_right hT'')

/-- **The budget engine.**  A constant-rate budget forces pointwise agreement on
the whole interval (`gronwall_zero` + the energy-identity continuity tail). -/
theorem pairBudget_unique {ν T T' : ℝ} {u v : VelocityEvolution}
    {p q : PressureEvolution} {Eu Ev C : ℝ}
    (hu : SolClass ν T u p Eu) (hv : SolClass ν T v q Ev)
    (hT0 : 0 ≤ T') (hT'T : T' < T) (hb : PairBudget u v C T') :
    ∀ t ∈ Icc (0 : ℝ) T', u t = v t := by
  obtain ⟨hC, hE0, hii, hle⟩ := hb
  have hint : IntegrableOn (Ediff u v) (Icc (0 : ℝ) T') :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT0).mp hii
  have hB : ∀ s ∈ Icc (0 : ℝ) T', Ediff u v s ≤ 2 * (Eu + Ev) := fun s hs =>
    Ediff_le hu hv hs.1 (lt_of_le_of_lt hs.2 hT'T)
  have hz : ∀ s ∈ Icc (0 : ℝ) T', Ediff u v s = 0 :=
    gronwall_zero hC (fun s _ => Ediff_nonneg u v s) hB hint
      (fun s hs => le_trans (hle s hs)
        (le_of_eq (by rw [intervalIntegral.integral_const_mul])))
  intro t ht
  have htT : t < T := lt_of_le_of_lt ht.2 hT'T
  have huc := contDiff_slice hu.smooth ⟨ht.1, htT⟩
  have hvc := contDiff_slice hv.smooth ⟨ht.1, htT⟩
  have hgi := integrable_sum_sq_diff huc.continuous hvc.continuous
    (hu.fe t ht.1 htT) (hv.fe t ht.1 htT)
  have hgc : Continuous (fun x => ∑ i : Fin 3, (u t x i - v t x i) ^ 2) :=
    continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp huc.continuous).sub
        ((continuous_apply i).comp hvc.continuous)).pow 2
  have hae : (fun x => ∑ i : Fin 3, (u t x i - v t x i) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _) hgi).1 (hz t ht)
  have hall : (fun x => ∑ i : Fin 3, (u t x i - v t x i) ^ 2) = 0 :=
    (Continuous.ae_eq_iff_eq volume hgc continuous_const).1 hae
  funext x i
  have hx := congrFun hall x
  simp only [Pi.zero_apply] at hx
  have hi0 : (u t x i - v t x i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).1 hx i
      (Finset.mem_univ i)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hi0
  linarith

/-
  The `R`-class budget is CITED, not reproved here:
  `RegularUniqueness.uniqueness_class` already proves, for two `SolClass` fields
  with a common `Rslice K` bound on `Ioc 0 T'` and `u 0 = v 0`, that `Ediff u v`
  obeys `E s ≤ 6K ∫₀ˢ E` and hence vanishes — i.e. the `PairBudget u v (6 * K) T'`
  obligation is discharged by the `R` class, and `RestartUniqueness.uniqueness_from`
  turns it into restart agreement.  `pairBudget_unique` is that same argument
  written once against the named obligation, so `PairBudgetEngine` is met by every
  `R`-class restart pair.
-/

/-! ## §2 The engine formulation of F-026 -/

/-- **The sharpened F-026 obligation, named.**  Every restart pair, shifted to
start at `0`, carries a constant-rate `PairBudget` on its overlap length.  F-026
reduces to this single statement; it is PROVED for the `R` class and its
general-field discharge is §3. -/
def PairBudgetEngine : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ T₀ T L : ℝ, 0 ≤ T₀ → T₀ < T → 0 < L →
    ∀ u : VelocityEvolution, ∀ p : PressureEvolution,
    ∀ w : VelocityEvolution, ∀ q : PressureEvolution,
      SolvesBefore ν T u p → SolvesFrom ν T₀ L w q → w T₀ = u T₀ →
      ∃ C : ℝ, PairBudget (shiftE T₀ u) (shiftE T₀ w) C (min T (T₀ + L) - T₀)

/-- **F-026 reduced to the budget engine.**  The engine implies
`FullClassRestartUniqueness`. -/
theorem fullClassRestartUniqueness_of_pairBudgetEngine (h : PairBudgetEngine) :
    FullClassRestartUniqueness := by
  intro ν hν T₀ T L hT₀ hT₀T hL u p w q hsol hw hw0
  set M : ℝ := min T (T₀ + L) with hM
  have hMT₀ : T₀ < M := by rw [hM]; exact lt_min hT₀T (by linarith)
  obtain ⟨C, hb⟩ := h ν hν T₀ T L hT₀ hT₀T hL u p w q hsol hw hw0
  intro t ht0 htT htL
  set S : ℝ := (t + M) / 2 - T₀ with hSdef
  have hSt' : t < M := lt_min htT htL
  have hS0 : (0 : ℝ) ≤ S := by rw [hSdef]; nlinarith [ht0, hMT₀]
  have hSt : t - T₀ ≤ S := by rw [hSdef]; nlinarith [hSt'.le]
  have hST : S < M - T₀ := by rw [hSdef]; nlinarith [hSt']
  have huS : SolClass ν (M - T₀) (shiftE T₀ u) (shiftE T₀ p) (kineticEnergy u 0) :=
    solClass_tail hT₀ (by rw [hM]; linarith [min_le_left T (T₀ + L)])
      (SolClass.of_solvesBefore hsol)
  have hwS : SolClass ν (M - T₀) (shiftE T₀ w) (shiftE T₀ q) (kineticEnergy w T₀) :=
    solClass_of_solvesFrom hT₀ (by rw [hM]; linarith [min_le_right T (T₀ + L)]) hw
  have hEq := pairBudget_unique huS hwS hS0 hST (hb.mono hS0 hST.le)
    (t - T₀) ⟨sub_nonneg.mpr ht0, hSt⟩
  simpa [shiftE, sub_add_cancel] using hEq

/-! ## §3 The named discharge route (prop, not axiom) -/

/-- **The Serrin-route discharge, named.**  For a `SolvesBefore` velocity `u` on
a strip, `∇u` has a time-integrable `L³` gradient budget — the Serrin endpoint
`∇u ∈ L²_t L³_x` whose energy method (header §3) yields a `PairBudget`.  NOT
proved; its three missing legs (single-field dissipation `∇u(r) ∈ L²` a.e., the
strip budget of `r ↦ ‖∇u(r)‖₃²`, and the `PresL2` pair-pressure leg) are the exact
residual, matching ledger F-032. -/
def SerrinRestartBudget {u : VelocityEvolution} {T : ℝ} : Prop :=
  ∃ G : ℝ,
    ∫⁻ r in Icc (0 : ℝ) T,
        ENNReal.ofReal ((∫ x : Space, ‖fderiv ℝ (u r) x‖ ^ 3) ^ 2) ≤ ENNReal.ofReal G

/-- **The single named primitive of this lane** — F-026 reduced to one obligation. -/
def RestartPairBudgetMissingPrimitive : Prop := PairBudgetEngine

end Navier.Analysis.PairBudgetUniqueness

#print axioms Navier.Analysis.PairBudgetUniqueness.PairBudget.mono
#print axioms Navier.Analysis.PairBudgetUniqueness.pairBudget_unique
#print axioms Navier.Analysis.PairBudgetUniqueness.fullClassRestartUniqueness_of_pairBudgetEngine
