import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Navier.Analysis.ClassRestartDecomposition

/-!
# Restart-depth composition calculus and the F-027 persistence obstruction

Ledger `F-027` records that the `H^s` instantiation of the class-restart crown
(`Analysis.ClassRestartDecomposition`, `Analysis.ClassRestartLocallyUniform`) is
blocked: *Schwartz slices do not persist along the crown route*.  This module
turns that prose into a checkable statement at the layer where the claim is a
theorem: the **depth-composition of the restart steps**.

An abstract ladder of averaged maps provides a scalar model for restart depth.
The NONLIN composition calculus
(`reality: Reality/Projection/Nonlinear/{Resolvent,Firmly,Calculus}.lean`, branch
`origin/lane/NONLIN-1212`) composes `α`- and `β`-averaged steps into a
`γ = α + β − αβ` step.  The connection between this law and the actual Navier restart map remains an
analytic obligation. The scalar recurrence is

    γ₀ = 0,   γ₍ₙ₊₁₎ = γₙ + αₙ − γₙ·αₙ,      1 − γₙ = ∏ₖ<ₙ (1 − αₖ),

and §1 proves it with the exact equivalence: **a uniform averagedness margin
survives all depths iff the per-step defects `αₖ` are summable**.  §2 proves the
dual ladder estimate — a budget chain with per-step expansion factors
`1 + δₖ`, `Σ δₖ < ∞`, stays below `x₀ · exp(Σ δ)` uniformly in depth.

§3 mints the **non-implication** (the `AveragedClosureNonImplication` pattern,
extended from the averaged-transfer gap to the restart-depth gap): at the model
layer where this is genuinely provable, there is a step chain in which every
step preserves finiteness of the budget and the per-step defect tends to `0`
(the steps are asymptotically exact), yet **no fixed budget bound persists
across depth** — the harmonic chain has the exact closed form
`∏ₖ (1 + δₖ) = (n+2)/2`.  Per-step slice preservation therefore does NOT imply
depth-uniform slice persistence: the crown's persistence leaf is not a formal
consequence of local restart estimates, however sharp each step individually
is.  The missing input is exactly §1/§2's summability.  This is the formalized
content of F-027's "the constants must stay summable across depth"; it is a
statement about the calculus layer, not a Navier–Stokes claim (same posture as
§2 of `Navier.Transfer.AveragedClosureNonImplication`, whose header this file
extends and does not duplicate).

§4 carries the condition into the repository's own vocabulary and lands it as a
provider: a *rung envelope* — every subinterval of a `SolvesBefore` member
grows the budget `B` by at most `1 + ∫ e` — with an `L¹(ℝ≥0)` defect density
`e` gives `BudgetPropagationIn` for the finiteness class
`sliceClass (fun u => B u < ⊤)` (the class laws hold for arbitrary predicates
by the construction of `sliceClass`).  Named consumers:
`datumRestartIn_of_budget_propagation_uniqueness` (second leaf of the class
restart engine) and through it `wholeSpaceGlobalRegularity_of_classBudgetRestart`.

## What is NOT claimed

Nothing here proves the rung envelope for Navier–Stokes: `e ∈ L¹(ℝ≥0)` for the
true restart ladder is exactly the reduced residual of F-027 (its analytic face
is the damped-`Hˢ` estimate feeding `Analysis.EnvelopePropagation`'s P2–P4
rungs, and the resolvent constants of the mild step map in the NONLIN
calculus).  No `sorry`, no axiomatized primitive: `RungDefectIntegrable` and
`SolvesBeforeRungEnvelope` are `def`s over the repository's own solution
clauses, and §3 shows the condition is not automatic.

Conventions: `autoImplicit false`, quantification over every depth / every
subinterval (no enumerations), audited with `#print axioms` (landing commit
body).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Navier.Analysis.RestartDepthCalculus

open Navier Navier.Analysis.CriticalControlDecomposition
open Navier.Analysis.ClassRestartDecomposition

/-! ## §1 the composition recurrence and the margin–summability equivalence -/

/-- One composition step of the averagedness constants: `gammaStep γ α = γ + α − γ·α`
is the `γ = α + β − αβ` law applied to the running constant `γ` and the new step
constant `α`. -/
def gammaStep (γ α : ℝ) : ℝ := γ + α - γ * α

/-- The scalar recurrence shadowing the resolvent composition law, started at `0`:
`γ₍ₙ₊₁₎ = gammaStep γₙ αₙ`. -/
def gammaChain (α : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => gammaStep (gammaChain α n) (α n)

/-- **Closed form of the composition.** `1 − gammaChain α n = ∏ k < n, (1 − α k)`:
each resolvent-type step multiplies the margin by `1 − α`. -/
theorem one_sub_gammaChain (α : ℕ → ℝ) :
    ∀ n : ℕ, 1 - gammaChain α n = ∏ k ∈ Finset.range n, (1 - α k) := by
  intro n
  induction n with
  | zero => simp [gammaChain]
  | succ k ih =>
      show 1 - gammaStep (gammaChain α k) (α k) = _
      have hstep : 1 - gammaStep (gammaChain α k) (α k) =
          (1 - gammaChain α k) * (1 - α k) := by
        unfold gammaStep
        ring
      rw [hstep, ih, Finset.prod_range_succ]

/-- The margin is nonincreasing in depth when every defect lies in `[0, 1]`. -/
private theorem margin_antitone (α : ℕ → ℝ) (h0 : ∀ k, 0 ≤ α k) (h1 : ∀ k, α k ≤ 1)
    (n m : ℕ) (hnm : n ≤ m) :
    ∏ k ∈ Finset.range m, (1 - α k) ≤ ∏ k ∈ Finset.range n, (1 - α k) := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_refl _
  | succ k hk ih =>
      have hstep' : ∏ i ∈ Finset.range (k + 1), (1 - α i) ≤
          ∏ i ∈ Finset.range k, (1 - α i) := by
        rw [Finset.prod_range_succ]
        have hpnon : 0 ≤ ∏ i ∈ Finset.range k, (1 - α i) :=
          Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h1 i)
        have hle1 : (1 : ℝ) - α k ≤ 1 := by linarith [h0 k]
        simpa [mul_one] using mul_le_mul_of_nonneg_left hle1 hpnon
      exact hstep'.trans ih

/-- Weierstrass (union-bound) form: `1 − Σ f ≤ ∏ (1 − f)` for values in `[0, 1]`. -/
private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have h0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
      have hS : 0 ≤ ∑ i ∈ s, f i :=
        Finset.sum_nonneg (fun i hi => hf0 i (Finset.mem_insert.mpr (Or.inr hi)))
      have hrec := ih (fun i hi => hf0 i (Finset.mem_insert.mpr (Or.inr hi)))
        (fun i hi => hf1 i (Finset.mem_insert.mpr (Or.inr hi)))
      have hfa : (0 : ℝ) ≤ 1 - f a := by
        have := hf1 a (Finset.mem_insert_self a s)
        linarith
      have hmul2 : 0 ≤ (1 - f a) * ∑ i ∈ s, f i := mul_nonneg hfa hS
      nlinarith [mul_nonneg h0 hS, hrec]

/-- Exponential Weierstrass: `∏ (1 − α) ≤ exp(−Σ α)` for values in `[0, 1]`. -/
private theorem prod_one_sub_le_exp_neg_sum (α : ℕ → ℝ) (n : ℕ) (_h0 : ∀ k, 0 ≤ α k)
    (h1 : ∀ k, α k ≤ 1) :
    ∏ k ∈ Finset.range n, (1 - α k) ≤ Real.exp (-(∑ k ∈ Finset.range n, α k)) := by
  calc ∏ k ∈ Finset.range n, (1 - α k) ≤ ∏ k ∈ Finset.range n, Real.exp (-(α k)) :=
        Finset.prod_le_prod₀ (fun k _ => sub_nonneg.mpr (h1 k))
          (fun k _ => Real.one_sub_le_exp_neg (α k))
    _ = Real.exp (∑ k ∈ Finset.range n, -(α k)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(∑ k ∈ Finset.range n, α k)) :=
        congrArg Real.exp (Finset.sum_neg_distrib (fun k => α k))

/-- **Uniform margin ⟸ summable defects.**  If `Σ αₖ < ∞` and every `αₖ < 1`,
the composed margin stays bounded away from `0` at every depth.  This is the
forward half of the equivalence: summable per-step averagedness defects give
the DEPTH-UNIFORM averagedness bound that slice persistence needs. -/
theorem exists_pos_forall_ge_prod_one_sub (α : ℕ → ℝ) (h0 : ∀ k, 0 ≤ α k)
    (h1 : ∀ k, α k < 1) (hs : Summable α) :
    ∃ m : ℝ, 0 < m ∧ ∀ n : ℕ, m ≤ ∏ k ∈ Finset.range n, (1 - α k) := by
  classical
  -- Tail control: a distance form of the Cauchy criterion for the partial sums.
  have hcau : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∑ k ∈ Finset.Ico N n, α k < (1 : ℝ) / 2 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.hasSum.tendsto_sum_nat
        ((1 : ℝ) / 4) (by norm_num)
    refine ⟨N, fun n hn => ?_⟩
    have hsplit : ∑ k ∈ Finset.range n, α k =
        ∑ k ∈ Finset.range N, α k + ∑ k ∈ Finset.Ico N n, α k :=
      (Finset.sum_range_add_sum_Ico α hn).symm
    have hd1 : |(∑ k ∈ Finset.range n, α k) - ∑' i, α i| < (1 : ℝ) / 4 := by
      simpa [Real.dist_eq] using hN n hn
    have hd0 : |(∑ k ∈ Finset.range N, α k) - ∑' i, α i| < (1 : ℝ) / 4 := by
      simpa [Real.dist_eq] using hN N (le_refl N)
    simp only [abs_lt] at hd1 hd0
    linarith [hsplit]
  obtain ⟨N, hN⟩ := hcau
  have hpos : 0 < ∏ k ∈ Finset.range N, (1 - α k) :=
    Finset.prod_pos (fun k _ => by linarith [h1 k])
  refine ⟨(∏ k ∈ Finset.range N, (1 - α k)) / 2, by positivity, ?_⟩
  intro n
  by_cases hnN : n ≤ N
  · exact (half_le_self (le_of_lt hpos)).trans
      (margin_antitone α h0 (fun k => le_of_lt (h1 k)) n N hnN)
  · have hNn : N ≤ n := by omega
    have hun : Finset.range N ∪ Finset.Ico N n = Finset.range n := by
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range N) (Finset.Ico N n) := by
      rw [Finset.disjoint_left]
      intro k h1' h2'
      simp only [Finset.mem_range, Finset.mem_Ico] at h1' h2'
      omega
    have htail : ∑ k ∈ Finset.Ico N n, α k < (1 : ℝ) / 2 := hN n hNn
    have hweier : 1 - ∑ k ∈ Finset.Ico N n, α k ≤
        ∏ k ∈ Finset.Ico N n, (1 - α k) :=
      one_sub_sum_le_prod_one_sub (Finset.Ico N n) α (fun k _ => h0 k)
        (fun k _ => le_of_lt (h1 k))
    calc (∏ k ∈ Finset.range N, (1 - α k)) / 2
        ≤ (∏ k ∈ Finset.range N, (1 - α k)) * (1 - ∑ k ∈ Finset.Ico N n, α k) := by
          have h2 : (0 : ℝ) ≤ (1 : ℝ) / 2 - ∑ k ∈ Finset.Ico N n, α k := by linarith
          nlinarith [mul_nonneg (le_of_lt hpos) h2]
      _ ≤ (∏ k ∈ Finset.range N, (1 - α k)) * ∏ k ∈ Finset.Ico N n, (1 - α k) :=
          mul_le_mul_of_nonneg_left hweier (le_of_lt hpos)
      _ = ∏ k ∈ Finset.range n, (1 - α k) := by rw [← hun, Finset.prod_union hdisj]

/-- **⟹ direction.**  If a depth-uniform positive margin exists, the defects are
summable: `Σ αₖ ≤ −ln ∏(1−α)` via the exponential Weierstrass bound, and the
margin pins the partial sums. -/
theorem summable_of_margin_pos (α : ℕ → ℝ) (h0 : ∀ k, 0 ≤ α k) (h1 : ∀ k, α k ≤ 1)
    (h : ∃ m : ℝ, 0 < m ∧ ∀ n : ℕ, m ≤ ∏ k ∈ Finset.range n, (1 - α k)) :
    Summable α := by
  classical
  obtain ⟨hm, hmpos, hle⟩ := h
  have hlt : ∀ k, α k < 1 := by
    intro k
    by_contra! hcontra
    have hz : ∏ i ∈ Finset.range (k + 1), (1 - α i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range_succ_iff.mpr (le_refl k)) (by linarith [h1 k])
    linarith [hle (k + 1), hz]
  refine summable_of_sum_range_le (f := α) (c := -(Real.log hm)) (fun k => h0 k) ?_
  intro n
  have hpos : 0 < ∏ k ∈ Finset.range n, (1 - α k) :=
    Finset.prod_pos (fun k _ => by linarith [hlt k])
  have key : ∑ k ∈ Finset.range n, α k ≤ -(Real.log hm) := by
    have h1' : Real.log hm ≤ Real.log (∏ k ∈ Finset.range n, (1 - α k)) :=
      Real.log_le_log hmpos (hle n)
    have h2' : Real.log (∏ k ∈ Finset.range n, (1 - α k)) ≤
        Real.log (Real.exp (-(∑ k ∈ Finset.range n, α k))) :=
      Real.log_le_log hpos (prod_one_sub_le_exp_neg_sum α n h0 h1)
    have h3' : Real.log (Real.exp (-(∑ k ∈ Finset.range n, α k))) =
        -(∑ k ∈ Finset.range n, α k) := Real.log_exp _
    linarith
  exact key

/-- **The equivalence.**  A depth-uniform averagedness margin exists iff the
per-step defects are summable: the exact form in which "slices persist iff the
restart-composition constants stay summable across depth" is a theorem at the
calculus layer.  The non-summable side is witnessed concretely in §3. -/
theorem margin_uniform_iff_summable (α : ℕ → ℝ) (h0 : ∀ k, 0 ≤ α k) (h1 : ∀ k, α k < 1) :
    (∃ m : ℝ, 0 < m ∧ ∀ n : ℕ, m ≤ ∏ k ∈ Finset.range n, (1 - α k)) ↔ Summable α :=
  ⟨fun h => summable_of_margin_pos α h0 (fun k => le_of_lt (h1 k)) h,
    exists_pos_forall_ge_prod_one_sub α h0 h1⟩

/-! ## §2 the depth-uniform budget bound from summable per-step expansion -/

/-- Partial sums of a nonnegative summable series are bounded by the total. -/
private theorem sum_range_le_tsum (f : ℕ → ℝ) (hf : Summable f) (h0 : ∀ k, 0 ≤ f k)
    (n : ℕ) : ∑ k ∈ Finset.range n, f k ≤ ∑' k, f k :=
  hf.sum_le_tsum (Finset.range n) (fun i _ => h0 i)

/-- **Depth-uniform estimate.**  A budget chain with per-step expansion
`x₍ₖ₊₁₎ ≤ (1 + δₖ)·xₖ`, `δₖ ≥ 0`, `Σ δₖ < ∞`, stays below `x₀ · exp(Σ δ)` at
every depth.  This is the exact form of the estimate F-027's slice persistence
needs: boundedness of the budget uniformly in the restart depth. -/
theorem budget_chain_bound (x δ : ℕ → ℝ) (hx0 : 0 ≤ x 0) (hδ : ∀ k, 0 ≤ δ k)
    (hstep : ∀ k, x (k + 1) ≤ (1 + δ k) * x k) (hs : Summable δ) :
    ∀ n : ℕ, x n ≤ x 0 * Real.exp (∑' k, δ k) := by
  classical
  have hprod : ∀ n : ℕ, x n ≤ x 0 * ∏ k ∈ Finset.range n, (1 + δ k) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        calc x (k + 1) ≤ (1 + δ k) * x k := hstep k
          _ ≤ (1 + δ k) * (x 0 * ∏ j ∈ Finset.range k, (1 + δ j)) :=
              mul_le_mul_of_nonneg_left ih (by linarith [hδ k])
          _ = x 0 * ∏ j ∈ Finset.range (k + 1), (1 + δ j) := by
              rw [Finset.prod_range_succ]
              ring
  intro n
  refine (hprod n).trans (mul_le_mul_of_nonneg_left ?_ hx0)
  calc ∏ k ∈ Finset.range n, (1 + δ k) ≤ ∏ k ∈ Finset.range n, Real.exp (δ k) :=
        Finset.prod_le_prod₀ (fun k _ => by linarith [hδ k]) (fun k _ => by
          rw [add_comm]
          exact Real.add_one_le_exp (δ k))
    _ = Real.exp (∑ k ∈ Finset.range n, δ k) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' k, δ k) :=
        Real.exp_le_exp.mpr (sum_range_le_tsum δ hs hδ n)

/-! ## §3 the minted non-implication: per-step preservation is not
depth-uniform persistence -/

/-- The harmonic defects `1/(n+2)` are not summable (shifted harmonic series). -/
private theorem harmonic_not_summable : ¬ Summable (fun k : ℕ => ((k : ℝ) + 2)⁻¹) := by
  intro hs
  have hfun : (fun k : ℕ => ((k : ℝ) + 2)⁻¹) =
      (fun n : ℕ => (n : ℝ)⁻¹) ∘ (fun k : ℕ => k + 2) := by
    funext k
    simp [Nat.cast_add]
  have h2 : Summable (fun n : ℕ => (n : ℝ)⁻¹) :=
    (summable_nat_add_iff 2).mp (Eq.mp (congrArg Summable hfun) hs)
  exact Real.not_summable_natCast_inv h2

/-- **Per-step slice preservation does not imply depth-uniform persistence** —
the F-027 obstruction, minted as a named non-implication in the
`AveragedClosureNonImplication` posture (a statement of the calculus layer,
witnessed concretely, not a Navier–Stokes claim).  There is a defect chain and
a budget chain along which:

* every step is an exact finite multiplication `x ↦ (1 + δₖ)·x` with `δₖ ≥ 0`
  and `δₖ → 0` — the restart steps are **asymptotically exact**; each slice is
  individually bounded (`∀ n, ∃ B, x n ≤ B`, the model image of
  `sliceClass (fun u => B u < ⊤)`-membership at every fixed depth); and yet
* `∀ C, ∃ n, C < x n`: **no fixed budget bound persists across depth** — the
  exact closed form is `x n = (n+2)/2`, i.e. the telescoping product identity
  `∏ k < n, (1 + 1/(k+2)) = (n+2)/2` used below.

The defect chain violates precisely the hypotheses of `budget_chain_bound` and
`margin_uniform_iff_summable` (`harmonic_not_summable`).  Hence the
class-restart persistence leaf is not a formal consequence of per-step restart
estimates however sharp: the additional input required — `Σₖ δₖ < ∞` in depth,
i.e. an `L¹` defect density in the continuum form §4 — is the reduced residual
of ledger `F-027`. -/
theorem perStepSlicePreservation_notImplying_depthUniformPersistence :
    ∃ (δ : ℕ → ℝ) (x : ℕ → ℝ),
      (∀ k, 0 ≤ δ k) ∧
      (Tendsto δ atTop (𝓝 0)) ∧
      (∀ n : ℕ, x (n + 1) = (1 + δ n) * x n) ∧
      (∀ n : ℕ, ∃ B : ℝ, x n ≤ B) ∧
      (∀ C : ℝ, ∃ n : ℕ, C < x n) := by
  refine ⟨fun k => ((k : ℝ) + 2)⁻¹, fun n => ((n : ℝ) + 2) / 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    positivity
  · have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp h1
  · intro n
    dsimp only
    rw [Nat.cast_add, Nat.cast_one]
    have hk : (0 : ℝ) < n + 2 := by positivity
    field_simp
    ring
  · intro n
    exact ⟨((n : ℝ) + 2) / 2 + 1, by linarith⟩
  · intro C
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * C)
    refine ⟨n, ?_⟩
    show C < ((n : ℝ) + 2) / 2
    linarith

/-! ## §4 the rung envelope: carrying summability into the repository's clauses -/

/-- **`L¹(ℝ≥0)` defect density.**  `e ≥ 0`, interval-integrable on every interval,
with running integral bounded on the half-line: the continuum image of
`Σₖ δₖ < ∞`, the hypothesis of `budget_chain_bound`. -/
def RungDefectIntegrable (e : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ e t) ∧ (∀ s t : ℝ, IntervalIntegrable e volume s t) ∧
    ∃ E : ℝ, ∀ t, 0 ≤ t → ∫ r in (0 : ℝ)..t, e r ≤ E

/-- **The rung envelope.**  A budget `B` obeys the envelope of density `e` along
`SolvesBefore` members if every subinterval through the terminal time grows the
budget by at most `1 + ∫ e`. This is a sufficient estimate. The same density
is required for all viscosities, horizons, and solutions. -/
def SolvesBeforeRungEnvelope (B : VelocityField → ℝ≥0∞) (e : ℝ → ℝ) : Prop :=
  ∀ (ν : ℝ) (T : ℝ) (u : VelocityEvolution) (p : PressureEvolution),
    SolvesBefore ν T u p →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        B (u t) ≤ (1 + ENNReal.ofReal (∫ r in s..t, e r)) * B (u s)

/-- **Budget propagation from an integrable rung envelope.**  §2 landed in the
repository's vocabulary: the finiteness class `sliceClass (fun u => B u < ⊤)`
(a genuine `SolutionClass` by `sliceClass`'s construction, no closure needed)
satisfies `BudgetPropagationIn B N` for every critical quantity `N`, with
budget `K = K₀·(1 + ∫₀^∞ e)` depending only on the datum's initial budget and
the total defect. The estimate uses the subinterval starting at zero and stops
before the terminal time. It does not need the `N T u ≤ M` hypothesis. Named
consumers: `datumRestartIn_of_budget_propagation_uniqueness` and
`wholeSpaceGlobalRegularity_of_classBudgetRestart`. -/
theorem budgetPropagationIn_of_rungEnvelope
    (B : VelocityField → ℝ≥0∞) (N : CriticalQuantity) (e : ℝ → ℝ)
    (he : RungDefectIntegrable e) (henv : SolvesBeforeRungEnvelope B e)
    (hdata : ∀ (u₀ : SchwartzVelocity), ∃ K₀ : ℝ≥0,
      B (fun x => u₀ x) ≤ (K₀ : ℝ≥0∞)) :
    BudgetPropagationIn (sliceClass (fun u => B u < ⊤)) B N := by
  classical
  obtain ⟨he0, heint, E, hE⟩ := he
  have hEpos : (0 : ℝ) ≤ E := by
    have := hE 0 (by norm_num)
    simpa using this
  intro ν hν u₀ hu₀ M
  obtain ⟨K₀, hK₀⟩ := hdata u₀
  set Lb : ℝ≥0 := ⟨1 + E, by linarith⟩ with hLb_def
  have hLbc : (Lb : ℝ≥0∞) = (1 : ℝ≥0∞) + ENNReal.ofReal E :=
    calc (Lb : ℝ≥0∞) = ENNReal.ofReal (↑Lb) := ENNReal.coe_nnreal_eq Lb
      _ = ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal E :=
          ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) hEpos
      _ = (1 : ℝ≥0∞) + ENNReal.ofReal E := by rw [ENNReal.ofReal_one]
  refine ⟨K₀ * Lb, fun T hT u p hinit hsol hmem hN t ht htT => ?_⟩
  have hut : u 0 = fun x => u₀ x := by
    funext x
    exact hinit x
  have hB0 : B (u 0) ≤ (K₀ : ℝ≥0∞) := by
    rw [hut]
    exact hK₀
  have hstep : B (u t) ≤ (1 + ENNReal.ofReal (∫ r in (0 : ℝ)..t, e r)) * B (u 0) :=
    henv ν T u p hsol 0 t (le_refl 0) ht (le_of_lt htT)
  have hint : ∫ r in (0 : ℝ)..t, e r ≤ E := hE t ht
  calc B (u t) ≤ (1 + ENNReal.ofReal (∫ r in (0 : ℝ)..t, e r)) * B (u 0) := hstep
    _ ≤ (1 + ENNReal.ofReal E) * (K₀ : ℝ≥0∞) :=
        mul_le_mul' (add_le_add (le_refl 1) (ENNReal.ofReal_le_ofReal hint)) hB0
    _ = (Lb : ℝ≥0∞) * (K₀ : ℝ≥0∞) := by rw [hLbc]
    _ = ((K₀ * Lb : ℝ≥0) : ℝ≥0∞) := by simp [ENNReal.coe_mul, mul_comm]

end Navier.Analysis.RestartDepthCalculus

set_option pp.fullNames true in
#check @Navier.Analysis.RestartDepthCalculus.margin_uniform_iff_summable
set_option pp.fullNames true in
#check @Navier.Analysis.RestartDepthCalculus.budget_chain_bound
set_option pp.fullNames true in
#check @Navier.Analysis.RestartDepthCalculus.perStepSlicePreservation_notImplying_depthUniformPersistence
set_option pp.fullNames true in
#check @Navier.Analysis.RestartDepthCalculus.budgetPropagationIn_of_rungEnvelope
set_option pp.fullNames true in
#print axioms Navier.Analysis.RestartDepthCalculus.one_sub_gammaChain
set_option pp.fullNames true in
#print axioms Navier.Analysis.RestartDepthCalculus.margin_uniform_iff_summable
set_option pp.fullNames true in
#print axioms Navier.Analysis.RestartDepthCalculus.perStepSlicePreservation_notImplying_depthUniformPersistence
set_option pp.fullNames true in
#print axioms Navier.Analysis.RestartDepthCalculus.budgetPropagationIn_of_rungEnvelope
