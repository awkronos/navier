/-
  Navier/Analysis/CompositionBudget.lean — the F-027 attack: slice persistence
  as an iteration-budget statement, with the exact drift constants.

  Ledger F-027: the H^s instantiation of the class-restart engine is blocked
  because Schwartz (H^s) slices do not persist along the restart ladder — the
  per-slice bound degrades with the slice index, recorded only as "exponential
  drift".  This module makes that failure exact and states the budgeted-recursion
  reformulation F-027 asks for.  (The abstract resolvent / Picard–Browder
  machinery that WOULD make the drift sign-free lives in the sibling
  `Navier/Analysis/MintyResolvent.lean`; it is not needed for the budget
  theorems here.)

  * §1 GUARANTEE SCALE.  `α ‖Tx − Ty‖² ≤ ⟪Tx − Ty, x − y⟫_ℝ` (α-cocoercivity as a
    map; α = 1 = firm nonexpansiveness).  Lipschitz `1/α`, nonexpansive at
    `α ≥ 1`, and `I − T` of an FNE map is FNE.

  * §2 CHAIN BUDGETS (the persistence statement), three exact forms:
      (a) FNE CHAINS: nonexpansive zero-fixing steps ⇒ `‖xₙ‖ ≤ ‖x₀‖` for EVERY
          `n` — uniform in slice count; the F-027 drift absent by SIGN.
      (b) DEFECT CHAINS: guarantee `αₙ ≤ 1` steps about a fixed point drift by
          `exp(∑ (αₙ⁻¹ − 1))` — F-027's "exponential drift" with its constant.
      (c) LOG RECURSIONS: `Z_{n+1} ≤ Z_n + a_n (c + Z_n)` ⇒ `c + Z_N ≤
          (c + Z₀) exp(∑_{n<N} a)` — the discrete twin of
          `DampedThresholdGronwall.threshold_gronwall_uniform` on the slices.

  §3 names the F-027 residual (props, not axioms) and records that it is the
  SAME missing estimate as the a-priori leaf `WienerH3DampedProducer.H3DampedRate-
  Board` (ledger F-025): slice persistence and the Wiener–H³ a-priori estimate
  are ONE primitive apart.

  Conventions: `autoImplicit false`; real inner products written `inner ℝ x y`
  (= `⟪x, y⟫_ℝ`; this Mathlib pin has no `real_inner` constant).
  No `sorry`, no `admit`.
-/

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Cases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped InnerProductSpace

namespace Navier.Analysis.CompositionBudget

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## §1 The guarantee scale -/

/-- **Guarantee.**  `T` has guarantee `α` when `α ‖Tx − Ty‖² ≤ ⟪Tx − Ty, x − y⟫_ℝ`.
`α = 1` is firm nonexpansiveness; the resolvent of a monotone operator has
exactly `α = 1` (MintyResolvent §resolvent). -/
def Guarantee (α : ℝ) (T : E → E) : Prop :=
  0 ≤ α ∧ ∀ x y, α * ‖T x - T y‖ ^ 2 ≤ inner ℝ (T x - T y) (x - y)

/-- Cocoercive maps are Lipschitz with the exact constant `1/α`. -/
theorem guarantee_lipschitz {α : ℝ} (hα : 0 < α) {T : E → E} (hT : Guarantee α T) :
    ∀ x y, ‖T x - T y‖ ≤ α⁻¹ * ‖x - y‖ := by
  obtain ⟨_, hc⟩ := hT
  intro x y
  have hca : inner ℝ (T x - T y) (x - y) ≤ ‖T x - T y‖ * ‖x - y‖ :=
    real_inner_le_norm _ _
  by_cases hz : ‖T x - T y‖ = 0
  · rw [hz]; positivity
  · have hpos : 0 < ‖T x - T y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have key : ‖T x - T y‖ * (α * ‖T x - T y‖) ≤ ‖T x - T y‖ * ‖x - y‖ := by
      have h := (hc x y).trans hca
      nlinarith
    have h2 : α * ‖T x - T y‖ ≤ ‖x - y‖ :=
      (mul_le_mul_iff_of_pos_left hpos).mp key
    calc ‖T x - T y‖ = α⁻¹ * (α * ‖T x - T y‖) := by field_simp
      _ ≤ α⁻¹ * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hα))

/-- At guarantee `α ≥ 1` the map is nonexpansive. -/
theorem guarantee_nonexpansive {α : ℝ} (hα : 1 ≤ α) {T : E → E} (hT : Guarantee α T) :
    ∀ x y, dist (T x) (T y) ≤ dist x y := by
  obtain ⟨_, hc⟩ := hT
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have h1 : ‖T x - T y‖ ^ 2 ≤ inner ℝ (T x - T y) (x - y) := by
    nlinarith [hc x y, hα, sq_nonneg ‖T x - T y‖]
  have h2 : ‖T x - T y‖ ^ 2 ≤ ‖T x - T y‖ * ‖x - y‖ :=
    h1.trans (real_inner_le_norm _ _)
  by_cases hz : ‖T x - T y‖ = 0
  · rw [hz]; exact norm_nonneg _
  · have hpos : 0 < ‖T x - T y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    rw [show ‖T x - T y‖ ^ 2 = ‖T x - T y‖ * ‖T x - T y‖ by ring] at h2
    exact (mul_le_mul_iff_of_pos_left hpos).mp h2

/-- **The complement lemma.**  An FNE map `T` has `I − T` FNE (the resolvent
correspondence). -/
theorem guarantee_complement {T : E → E} (hT : Guarantee 1 T) :
    Guarantee 1 (fun x => x - T x) := by
  obtain ⟨_, hc⟩ := hT
  refine ⟨le_of_lt zero_lt_one, fun x y => ?_⟩
  set p : E := T x - T y with hp
  have hT' : ‖p‖ ^ 2 ≤ inner ℝ p (x - y) := by simpa [hp] using hc x y
  have hη : (fun z => z - T z) x - (fun z => z - T z) y = (x - y) - p := by
    simp only [hp]; abel
  have hlhs : ‖(x - y) - p‖ ^ 2
      = ‖x - y‖ ^ 2 - 2 * inner ℝ (x - y) p + ‖p‖ ^ 2 := norm_sub_sq_real _ _
  have hrhs : inner ℝ ((x - y) - p) (x - y)
      = ‖x - y‖ ^ 2 - inner ℝ p (x - y) := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hcomm : inner ℝ (x - y) p = inner ℝ p (x - y) := real_inner_comm _ _
  rw [one_mul, hη, hlhs, hrhs]
  nlinarith [hT', hcomm]

/-! ## §2 The chain budgets (the persistence statement) -/

/-- **§2a FNE chains are uniform in the slice count.**  A restart ladder whose
steps are nonexpansive and fix zero satisfies `‖xₙ‖ ≤ ‖x₀‖` for every `n` — the
persistence bound with no exponential drift, no smallness of `h`, and no budget
on the number of steps.  When the steps are Minty resolvents of zero-preserving
monotone cocoercive operators (`MintyResolvent.chain_norm_le_of_cocoercive`),
the hypotheses are exactly satisfied: F-027 drift absent by SIGN. -/
theorem chain_norm_le_of_fne_zero (T : ℕ → E → E)
    (hne : ∀ n x y, dist (T n x) (T n y) ≤ dist x y) (h0 : ∀ n, T n 0 = 0)
    (x : ℕ → E) (hx : ∀ n, x (n + 1) = T n (x n)) :
    ∀ n, ‖x n‖ ≤ ‖x 0‖ := by
  intro n
  induction' n with n ih
  · exact le_refl _
  · have h1 : ‖T n (x n)‖ ≤ ‖x n‖ := by
      have := hne n (x n) 0
      simpa [dist_eq_norm, h0 n] using this
    calc ‖x (n + 1)‖ = ‖T n (x n)‖ := by rw [hx n]
      _ ≤ ‖x n‖ := h1
      _ ≤ ‖x 0‖ := ih

/-- **§2b Defect chains drift exactly by the summed defect.**  Steps of
guarantee `αₙ ≤ 1` about a common fixed point `xs`:
`‖x_N − xs‖ ≤ exp(∑_{n<N} (αₙ⁻¹ − 1)) ‖x₀ − xs‖`.  Kato–Ponce `αₙ =
(1 + C h ‖∇uₙ‖∞)⁻¹` makes the sum `C h ∑ ‖∇uₙ‖∞` — the F-027 obstruction with
its constant.  Persistence uniform in the slice count holds EXACTLY when that
sum is budgeted. -/
theorem chain_drift_le_exp_defect (N : ℕ) (α : ℕ → ℝ) (T : ℕ → E → E) (xs : E)
    (hα0 : ∀ n, 0 < α n) (hα1 : ∀ n, α n ≤ 1)
    (hg : ∀ n, Guarantee (α n) (T n)) (hfx : ∀ n, T n xs = xs)
    (x : ℕ → E) (hx : ∀ n, x (n + 1) = T n (x n)) :
    ‖x N - xs‖ ≤ Real.exp (∑ n ∈ Finset.range N, ((α n)⁻¹ - 1)) * ‖x 0 - xs‖ := by
  classical
  have hstep : ∀ n, ‖x (n + 1) - xs‖ ≤ (α n)⁻¹ * ‖x n - xs‖ := by
    intro n
    have h := guarantee_lipschitz (hα0 n) (hg n) (x n) xs
    rw [hfx n] at h
    rw [hx n]
    exact h
  have hprod : ∀ m, ‖x m - xs‖ ≤ (∏ n ∈ Finset.range m, (α n)⁻¹) * ‖x 0 - xs‖ := by
    intro m
    induction' m with m ih
    · simpa
    · calc ‖x (m + 1) - xs‖ ≤ (α m)⁻¹ * ‖x m - xs‖ := hstep m
        _ ≤ (α m)⁻¹ * ((∏ n ∈ Finset.range m, (α n)⁻¹) * ‖x 0 - xs‖) :=
              mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr (hα0 m).le)
        _ = (∏ n ∈ Finset.range (m + 1), (α n)⁻¹) * ‖x 0 - xs‖ := by
              rw [Finset.prod_range_succ]; ring
  have hexp : ∀ m, (∏ n ∈ Finset.range m, (α n)⁻¹)
      ≤ Real.exp (∑ n ∈ Finset.range m, ((α n)⁻¹ - 1)) := by
    intro m
    induction' m with m ih
    · simp
    · rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
      have h1 : (α m)⁻¹ ≤ Real.exp ((α m)⁻¹ - 1) := by
        have := Real.add_one_le_exp ((α m)⁻¹ - 1)
        linarith
      calc (∏ n ∈ Finset.range m, (α n)⁻¹) * (α m)⁻¹
          ≤ Real.exp (∑ n ∈ Finset.range m, ((α n)⁻¹ - 1)) * (α m)⁻¹ :=
              mul_le_mul_of_nonneg_right ih (inv_nonneg.mpr (hα0 m).le)
          _ ≤ Real.exp (∑ n ∈ Finset.range m, ((α n)⁻¹ - 1)) *
                Real.exp ((α m)⁻¹ - 1) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
  calc ‖x N - xs‖ ≤ (∏ n ∈ Finset.range N, (α n)⁻¹) * ‖x 0 - xs‖ := hprod N
    _ ≤ Real.exp (∑ n ∈ Finset.range N, ((α n)⁻¹ - 1)) * ‖x 0 - xs‖ :=
        mul_le_mul_of_nonneg_right (hexp N) (norm_nonneg _)

/-- **§2c Discrete log-Gronwall (uniform in the slice count).**  For
`Z_{n+1} ≤ Z_n + a_n (c + Z_n)`, `c + Z_N ≤ (c + Z₀) exp(∑_{n<N} a)`.  The
scalar twin of `DampedThresholdGronwall.threshold_gronwall_uniform` iterated on
the slice sequence: the Kato–Ponce log envelope discretized. -/
theorem logGronwall_chain {c : ℝ} (hc : 0 ≤ c) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (Z : ℕ → ℝ) (hZ : ∀ n, 0 ≤ Z n)
    (hrec : ∀ n, Z (n + 1) ≤ Z n + a n * (c + Z n)) (N : ℕ) :
    c + Z N ≤ (c + Z 0) * Real.exp (∑ n ∈ Finset.range N, a n) := by
  classical
  have hnonneg : ∀ n, 0 ≤ c + Z n := fun n => by nlinarith [hc, hZ n]
  have key : ∀ n ≤ N,
      c + Z n ≤ (c + Z 0) * Real.exp (∑ k ∈ Finset.range n, a k) := by
    intro n
    induction' n with n ih
    · intro _
      rw [Finset.sum_range_zero, Real.exp_zero, mul_one]
    · intro hn
      have hlt := ih (Nat.le_of_succ_le hn)
      have hZ0 : 0 ≤ c + Z n := hnonneg n
      have hsum : (∑ k ∈ Finset.range (n + 1), a k)
          = (∑ k ∈ Finset.range n, a k) + a n := Finset.sum_range_succ _ n
      have hW : c + Z (n + 1) ≤ (c + Z n) * (1 + a n) := by
        nlinarith [mul_nonneg (ha n) hZ0, hrec n]
      calc c + Z (n + 1) ≤ (c + Z n) * (1 + a n) := hW
        _ ≤ (c + Z n) * Real.exp (a n) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a n)]) hZ0
        _ ≤ ((c + Z 0) * Real.exp (∑ k ∈ Finset.range n, a k)) * Real.exp (a n) :=
              mul_le_mul_of_nonneg_right hlt (Real.exp_nonneg _)
        _ = (c + Z 0) * Real.exp (∑ k ∈ Finset.range (n + 1), a k) := by
              rw [hsum, Real.exp_add]; ring
  exact key N (le_refl N)

/-! ## §3 The F-027 residual, named exactly (props, not axioms) -/

/-- Monotone operator (everywhere defined, single-valued). -/
def MonotoneOp (A : E → E) : Prop :=
  ∀ x y, 0 ≤ inner ℝ (A x - A y) (x - y)

/-- `A` is `α`-cocoercive. -/
def CoCoercive (α : ℝ) (A : E → E) : Prop :=
  0 < α ∧ ∀ x y, α * ‖A x - A y‖ ^ 2 ≤ inner ℝ (A x - A y) (x - y)

/-- **The sign-free-case missing primitive, minted.**  The H³ semi-implicit
restart step is the resolvent of an operator `α`-cocoercive UNIFORMLY in the
slice index and horizon, fixing zero.  Where it fails is recorded, not assumed:
the advection part is skew-symmetric in `L²` (energy cancellation
`WienerEnergyCancel.trilinear_zero`) and sign-free, but in `Ḣ³` the commutator
`⟪Λ³(uₙ·∇)v − uₙ·∇Λ³v, Λ³v⟫_ℝ` enters with either sign, bounded below only by
`−‖∇uₙ‖∞ ‖Λ³v‖²` (Kato–Ponce): the certificate fails by per-step defect `dₙ =
C h ‖∇uₙ‖∞`.  `chain_drift_le_exp_defect` turns F-027 into the budget `∑ dₙ ≤ A`
— the H³ rate balance, the SAME primitive the a-priori leaf needs
(`WienerH3DampedProducer.H3DampedRateBoard`, ledger F-025).  `MintyResolvent`
proves that a `RestartResolventCertificate`-shaped ladder satisfies the §2a
hypotheses; NOT proved to exist here.  Nothing consumes it axiomatically. -/
def RestartResolventCertificate (step : ℕ → E → E) : Prop :=
  ∃ (α : ℝ) (A : ℕ → E → E), 0 < α ∧
    (∀ n, MonotoneOp (A n)) ∧ (∀ n, CoCoercive α (A n)) ∧ (∀ n, (A n) 0 = 0) ∧
    (∀ n x, x + (A n) x = 0 → step n x = 0) ∧ (∀ n, Guarantee α (step n))

/-- **The ONE missing primitive this lane mints** (F-027 ∧ F-025 ∧ a-priori): a
nonnegative rate envelope `a` with a budget along which the slice-sequence H³
weights `Y` obey the log recursion with `Y₀ ≤ 1`.  `slicePersistence_of_rateBalance`
closes persistence from it; nothing in the repository produces it
(`WienerH3DampedProducer` §4 records why). -/
def H3RateBalanceBudgeted (Y : ℕ → ℝ) (a : ℕ → ℝ) (A : ℝ) : Prop :=
  (∀ n, 0 ≤ Y n) ∧ (∀ n, 0 ≤ a n) ∧
    (∀ n, ∑ k ∈ Finset.range n, a k ≤ A) ∧
    Y 0 ≤ 1 ∧ ∀ n, Y (n + 1) ≤ Y n + a n * (1 + Y n)

/-- **Conditional slice persistence from the rate balance** — the sharpened
F-027 closure: `1 + Yₙ ≤ 2 exp(A)` for every `n`, uniform in the slice count.
The exact replacement of the old residual: not "slices do not persist" but "the
rate balance of `H3RateBalanceBudgeted` is unexhibited". -/
theorem slicePersistence_of_rateBalance {Y a : ℕ → ℝ} {A : ℝ}
    (hb : H3RateBalanceBudgeted Y a A) (N : ℕ) :
    1 + Y N ≤ 2 * Real.exp A := by
  obtain ⟨hYnonneg, ha, hsum, hY0', hrec⟩ := hb
  have h := logGronwall_chain zero_le_one a ha Y hYnonneg (by simpa using hrec) N
  have hstep1 : (1 : ℝ) + Y 0 ≤ 2 := by linarith [hY0', hYnonneg 0]
  have hstep2 : Real.exp (∑ k ∈ Finset.range N, a k) ≤ Real.exp A :=
    Real.exp_le_exp.mpr (hsum N)
  calc 1 + Y N ≤ (1 + Y 0) * Real.exp (∑ k ∈ Finset.range N, a k) := h
    _ ≤ 2 * Real.exp A := by gcongr

end Navier.Analysis.CompositionBudget

#print axioms Navier.Analysis.CompositionBudget.guarantee_lipschitz
#print axioms Navier.Analysis.CompositionBudget.guarantee_nonexpansive
#print axioms Navier.Analysis.CompositionBudget.guarantee_complement
#print axioms Navier.Analysis.CompositionBudget.chain_norm_le_of_fne_zero
#print axioms Navier.Analysis.CompositionBudget.chain_drift_le_exp_defect
#print axioms Navier.Analysis.CompositionBudget.logGronwall_chain
#print axioms Navier.Analysis.CompositionBudget.slicePersistence_of_rateBalance
