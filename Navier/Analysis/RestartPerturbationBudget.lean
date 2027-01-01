import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Restart perturbation budgets

An exact finite ledger for measured one-step stability and reset defects.
It complements the homogeneous estimate in RestartDepthCalculus; a defect
injected by a numerical reset is transported only by *later* stages.
Neither classical restart existence nor one-step Navier stability is inferred.
-/

namespace Navier.Analysis.RestartPerturbationBudget

/-- A gain and a budget for new error injected **after** its action. -/
abbrev Step := ℝ × ℝ

/-- Chronological composition; the first list element acts first. -/
def run : List Step → ℝ → ℝ
  | [], e => e
  | s :: ss, e => run ss (s.1 * e + s.2)

/-- Difference amplification of the entire ledger. -/
def gain : List Step → ℝ
  | [] => 1
  | s :: ss => gain ss * s.1

theorem affine (ss : List Step) (e : ℝ) :
    run ss e = gain ss * e + run ss 0 := by
  induction ss generalizing e with
  | nil => simp [run, gain]
  | cons s ss ih =>
      simp only [run, gain, mul_zero, zero_add]
      rw [ih (s.1 * e + s.2), ih s.2]
      ring

theorem run_append (xs ys : List Step) (e : ℝ) :
    run (xs ++ ys) e = run ys (run xs e) := by
  induction xs generalizing e with
  | nil => rfl
  | cons s xs ih => exact ih (s.1 * e + s.2)

/-- An exact weighted-defect formula as recursion from the first reset:
the fresh defect is multiplied by the total gain of the remaining stages. -/
theorem injection (s : Step) (ss : List Step) :
    run (s :: ss) 0 = gain ss * s.2 + run ss 0 := by
  simpa only [run, mul_zero, zero_add] using (affine ss s.2)

theorem gain_nonneg (ss : List Step) (h : ∀ s ∈ ss, 0 ≤ s.1) : 0 ≤ gain ss := by
  induction ss with
  | nil => norm_num [gain]
  | cons s ss ih =>
      exact mul_nonneg (ih (fun t ht => h t (by simp [ht]))) (h s (by simp))

theorem mono (ss : List Step) (h : ∀ s ∈ ss, 0 ≤ s.1) {x y : ℝ} (hxy : x ≤ y) :
    run ss x ≤ run ss y := by
  rw [affine ss x, affine ss y]
  exact add_le_add (mul_le_mul_of_nonneg_left hxy (gain_nonneg ss h)) le_rfl

/-- Accept an actual sequence by providing an upper bound for each step. -/
def Fits : List Step → (ℕ → ℝ) → Prop
  | [], _ => True
  | s :: ss, x => 0 ≤ s.1 ∧ x 1 ≤ s.1 * x 0 + s.2 ∧ Fits ss (fun j => x (j + 1))

theorem certified (ss : List Step) (x : ℕ → ℝ) (h : Fits ss x) :
    x ss.length ≤ run ss (x 0) := by
  induction ss generalizing x with
  | nil => exact le_rfl
  | cons s ss ih =>
      change 0 ≤ s.1 ∧ x 1 ≤ s.1 * x 0 + s.2 ∧ Fits ss (fun j => x (j+1)) at h
      have hs : ∀ (ys : List Step) (y : ℕ → ℝ), Fits ys y → ∀ t ∈ ys, 0 ≤ t.1 := by
        intro ys
        induction ys with
        | nil => simp
        | cons t ys hy =>
            intro y hf z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hf.1
            · exact hy _ hf.2.2 _ hz
      exact (ih _ h.2.2).trans (mono _ (hs ss _ h.2.2) h.2.1)

/-- Uniform invariant error cap, with no assumption that each step has
the same gain or defect. -/
theorem cap (ss : List Step) {x B : ℝ}
    (hx : x ≤ B) (h : ∀ s ∈ ss, 0 ≤ s.1 ∧ s.1 * B + s.2 ≤ B) :
    run ss x ≤ B := by
  induction ss generalizing x with
  | nil => exact hx
  | cons s ss ih =>
      have hs := h s (by simp)
      exact ih ((add_le_add (mul_le_mul_of_nonneg_left hx hs.1) le_rfl).trans hs.2)
        (fun t ht => h t (by simp [ht]))

/-- A measured evolution error E is passed through a stability segment and
then an imperfect reset. In a squared norm use a justified reset estimate or
take square roots before applying a norm triangle inequality. -/
theorem segment_reset {E evolved reset a b δ : ℝ}
    (he : evolved ≤ a * E) (hb : 0 ≤ b)
    (hr : reset ≤ b * evolved + δ) :
    reset ≤ (b * a) * E + δ := by
  calc
    reset ≤ b * evolved + δ := hr
    _ ≤ b * (a * E) + δ := add_le_add (mul_le_mul_of_nonneg_left he hb) le_rfl
    _ = (b * a) * E + δ := by ring

end Navier.Analysis.RestartPerturbationBudget
