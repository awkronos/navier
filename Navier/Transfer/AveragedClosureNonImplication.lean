/-
  Navier.Transfer.AveragedClosureNonImplication — the averaged→true
  transfer gap, formalized: what a transfer theorem must supply, and a
  PROVED non-implication showing it is not automatic.

  docs/BARRIERS.md §5 quarantines the `Tao averaged equation` row ("nonlinear
  operator is not the exact Leray-projected form") and F-008 quarantines
  carrier drift; §4 records `the forced result does not answer unforced (A)`
  (Albritton–Brué–Colombo). Those rows are prose. This file is the exact
  logical content, honestly split in three:

  §1 the ABSTRACT transfer law: `StructurePersistence` — the commutation of
     the coarse observable `A` with the true step `F` against the closure
     step `G` — is EXACTLY what transfers blow-up from the averaged model
     to the true field (`iterate_commute_of_persistence`,
     `blowup_transfer_of_persistence`, both ∀-t). A transfer theorem that
     names both models and produces this commutation IS the bridge; the
     BARRIERS dictum "a transfer theorem must name both models, transport
     all hypotheses, and produce the exact consumer type" now has a precise
     consumer type.

  §2 a PROVED model separation (the non-implication, at the logical level
     where it is genuinely provable): there exist a bounded-mean true
     system, an averaged closure that blows up, and the SAME coarse initial
     datum — so averaged-model blowup, without §1, implies NOTHING about
     the field (`averaged_blowup_not_implying_field_blowup`), and the same
     witness fails persistence (`witness_fails_persistence`). This is not a
     comment on Navier–Stokes: it is the proof that the QUARANTINE
     (as opposed to a transfer theorem) is the logically correct posture
     for averaged/dyadic/closure results — the gap is real, and closing it
     for NS requires §1 for the exact Leray-projected form.

  §3 the forced→unforced twin: a force-driven linear drift blows up for
     every nonzero force and stays bounded at zero force
     (`forced_blowup_not_answering_unforced`) — the ∀-quantified toy of why
     [ALBRITTON_BRUE_COLOMBO2022] does not answer alternative A/B, which
     require f = 0.

  Named gap (recorded as a Prop, never axiomatized — the JacobiBudgetModel
  / MissingPrimitive pattern): for the Navier–Stokes pair (true mild flow,
  Tao's averaged recursion), §1's `StructurePersistence` is the OPEN
  primitive. The estate's own averaged construction proves closure-model
  blowup, not persistence; §2's witness shows why no amount of averaged
  blowup substitutes for it. This file MINTS the name in-tree; nothing here
  claims a step toward A.

  Conventions: `autoImplicit false`, `Nat.iterate` dynamics, all
  quantification over every time step and every bound (no enumerations).
  No `sorry`; audited with `#print axioms` (landing commit body).
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Pow
import Mathlib.Order.Archimedean
import Mathlib.Tactic

set_option autoImplicit false

namespace Navier.Transfer.AveragedClosureNonImplication

/-! ## §1 the exact transfer primitive -/

/-- **StructurePersistence** — the named transfer primitive a closure→true
bridge must supply: the coarse observable `A` commutes with the true step
`F` through the closure step `G`. For the averaged-NS pair this says: the
mean of the true evolution satisfies the averaged recursion EXACTLY (no
closure defect). OPEN for the true Leray-projected dynamics; that is the
content of the BARRIERS §5 `Tao averaged equation` quarantine row. -/
def StructurePersistence (X : Type*) (A : X → ℝ) (F : X → X) (G : ℝ → ℝ) : Prop :=
  ∀ x, A (F x) = G (A x)

/-- Under persistence, the averaged trajectory IS the coarse observable of
the true trajectory, for EVERY time step (induction, all sizes). -/
theorem iterate_commute_of_persistence {X : Type*} (A : X → ℝ) (F : X → X) (G : ℝ → ℝ)
    (h : StructurePersistence X A F G) (x₀ : X) :
    ∀ t : ℕ, G^[t] (A x₀) = A (F^[t] x₀) := by
  intro t
    induction t with
  | zero => rfl
  | succ t ih =>
    show G^[t + 1] (A x₀) = A (F^[t + 1] x₀)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]

/-- **Blow-up transfer.** With persistence, unbounded growth of the closure
iterates at the same coarse datum forces unbounded growth of the true
observable — both sides ∀-quantified. This is the exact consumer a
`Tao-averaged → NS` transfer theorem must produce. -/
theorem blowup_transfer_of_persistence {X : Type*} (A : X → ℝ) (F : X → X) (G : ℝ → ℝ)
    (h : StructurePersistence X A F G) (x₀ : X)
    (hb : ∀ B : ℝ, ∃ t : ℕ, B < |G^[t] (A x₀)|) :
    ∀ B : ℝ, ∃ t : ℕ, B < |A (F^[t] x₀)| := by
  intro B
  obtain ⟨t, ht⟩ := hb B
  exact ⟨t, by rw [iterate_commute_of_persistence A F G h x₀ t]; exact ht⟩

/-- Persistence, once granted, also transfers boundedness the other way: the
closure model is a sound predictor of the observable. (Two-sided pin: §1 is
equivalence content, not a one-way implication.) -/
theorem boundedness_transfer_of_persistence {X : Type*} (A : X → ℝ) (F : X → X) (G : ℝ → ℝ)
    (h : StructurePersistence X A F G) (x₀ : X) (C : ℝ)
    (hb : ∀ t : ℕ, |G^[t] (A x₀)| ≤ C) :
    ∀ t : ℕ, |A (F^[t] x₀)| ≤ C := by
  intro t
    rw [← iterate_commute_of_persistence A F G h x₀ t]
  exact hb t

/-! ## §2 the proved non-implication: closure blow-up + same datum ⇏ field blow-up -/

/-- Coarse observable: the mean of a two-site configuration. -/
def mean2 (x : Fin 2 → ℝ) : ℝ := (x 0 + x 1) / 2

/-- The exponential closure `G a = 2a`. -/
def doubleClosure (a : ℝ) : ℝ := 2 * a

/-- `doubleClosure` iterates from `1` reach every bound: the closure model
blows up. -/
private theorem iterate_doubleClosure_one (t : ℕ) :
    doubleClosure^[t] (1 : ℝ) = (2 : ℝ) ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    norm_num [doubleClosure, pow_succ]
    ring

/-- Closure blow-up from initial mean `1`. -/
theorem doubleClosure_blowup :
    ∀ B : ℝ, ∃ t : ℕ, (B : ℝ) < |doubleClosure^[t] (1 : ℝ)| := by
  intro B
  obtain ⟨n, hn⟩ := exists_nat_gt (|B| + 1)
  refine ⟨n, ?_⟩
  rw [iterate_doubleClosure_one]
  have hB : B ≤ |B| := le_abs_self B
  have : (n : ℝ) < (2 : ℝ) ^ n := by
    norm_cast
    exact Nat.lt_two_pow_self n
  linarith

/-- **Averaged-model blow-up does NOT imply field blow-up** (proved model
separation). There is a true two-site dynamics `F` (reset to zero) with
bounded observable trajectory at initial datum `(1, 1)`, and the closure
`G = 2·(·)` blows up at the same coarse initial value — so the averaged
result answers nothing about the field without §1. -/
theorem averaged_blowup_not_implying_field_blowup :
    ∃ (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x₀ : Fin 2 → ℝ),
      mean2 x₀ = 1
        ∧ (∀ B : ℝ, ∃ t : ℕ, (B : ℝ) < |doubleClosure^[t] (mean2 x₀)|)
        ∧ (∀ t : ℕ, |mean2 (F^[t] x₀)| ≤ 1) := by
  refine ⟨fun _ => 0, fun _ => 1, rfl, fun B => doubleClosure_blowup B, ?_⟩
  intro t
    rcases t with _ | t
  · norm_num [mean2, Function.iterate_zero]
  · simp [Function.iterate_succ_apply']
    norm_num [mean2]

/-- The same witness FAILS `StructurePersistence`: the true step's mean
image and the closure image of the mean disagree at `x₀ = (1,1)`
(`0 ≠ 2`). This is the closure defect of the averaged method, exhibited at
a system where every other input matches. -/
theorem witness_fails_persistence :
    ¬ StructurePersistence (Fin 2 → ℝ) mean2 (fun _ => 0) doubleClosure := by
  intro h
  have h₁ := h (fun _ => 1)
  norm_num [mean2, doubleClosure] at h₁

/-! ## §3 the forced→unforced twin (Albritton–Brué–Colombo shape) -/

/-- The forced drift family `y ↦ y + f`. -/
def drift (f : ℝ) : ℝ → ℝ := fun y => y + f

private theorem iterate_drift (f : ℝ) : ∀ t : ℕ, (drift f)^[t] (0 : ℝ) = (t : ℝ) * f := by
  intro t
    induction t with
  | zero => simp [drift]
  | succ t ih =>
    show (drift f)^[t + 1] 0 = ((t + 1 : ℕ) : ℝ) * f
    rw [Function.iterate_succ_apply', ih]
    show (t : ℝ) * f + f = ((t : ℝ) + 1) * f
    ring

/-- **Forced blow-up does not answer unforced.** For the same system family,
every nonzero force drives every observable bound, while at zero force the
trajectory from the same initial value stays at `0` for every time — the
`f = 0` clause of alternatives A/B is load-bearing, so a forced result (the
[ALBRITTON_BRUE_COLOMBO2022] shape) answers nothing about them. -/
theorem forced_blowup_not_answering_unforced :
    (∀ f : ℝ, f ≠ 0 → ∀ B : ℝ, ∃ t : ℕ, B < |(drift f)^[t] (0 : ℝ)|)
      ∧ (∀ t : ℕ, |(drift 0)^[t] (0 : ℝ)| = 0) := by
  refine ⟨?_, ?_⟩
  · intro f hf B
    obtain ⟨n, hn⟩ := exists_nat_gt (|B / f| + 1)
    refine ⟨n, ?_⟩
    rw [iterate_drift]
    have hB : B ≤ |B| := le_abs_self B
    have hdiv : |B / f| * |f| = |B| := by
      rw [abs_div, abs_mul, div_self (abs_pos.mpr hf)]
    have hn' : (|B / f| : ℝ) < (n : ℝ) := by
      linarith
    calc B ≤ |B| := hB
      _ = |B / f| * |f| := hdiv.symm
      _ < (n : ℝ) * |f| := by gcongr
      _ = |(n : ℝ) * f| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  · intro t
    rw [iterate_drift]
    simp

end Navier.Transfer.AveragedClosureNonImplication
