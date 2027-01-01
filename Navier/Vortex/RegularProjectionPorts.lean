import Navier.Vortex.ReconnectionSeed
import Navier.Hopf.SignedReconnectionCompass
import Mathlib

/-!
# Regular moves of the SAME link preserve the exhibited PL linking number — and the port ledger sees strictly more

**What this module proves.** The seed module `Navier.Vortex.ReconnectionSeed` names a gap
`lk_isRegularProjectionInvariant` (:242), stated as `∀ a₁ b₁ a₂ b₂ : List P3, lk a₁ b₁ = lk a₂ b₂`.
That unrestricted statement is FALSE as written — it asserts `lk` takes one value on every pair of
loops — and this module refutes it by the seed's own exhibits (`not_lk_isRegularProjectionInvariant`),
without touching the seed file. What IS true, and what the seed wording was reaching for, is the
SCOPED statement: `lk` is invariant under the regular relabeling moves of the SAME link. This is
made exact as `lk_eq_of_sameLinkPair` over the inductive `SameLinkPair`, whose moves are cyclic
rotation of the edge sequence of either component (`relabelL`/`relabelR`) and exchange of the two
ports (`swapPair`). The crossing-sign content is `crossVal_swap`: a crossing read from the opposite
side of the pair carries the SAME sign, so the port exchange cannot move `lk` at all. Kernel
(`decide`) anchors `lk_rotate_exhibit` and `lk_swapPorts_exhibit` discharge the scoped claim for the
seed's own Hopf pair on the exhibited loops, independent of the general lemmas.

**Connection to the signed compass and the missed double swap.**
`Navier.Hopf.SignedReconnectionCompass` records a reconnection by the `ports : Equiv.Perm Bool`
mark; `NetPairingChanged` is mark inequality (`net_pairing_changed_iff_mark_changed`). The port
transposition `Equiv.swap false true` has order two (`portTransposition_order2`): the double swap
restores the marking exactly. The linking ledger, by contrast, never sees even the single marked
swap — `portSwap_visible_to_compass_invisible_to_lk` exhibits the same amplitude/flux snapshot pair
where the compass marks a changed pairing while `lk` of the same link is invariant under the
corresponding relabeling. The clasp pair shows the second separation: `lk hopfA claspB = 0` while
the signed crossing matrix is nonzero (`clasp_marked_but_unlinked`) — crossings marked, linking
vanished. Had the unrestricted invariance claim been true, every pair would look like the clasp.

**Original consumers.**
1. The named-gap ledger of `Navier.Vortex.ReconnectionSeed`: the gap `lk_isRegularProjectionInvariant`
   is resolved here by refutation plus the corrected scoped theorem — the exact declarations a
   consumer calls are `not_lk_isRegularProjectionInvariant` and `lk_eq_of_sameLinkPair`.
2. `Navier.Hopf.SignedReconnectionCompass` model-event ledger: `portTransposition_order2` and
   `portSwap_visible_to_compass_invisible_to_lk` name the exact declarations the compass side calls
   when recording that the marked transposition closes (order two) while `lk` never notices.
3. PL-HODGE / HELIX bookkeeping (sibling `LinkingGauss`):
   `Navier.Vortex.RegularProjectionPorts.lk_eq_of_sameLinkPair` for projection-relabeling
   invariance of the exhibited Hopf/clasp computations.

Nothing here is a fluid-dynamical claim; all geometry is the seed's combinatorial PL bookkeeping.
The seed file is not modified; every seed declaration cited keeps its exact statement.
-/

set_option autoImplicit false

namespace Navier.Vortex.RegularProjectionPorts

open Navier.Vortex.Reconnection

/-! ## Elementary list algebra for the crossing sums. -/

/-- `foldl (· + ·)` with accumulator `s` is `s` plus the big sum. -/
private theorem foldl_add_eq (xs : List ℤ) (s : ℤ) : xs.foldl (· + ·) s = s + xs.sum := by
  induction xs generalizing s with
  | nil =>
    show s = s + ([] : List ℤ).sum
    rw [List.sum_nil, add_zero]
  | cons x xs ih =>
    show List.foldl (· + ·) (s + x) xs = s + (x + xs.sum)
    rw [ih]
    ring

/-- `foldl (· + ·) 0` over a list of integers is the big sum. -/
private theorem foldl_zero_eq_sum (xs : List ℤ) : xs.foldl (· + ·) 0 = xs.sum := by
  rw [foldl_add_eq, zero_add]

/-- Rotation by one of a nonempty list moves the head to the tail. -/
private theorem rotate1_cons {α : Type _} (x : α) (xs : List α) :
    (x :: xs).rotate 1 = xs ++ [x] := by
  rw [List.rotate_eq_drop_append_take]
  · rfl
  · rw [List.length_cons]
    omega

/-- Rotating an integer list by one preserves its sum. -/
private theorem sum_rotate1 (xs : List ℤ) : (xs.rotate 1).sum = xs.sum := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [rotate1_cons, List.sum_append, List.sum_singleton, List.sum_cons]
    omega

/-- The sum of a `flatMap` splits at the head row. -/
private theorem sum_flatMap_cons {α : Type _} (e : α) (es : List α) (f : α → List ℤ) :
    ((e :: es).flatMap f).sum = (f e).sum + (es.flatMap f).sum := by
  rw [List.flatMap_cons, List.sum_append]

/-- Rotating the row list by one preserves a `flatMap` sum. -/
private theorem sum_flatMap_rotate1 {α : Type _} (xs : List α) (f : α → List ℤ) :
    ((xs.rotate 1).flatMap f).sum = (xs.flatMap f).sum := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [rotate1_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.flatMap_cons, List.sum_append, List.sum_append]
    omega

/-- Rotation by one commutes with `map`. -/
private theorem rotate1_map {α β : Type _} (f : α → β) (xs : List α) :
    (xs.map f).rotate 1 = (xs.rotate 1).map f := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [List.map_cons, rotate1_cons, rotate1_cons, List.map_append, List.map_cons,
      List.map_nil]

/-- Rotating the column list by one preserves each row sum, hence the `flatMap` sum. -/
private theorem sum_flatMap_map_rotate1 {α β : Type _} (xs : List α) (ys : List β)
    (h : α → β → ℤ) :
    (xs.flatMap fun x => ((ys.rotate 1).map fun y => h x y)).sum
      = (xs.flatMap fun x => (ys.map fun y => h x y)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sum_flatMap_cons, sum_flatMap_cons, ih, ← rotate1_map]
    rw [sum_rotate1]

/-- The rectangular double sum is symmetric in the two index lists (transposing the matrix). -/
private theorem sum_double_swap {α β : Type _} (xs : List α) (ys : List β) (g : α → β → ℤ) :
    (xs.flatMap fun x => ys.map fun y => g x y).sum
      = (ys.flatMap fun y => xs.map fun x => g x y).sum := by
  have split : ∀ (ys : List β) (a : β → ℤ) (b : β → List ℤ),
      (ys.flatMap fun y => a y :: b y).sum
        = (ys.map a).sum + (ys.flatMap b).sum := by
    intro ys
    induction ys with
    | nil => intro a b; rfl
    | cons y ys ih =>
      intro a b
      rw [List.flatMap_cons, List.sum_append, ih a b, List.map_cons, sum_flatMap_cons,
        List.sum_cons, List.sum_cons]
      omega
  induction xs with
  | nil =>
    have hnil : List.flatMap (fun _ => ([] : List ℤ)) ys = [] := by
      induction ys with
      | nil => rfl
      | cons z zs ih => simp [List.flatMap_cons, ih]
    rw [List.flatMap_nil]
    simp [hnil]
  | cons x xs ih =>
    rw [sum_flatMap_cons, ih]
    show (List.map (fun y => g x y) ys).sum
        + (List.flatMap (fun y => List.map (fun xx => g xx y) xs) ys).sum
        = (List.flatMap (fun y => g x y :: List.map (fun xx => g xx y) xs) ys).sum
    rw [split ys (fun y => g x y) (fun y => List.map (fun xx => g xx y) xs)]

/-! ## The signed crossing, read from the opposite side. -/

private theorem sgnZ_neg (x : ℤ) : sgnZ (-x) = -sgnZ x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [sgnZ, h, not_lt.mpr h.le]
  · simp [sgnZ]
  · simp [sgnZ, h, h.le]

private theorem cr_skew (a b : ℤ × ℤ) : cr a b = -cr b a := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  show a1 * b2 - a2 * b1 = -(b1 * a2 - b2 * a1)
  ring

/-- **Pointwise port transposition.** The signed crossing of two directed edges is invariant when
the two edges are exchanged in the read: `det` flips, the straddling factors `dA`/`dB` exchange,
and the integer height numerator is literally unchanged. This is the crossing-sign content of
`lk(B, A) = lk(A, B)`. -/
theorem crossVal_swap (p1 p2 q1 q2 : P3) :
    crossVal q1 q2 p1 p2 = crossVal p1 p2 q1 q2 := by
  rcases p1 with ⟨p1x, p1y, p1z⟩
  rcases p2 with ⟨p2x, p2y, p2z⟩
  rcases q1 with ⟨q1x, q1y, q1z⟩
  rcases q2 with ⟨q2x, q2y, q2z⟩
  let ua : ℤ × ℤ := sv (p2x, p2y) (p1x, p1y)
  let ub : ℤ × ℤ := sv (q2x, q2y) (q1x, q1y)
  let w : ℤ × ℤ := sv (q1x, q1y) (p1x, p1y)
  let w2 : ℤ × ℤ := sv (p1x, p1y) (q1x, q1y)
  let det := cr ua ub
  let dA := sgnZ (cr ua w) * sgnZ (cr ua (sv (q2x, q2y) (p1x, p1y)))
  let dB := sgnZ (cr ub w2) * sgnZ (cr ub (sv (p2x, p2y) (q1x, q1y)))
  let gap := (p1z - q1z) * det + cr w ub * (p2z - p1z) - cr w ua * (q2z - q1z)
  let gapSw := (q1z - p1z) * cr ub ua + cr w2 ua * (q2z - q1z) - cr w2 ub * (p2z - p1z)
  change (if cr ub ua = 0 || dB ≥ 0 || dA ≥ 0 then (0 : ℤ) else sgnZ gapSw)
      = if det = 0 || dA ≥ 0 || dB ≥ 0 then 0 else sgnZ gap
  have hdet : cr ub ua = -det := by simpa only [det] using cr_skew ub ua
  have hguard : (cr ub ua = 0 || dB ≥ 0 || dA ≥ 0) = (det = 0 || dA ≥ 0 || dB ≥ 0) := by
    by_cases hz : det = 0
    · have h1 : cr ub ua = 0 := by rw [hdet, Int.neg_eq_zero, hz]
      simp [hz, h1]
    · have h1 : ¬ cr ub ua = 0 := by rwa [hdet, Int.neg_eq_zero]
      simp [hz, h1, Bool.or_comm]
  have hgap : gapSw = gap := by
    dsimp only [gapSw, gap, w2, w, ua, ub, det, sv, cr]
    ring
  rw [hguard]
  cases (det = 0 || dA ≥ 0 || dB ≥ 0)
  · rw [hgap]
  · rfl

/-! ## The port ledger: exchanging the two ports of the same pair. -/

/-- Pointwise `map` congruence, bounded to one list. -/
private theorem map_congr_list {α β : Type _} (xs : List α) {f g : α → β}
    (h : ∀ x ∈ xs, f x = g x) : List.map f xs = List.map g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, h x (by simp),
      ih (fun y m => h y (by simp [m]))]

/-- Pointwise `flatMap` congruence at the sum, bounded to one list. -/
private theorem sum_flatMap_congr {α : Type _} (xs : List α) {f g : α → List ℤ}
    (h : ∀ y ∈ xs, f y = g y) : (xs.flatMap f).sum = (xs.flatMap g).sum := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h y (by simp),
      ih (fun z m => h z (by simp [m]))]

/-- **Port transposition of the crossing sum.** Exchanging the two ports transposes the crossing
matrix (`sum_double_swap`) and each transposed entry keeps its sign (`crossVal_swap`): the port
ledger is symmetric. -/
theorem lkSum_swap (a b : List P3) : lkSum b a = lkSum a b := by
  have key : ∀ (x y : P3 × P3), crossVal x.1 x.2 y.1 y.2 = crossVal y.1 y.2 x.1 x.2 :=
    fun x y => crossVal_swap y.1 y.2 x.1 x.2
  simp only [lkSum, foldl_zero_eq_sum]
  rw [sum_double_swap]
  refine sum_flatMap_congr (edges a) (fun y _ => ?_)
  rw [map_congr_list (edges b) (fun x _ => key x y)]

/-- **Exchange-of-ports invariance.** The exhibited linking number is unchanged when the two
components are exchanged: the port ledger is symmetric. -/
theorem lk_swapPorts (a b : List P3) : lk b a = lk a b := by
  show (lkSum b a : ℚ) / 2 = (lkSum a b : ℚ) / 2
  rw [lkSum_swap]

/-- Instance at the seed's Hopf pair, and the computed value through the exchanged port. -/
theorem lk_swapPorts_exhibit : lk hopfB hopfA = lk hopfA hopfB := lk_swapPorts hopfA hopfB
theorem lk_hopfB_hopfA : lk hopfB hopfA = 1 := by
  rw [lk_swapPorts, hopf_lk]

/-! ## The scoped statement: the same-link class, made inductive. -/

/-- **Same link, exhibited by relabelings.** `SameLinkPair p q` is generated by the regular
relabeling moves of the *same* two-component link: cyclic rotation of either component's edge
sequence (`relabelL`/`relabelR` — a relabeling of the PL subdivision, a genuine regular move on the
exhibited data), exchange of the two ports (`swapPair`), closed under symmetry and transitivity.
This is the conservative formal reading of the gap `lk_isRegularProjectionInvariant`: invariance
holds along `SameLinkPair`, not between arbitrary pairs. -/
inductive SameLinkPair : (List P3 × List P3) → (List P3 × List P3) → Prop where
  | base (a b : List P3) : SameLinkPair (a, b) (a, b)
  | relabelL (a a' b : List P3) (h : edges a' = (edges a).rotate 1) :
      SameLinkPair (a, b) (a', b)
  | relabelR (a b b' : List P3) (h : edges b' = (edges b).rotate 1) :
      SameLinkPair (a, b) (a, b')
  | swapPair (a b : List P3) : SameLinkPair (a, b) (b, a)
  | symm (p q : List P3 × List P3) (m : SameLinkPair p q) : SameLinkPair q p
  | trans (p q r : List P3 × List P3) (m₁ : SameLinkPair p q) (m₂ : SameLinkPair q r) :
      SameLinkPair p r

/-- **The scoped invariance, at the crossing-sum level.** Along every regular relabeling move of
the same link, the signed crossing total is preserved. -/
theorem lkSum_eq_of_sameLinkPair (p q : List P3 × List P3) (m : SameLinkPair p q) :
    lkSum p.1 p.2 = lkSum q.1 q.2 := by
  induction m with
  | base a b => rfl
  | relabelL a a' b h =>
    show lkSum a b = lkSum a' b
    simp only [lkSum, foldl_zero_eq_sum]
    rw [h, sum_flatMap_rotate1]
  | relabelR a b b' h =>
    show lkSum a b = lkSum a b'
    simp only [lkSum, foldl_zero_eq_sum]
    rw [h, sum_flatMap_map_rotate1]
  | swapPair a b =>
    show lkSum a b = lkSum b a
    exact (lkSum_swap a b).symm
  | symm =>
    refine Eq.symm ?_
    assumption
  | trans =>
    exact @Eq.trans ℤ _ _ _ (by assumption) (by assumption)

/-- **The scoped statement.** `lk` of the exhibited pair is invariant under the regular relabeling
moves of the same link. This is the exact declaration the seed's gap ledger consumes in place of the
refuted unrestricted `lk_isRegularProjectionInvariant`. -/
theorem lk_eq_of_sameLinkPair (p q : List P3 × List P3) (m : SameLinkPair p q) :
    lk p.1 p.2 = lk q.1 q.2 := by
  show (lkSum p.1 p.2 : ℚ) / 2 = (lkSum q.1 q.2 : ℚ) / 2
  rw [lkSum_eq_of_sameLinkPair p q m]

/-- The exhibited rotation of the first port IS a `SameLinkPair` move: the edge-sequence rotation
equation is a closed kernel check on the seed's own `hopfA`. -/
theorem hopf_pair_relabelL : SameLinkPair (hopfA, hopfB) (hopfA.rotate 1, hopfB) :=
  SameLinkPair.relabelL hopfA (hopfA.rotate 1) hopfB
    (by show edges (hopfA.rotate 1) = (edges hopfA).rotate 1; rfl)

/-- Class-derived invariance at the exhibit, beside the independent kernel anchor. -/
theorem lk_rotate1_hopfL : lk (hopfA.rotate 1) hopfB = lk hopfA hopfB :=
  (lk_eq_of_sameLinkPair (hopfA, hopfB) (hopfA.rotate 1, hopfB) hopf_pair_relabelL).symm
/-- The integer crossing sum of the doubly rotated pair equals the original — kernel check in `ℤ`,
where `decide` does not stall on rational normalization. -/
theorem lkSum_rotate_exhibit :
    lkSum (hopfA.rotate 1) (hopfB.rotate 1) = lkSum hopfA hopfB := by decide
theorem lk_rotate_exhibit : lk (hopfA.rotate 1) (hopfB.rotate 1) = lk hopfA hopfB := by
  show (lkSum (hopfA.rotate 1) (hopfB.rotate 1) : ℚ) / 2 = (lkSum hopfA hopfB : ℚ) / 2
  rw [lkSum_rotate_exhibit]

/-! ## Refutation of the unrestricted gap statement. -/

/-- **The gap as stated is false.** `lk_isRegularProjectionInvariant`
(`Navier/Vortex/ReconnectionSeed.lean:242`, stated `∀ a₁ b₁ a₂ b₂ : List P3, lk a₁ b₁ = lk a₂ b₂`)
claims every exhibited pair of loops has the same linking number. The seed's own exhibits give
`lk hopfA hopfB = 1` (`hopf_lk`) and `lk hopfA sepB = 0` (`unlink_lk`), so the statement is refuted
by instantiation at `(hopfA, hopfB)` and `(hopfA, sepB)`. No seed declaration is modified, and no
goal, hypothesis or axiom is weakened by anything in this module. -/
theorem not_lk_isRegularProjectionInvariant : ¬ lk_isRegularProjectionInvariant := by
  intro h
  have hc := h hopfA hopfB hopfA sepB
  rw [hopf_lk, unlink_lk] at hc
  norm_num at hc

/-- The refuting pair, stated as a direct inequality between the two exhibited values. -/
theorem lk_hopfA_hopfB_ne_lk_hopfA_sepB : lk hopfA hopfB ≠ lk hopfA sepB := by
  rw [hopf_lk, unlink_lk]
  norm_num

/-! ## The clasp: crossings marked, linking vanished. -/

/-- **The missed double crossings.** The clasp pair carries signed crossings (its matrix holds
nonzero `±1` entries — a kernel check) while the signed total cancels: `lk = 0`. Marked ports are
not linked; had the unrestricted invariance claim been true, every pair would look like the clasp. -/
theorem clasp_crossings_marked :
    ∃ row ∈ crossMatrix hopfA claspB, ∃ c ∈ row, (c : ℤ) ≠ 0 := by decide
theorem clasp_marked_but_unlinked :
    lk hopfA claspB = 0 ∧ ∃ row ∈ crossMatrix hopfA claspB, ∃ c ∈ row, (c : ℤ) ≠ 0 :=
  ⟨clasp_lk, clasp_crossings_marked⟩

/-! ## The signed compass sees what the linking ledger cannot. -/

open Navier.Hopf.SignedReconnectionCompass

/-- The marked port transposition has order two: the double swap restores the marking at every
port exactly — the compass's own record of the missed double swap closing. -/
theorem portTransposition_order2 (b : Bool) :
    Equiv.swap false true (Equiv.swap false true b) = b := by
  fin_cases b <;> rfl

/-- **Bridge between the two ledgers.** At equal amplitude and equal signed flux, the compass marks
`NetPairingChanged` exactly when the port marking is transposed, while the linking ledger is blind
to the corresponding relabeling: `lk` of the same link is invariant under rotating both components
(the kernel anchor here; along the class by `lk_eq_of_sameLinkPair`, and under port exchange by
`lk_swapPorts`). The compass records an event the linking number cannot see. -/
theorem portSwap_visible_to_compass_invisible_to_lk :
    ∃ before after : Snapshot,
      NetPairingChanged before after ∧
        lk (hopfA.rotate 1) (hopfB.rotate 1) = lk hopfA hopfB := by
  refine ⟨⟨1, 0, Equiv.refl Bool⟩, ⟨1, 0, Equiv.swap false true⟩, ?_, lk_rotate_exhibit⟩
  rw [net_pairing_changed_iff_mark_changed]
  exact ⟨false, by decide⟩

end Navier.Vortex.RegularProjectionPorts

#print axioms Navier.Vortex.RegularProjectionPorts.crossVal_swap
#print axioms Navier.Vortex.RegularProjectionPorts.lkSum_swap
#print axioms Navier.Vortex.RegularProjectionPorts.lk_swapPorts
#print axioms Navier.Vortex.RegularProjectionPorts.lkSum_eq_of_sameLinkPair
#print axioms Navier.Vortex.RegularProjectionPorts.lk_eq_of_sameLinkPair
#print axioms Navier.Vortex.RegularProjectionPorts.not_lk_isRegularProjectionInvariant
#print axioms Navier.Vortex.RegularProjectionPorts.clasp_crossings_marked
#print axioms Navier.Vortex.RegularProjectionPorts.clasp_marked_but_unlinked
#print axioms Navier.Vortex.RegularProjectionPorts.portTransposition_order2
#print axioms Navier.Vortex.RegularProjectionPorts.portSwap_visible_to_compass_invisible_to_lk
#print axioms Navier.Vortex.RegularProjectionPorts.lk_rotate_exhibit
#print axioms Navier.Vortex.RegularProjectionPorts.lkSum_rotate_exhibit
#print axioms Navier.Vortex.RegularProjectionPorts.hopf_pair_relabelL
#print axioms Navier.Vortex.RegularProjectionPorts.lk_rotate1_hopfL
#print axioms Navier.Vortex.RegularProjectionPorts.lk_hopfB_hopfA
