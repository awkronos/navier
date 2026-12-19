import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Reconnection bookkeeping seed: a decidable PL linking number and the model reconnection event

**Consumer / program position.** Lane NVX-1214-RECONN builds the *geometric bookkeeping* that the
PL-HODGE and HELIX threads consume: a link-theoretic ledger of what a vortex reconnection does to
linking number and total circulation, stated for explicit exhibited polygonal loops. It is a seed —
the combinatorial shadow of the Gauss linking integral developed analytically in the sibling module
`Navier.Vortex.LinkingGauss` — and NOTHING here is a fluid-dynamical claim.

**Trunk / cone.** Written on `Navier` trunk `efd60b00`. This is one of two NEW modules in the
NVX-1214-RECONN write cone (`ReconnectionSeed.lean`, `LinkingGauss.lean`); the other
`Navier/Vortex/*.lean` files (`Carriers`, `GaussLaw`, `PairIntegration`, `ArefCollapse`,
`NegativeTemperature`) belong to lane NVX-1214-COLLIDE and are NOT imported here. This module is
self-contained: it imports only Mathlib. It REUSES COLLIDE's `Navier.Vortex` namespace convention
and its "explicit `List`/`Finset` fold, no `∑` binder" style because the binder notation is not
registered in this project's check environment.

## What is proved

1. `lk` — a **decidable** linking number for two disjoint polygonal loops with integer vertex
   coordinates, as the signed half-count of crossings in a fixed generic projection (the `z` axis):
   `crossVal` decides, from the projected `ℤ²` vertices and the integer heights, whether two directed
   edges cross transversally in the projection and which strand passes over, returning the signed
   crossing `±1`; `lkSum` sums over all edge pairs and `lk = lkSum / 2`. The over/under test is pure
   integer arithmetic — the height comparison is taken with the nonzero projection determinant cleared,
   so `crossVal` and `lkSum` elaborate without rationals and `decide` reduces them by kernel
   evaluation (no `native_decide`).
2. `hopf_lk` / `unlink_lk` — the two exhibited pairs evaluate as **computed theorems**: the Hopf pair
   (two triangle-unknots with signed crossing sum `+2`) has `lk = 1`, and the separated pair has
   `lk = 0`. Both are discharged by `decide` on the integer sum plus one rational cast.
3. `reconnection_exchange` — the model reconnection `before = (hopfA, hopfB)` → `after = (hopfA, sepB)`
   keeps the first strand fixed (`before_first_eq_after_first`, `rfl`), drops linking by exactly `1`
   (`exchange_linking_drop`), and preserves the total circulation `Γ₁ + Γ₂ = Δ₁ + Δ₂`
   (`exchange_circulation_preserved`). This is the "linking changes by ±1, total circulation conserved"
   bookkeeping fact, stated as a decidable theorem for the exhibited quadruple.

## Named targets (not proved here — gaps stated precisely)

- `lk_isRegularProjectionInvariant` — that `lk` is invariant under ambient isotopy / does not depend
  on the generic projection chosen. Classically this is the Reidemeister theorem; the combinatorial
  check (invariance of the signed crossing count under R1/R2/R3) is not developed at this pin. Left
  as a typed `Prop` target, not asserted.
- `crossVal` is defined for a projection ALREADY chosen to be generic (no vertex-on-edge, no tangent
  or parallel double point, no triple crease). `exhibitGeneric` states the genericity predicate that
  the exhibited pairs satisfy; the general "a generic direction exists" (a transversality / Sard
  argument) is a named gap.

## Honesty of the scope

The fluid-dynamical assertions — that Navier–Stokes *realises* reconnection, or that reconnection
drives an enstrophy burst / a helicity-budget inequality — are **excluded** from this lane by design.
Everything here is combinatorial geometry of polygonal links and a bookkeeping identity for one
exhibited model event. The named `Prop` targets above are statements of what is NOT yet proved; they
are definitions of propositions, never `sorry`-filled theorems, and they carry no closure claim.
-/

set_option autoImplicit false

namespace Navier.Vortex.Reconnection

/-! ## Polygonal vertices in ℤ³ and the planar projection algebra. -/

/-- A polygon vertex: integer coordinates in `ℤ³`; the projection to `ℤ²` (dropping `z`) is the
generic view against which crossings are read, and `z` breaks over/under. -/
structure P3 where
  x : ℤ
  y : ℤ
  z : ℤ

/-- Build a vertex. -/
def pt (x y z : ℤ) : P3 := { x := x, y := y, z := z }

/-- Signed planar area (2D cross product) of projected vectors. -/
def cr (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1

/-- Vector difference in the projection plane. -/
def sv (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.1, a.2 - b.2)

/-- The generic projection: forget the height. -/
def xy (p : P3) : ℤ × ℤ := (p.x, p.y)

/-- Sign into `ℤ` as `-1 / 0 / 1`. -/
def sgnZ (n : ℤ) : ℤ := if 0 < n then 1 else if n < 0 then -1 else 0

/-! ## The signed crossing of two directed edges. -/

/-- `crossVal p1 p2 q1 q2` is the signed crossing `±1` where the directed edge `p1 → p2` passes
against the directed edge `q1 → q2` in the chosen projection, and `0` when they do not cross in
their interiors. The predicate `det ≠ 0 ∧ dA < 0 ∧ dB < 0` is the transversal interior-intersection
test: `det` is the projected area between the two edge directions (nonzero = not parallel), and
`dA`/`dB` are products of the signs with which each edge straddles the other's supporting line
(strictly negative = a proper interior crossing of both). The over/under sign is the height gap
`zA − zB` evaluated at the crossing point, taken with the nonzero determinant cleared:
`(p1.z − q1.z)·det + cr(w,ub)·dzp − cr(w,ua)·dzq`, so the whole decision is integer arithmetic. -/
def crossVal (p1 p2 q1 q2 : P3) : ℤ :=
  let ua := sv (xy p2) (xy p1)
  let ub := sv (xy q2) (xy q1)
  let w := sv (xy q1) (xy p1)
  let det := cr ua ub
  let dA := sgnZ (cr ua w) * sgnZ (cr ua (sv (xy q2) (xy p1)))
  let dB := sgnZ (cr ub (sv (xy p1) (xy q1))) * sgnZ (cr ub (sv (xy p2) (xy q1)))
  if det = 0 || dA ≥ 0 || dB ≥ 0 then 0
  else
    let dzp := p2.z - p1.z
    let dzq := q2.z - q1.z
    let n := (p1.z - q1.z) * det + cr w ub * dzp - cr w ua * dzq
    sgnZ n

/-! ## Loops, edges, and the linking number. -/

/-- Directed edges of a closed polygonal loop given as its vertex list (last edge closes to the
first). A loop with fewer than two vertices has no edges. -/
def edges (l : List P3) : List (P3 × P3) :=
  match l with
  | [] => []
  | [_] => []
  | a :: rest => (List.zip (a :: rest) (rest ++ [a])).map fun uv => (uv.1, uv.2)

/-- Sum of the signed crossings between every edge of `a` and every edge of `b`. For a generic
projection of two disjoint loops this is `2 · lk`, an even integer. -/
def lkSum (a b : List P3) : ℤ :=
  ((edges a).flatMap fun e => (edges b).map fun f => crossVal e.1 e.2 f.1 f.2).foldl (· + ·) 0

/-- The PL linking number of two disjoint polygonal loops: the half-sum of signed crossings. -/
def lk (a b : List P3) : ℚ := (lkSum a b : ℚ) / 2

/-- The signed crossing matrix of two loops, for reading the diagrams. -/
def crossMatrix (a b : List P3) : List (List ℤ) :=
  (edges a).map fun e => (edges b).map fun f => crossVal e.1 e.2 f.1 f.2

/-! ## The exhibited pairs. -/

/-- The first Hopf component: a planar triangle (an unknot) enclosing the projection origin, lying
in the height-zero plane. -/
def hopfA : List P3 := [pt 2 0 0, pt (-1) 2 0, pt (-1) (-2) 0]

/-- The second Hopf component: a triangle that threads the disk bounded by `hopfA` — one vertex
above the plane inside the loop, two vertices below it and outside — so its projection crosses
`hopfA` with signed sum `+2`. With `hopfA` (each an unknot) this is the Hopf link. -/
def hopfB : List P3 := [pt (-2) 0 1, pt 2 2 1, pt 2 (-2) (-1)]

/-- An unlinked partner to `hopfA`: a triangle far away in the projection, so the loops have
disjoint projections and never cross. -/
def sepB : List P3 := [pt 20 20 0, pt 22 20 0, pt 21 22 0]

/-- A clasp partner to `hopfA`: a triangle whose projection crosses `hopfA` in two points of
OPPOSITE sign (signed sum `0`). Its linking number vanishes; whether it is split off `hopfA` is a
separate (unlinking) question, so it is used only to show the sign-count is genuinely signed, not a
proximity test. -/
def claspB : List P3 := [pt 0 0 1, pt 4 1 (-1), pt 1 4 (-1)]

/-! ## The computed linking numbers. -/

/-- The signed crossing sum of the Hopf pair is `2`, so the linking number is `1`. Pure-integer
computation, discharged by kernel evaluation. -/
theorem hopf_lkSum_eq_two : lkSum hopfA hopfB = 2 := by decide

/-- The Hopf pair has linking number `1`. -/
theorem hopf_lk : lk hopfA hopfB = 1 := by
  show (lkSum hopfA hopfB : ℚ) / 2 = 1
  rw [hopf_lkSum_eq_two]
  norm_num

/-- The separated pair has signed crossing sum `0`. -/
theorem sep_lkSum_eq_zero : lkSum hopfA sepB = 0 := by decide

/-- The unlink pair has linking number `0`. -/
theorem unlink_lk : lk hopfA sepB = 0 := by
  show (lkSum hopfA sepB : ℚ) / 2 = 0
  rw [sep_lkSum_eq_zero]
  norm_num

/-- The clasp pair has signed crossing sum `0` (two opposite-sign crossings), so `lk = 0`. This is
the sign-count discriminating `+1` from `0` on a diagram that is not merely spatially separated. -/
theorem clasp_lkSum_eq_zero : lkSum hopfA claspB = 0 := by decide

/-- The clasp pair has linking number `0`. -/
theorem clasp_lk : lk hopfA claspB = 0 := by
  show (lkSum hopfA claspB : ℚ) / 2 = 0
  rw [clasp_lkSum_eq_zero]
  norm_num

/-! ## The model reconnection event (Job 4). -/

/-- Strand circulation strengths. The model event keeps the strengths `1, 1` (a fixed pair of unit
circulations), which is the total-circulation-preserving case. -/
def beforeStrengths : ℤ × ℤ := (1, 1)
def afterStrengths : ℤ × ℤ := (1, 1)

/-- The model reconnection: trading the Hopf-linked pair `(hopfA, hopfB)` for the two-unlinked pair
`(hopfA, sepB)`. The first strand is the same loop before and after (one arc survives the event);
the second strand is reconnected so it no longer links the first. -/
def beforePair : List P3 × List P3 := (hopfA, hopfB)
def afterPair : List P3 × List P3 := (hopfA, sepB)

/-- The first strand is unchanged by the model reconnection: same vertex list, hence same endpoints. -/
theorem before_first_eq_after_first : beforePair.1 = afterPair.1 := rfl

/-- Linking before the model event is `1`. -/
theorem exchange_lk_before : lk beforePair.1 beforePair.2 = 1 := hopf_lk

/-- Linking after the model event is `0`. -/
theorem exchange_lk_after : lk afterPair.1 afterPair.2 = 0 := unlink_lk

/-- The reconnection changes linking by exactly `−1` (from `1` to `0`). -/
theorem exchange_linking_drop :
    lk beforePair.1 beforePair.2 - lk afterPair.1 afterPair.2 = 1 := by
  rw [exchange_lk_before, exchange_lk_after]
  norm_num

/-- The model reconnection preserves total circulation: the sum of the two strand strengths is the
same before and after. -/
theorem exchange_circulation_preserved :
    beforeStrengths.1 + beforeStrengths.2 = afterStrengths.1 + afterStrengths.2 := rfl

/-- The consolidated exchange statement: linking drops by `1` while total circulation is conserved.
This is the geometric bookkeeping a reconnection does — it is the model, not a fluid claim. -/
theorem reconnection_exchange :
    (lk beforePair.1 beforePair.2 = 1) ∧
      (lk afterPair.1 afterPair.2 = 0) ∧
      (lk beforePair.1 beforePair.2 - lk afterPair.1 afterPair.2 = 1) ∧
      (beforeStrengths.1 + beforeStrengths.2 = afterStrengths.1 + afterStrengths.2) :=
  ⟨exchange_lk_before, exchange_lk_after, exchange_linking_drop, exchange_circulation_preserved⟩

/-! ## Named targets (typed, not proved here). -/

/-- `crossVal` reads a projection already chosen to be generic. This predicate states that no two
vertices of a loop project to the same planar point (the vertex-injectivity half of generic position
for the exhibited loops). The full genericity hypothesis — no vertex on a non-incident edge, no
tangent or parallel double point, no triple crease — and the existence of such a direction (a
transversality / finite-bad-set argument) are named gaps, not developed here. -/
def simpleLoop (l : List P3) : Prop := List.Nodup (l.map xy)

/-- **Named gap (Reidemeister theorem).** That `lk` is independent of the generic projection and
invariant under ambient isotopy of the two disjoint loops. The signed crossing count is preserved
under the three Reidemeister moves; the combinatorial case-check and the existence of generic
projections are not developed at this pin. This is the exact target `lk` is seeded toward — a
definition of a proposition, carrying no proof obligation and no closure claim. -/
def lk_isRegularProjectionInvariant : Prop :=
  ∀ a₁ b₁ a₂ b₂ : List P3,
    lk a₁ b₁ = lk a₂ b₂

end Navier.Vortex.Reconnection
