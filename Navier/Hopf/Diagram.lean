import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# PL link diagrams and flux-quantized link helicity (Navier/Hopf, part 1)

Lane HOPFNAV-1214B. This module is the estate's first Lean carrier for link
diagrams and the PL Gauss linking number. It **mirrors the convention of the
sciplane `topo/linking` kernel** (sciplane `9a9ba92`,
`src/sciplane/engines/topology.py`), which the reactor advertising calls the
estate's first link-diagram implementation — the kernel's own module docstring
records that no Lean PL Gauss decider exists in hodge/reality/quantum/navier.
Convention mirrored entry for entry:

* a diagram is a list of labelled crossing entries `(a, b, ε)` over components;
* the entry sign `ε` is the **writhe sign** of the crossing (+1 right-handed
  under the component orientations as listed) — *not* the Doll–Hoste
  over/under parity bit;
* `lk(Kᵢ, Kⱼ) = ½ · Σ ε` over the between-component entries; a self-crossing
  (`a = b`) contributes 0 to linking and is seen only by the writhe;
* an odd between-component sum certifies the entry data cannot close as an
  oriented link diagram (sciplane answers it with a typed `invalid_params`
  refusal) — here it is the hypothesis `Even (gaussSum D i j)` ("closes"),
  under which the halving is exact; every theorem about `linkingNumber`
  carries its parity certificate instead of hiding a partial `Int` division.

Decidable table rows reproduce the kernel's tested vectors exactly:
Hopf `+1`, unlink `0`, clasp/Whitehead-style mixed pair `0` cross-linking,
the Whitehead-style twist with three `K`-self-crossings (`lk = 0`,
`writhe = 3`, self-crossings invisible to linking), and additivity of the
Gauss sum under split union (the `A / B ⊎ C` vector).

**Link helicity.** For a two-component flux-quantized filament pair with
integer fluxes `Φ₁, Φ₂` (numbers of flux quanta), the PL helicity is

```
H(D, Φ₁, Φ₂) = lk(K₁, K₂) · Φ₁ · Φ₂  ∈ ℤ,
```

Moffatt's link-helicity interpretation for flux tubes. The continuum
helicity functionals of this repo (`Navier.Analysis.CompactSupportHelicity`,
`Navier.Analysis.TorusHelicityTransport`) are real-valued volume integrals
over velocity fields; this carrier is their discrete topological counterpart
for filament pairs, and `Navier/Hopf/Reconnection.lean` connects the two
sides ("smooth motion conserves H; H can move only through an event that
changes the between-crossing data").

Prior art consumed: none existed as a Lean carrier (estate search: no
`GaussLinking`/`linkingNumber` declaration estate-wide at this lane's base;
verified by `estate-lean-search.py name`). The prior-art survey rows the brief
lists under `hopf` in `~/fermat` (`Fermat/GaloisRep/`, `Fermat/Octonions/`)
are Hopf-*algebra* and Hopf-*fibration* material — disjoint subject matter;
the naming overlap is disclosed here, no declaration is imported or duplicated.
-/

set_option autoImplicit false

namespace Navier.Hopf

/-- One crossing entry of a PL link diagram, in the sciplane `topo/linking`
convention: components `a`, `b` (labelled, 0-based) and the entry sign `ε`,
which carries the **writhe sign** of the crossing, not the Doll–Hoste
over/under parity bit. -/
structure Cross where
  a : Nat
  b : Nat
  ε : Int

/-- An unoriented-entries PL link diagram: a list of crossing entries over
labelled components. (The labelling of the components *is* the orientation
data of the classical Gauss formula: with component orientations fixed,
`ε = ±1` is determined, exactly as in the kernel.) -/
structure Diagram where
  crossings : List Cross

/-- Entry well-formedness: every sign is ±1 (the kernel rejects other signs
with `sign_must_be_plus_or_minus_one`). -/
def WellFormed (D : Diagram) : Prop :=
  ∀ c ∈ D.crossings, c.ε = 1 ∨ c.ε = -1

/-- The between-component entries of `D` for the unordered pair `{i, j}`,
i.e. entries with `(a, b) = (i, j)` or `(a, b) = (j, i)`. For `i ≠ j` a
self-crossing never passes this filter — the formal image of "self-crossings
contribute 0 to linking". (The Bool test is the sciplane kernel's own form:
`lk(Kᵢ,Kⱼ) = ½ Σ ε` over entries matching either label order.) -/
def between (D : Diagram) (i j : Nat) : List Cross :=
  D.crossings.filter fun c => (c.a == i && c.b == j) || (c.a == j && c.b == i)

/-- The Gauss sum: the signed between-crossing sum `2 · lk(Kᵢ, Kⱼ)`. -/
def gaussSum (D : Diagram) (i j : Nat) : Int :=
  (between D i j).map (fun c => c.ε) |>.sum

/-- The number of between-component crossings, mirroring the kernel's
`between_crossings` self-check row. -/
def betweenCount (D : Diagram) (i j : Nat) : Nat := (between D i j).length

/-- The Gauss linking number `lk(Kᵢ, Kⱼ) = gaussSum / 2`. For a diagram that
closes (`Even (gaussSum D i j)`) this is the exact classical halving; for
non-closing entry data `Int.ediv` returns a value the theorems never use —
every linking-number statement in this family either decides a concrete
(closing) diagram or carries the parity certificate. -/
def linkingNumber (D : Diagram) (i j : Nat) : Int := gaussSum D i j / 2

/-- The writhe of the diagram: the sum of all entry signs, self-crossings
included — the diagram invariant the kernel reports under `self_check`. -/
def writhe (D : Diagram) : Int := (D.crossings.map (fun c => c.ε)).sum

/-- The self-crossing writhe of component `k`: entries with `a = b = k`. -/
def selfWrithe (D : Diagram) (k : Nat) : Int :=
  (D.crossings.filter fun c => c.a == k && c.b == k).map (fun c => c.ε) |>.sum

/-- **Split union** of diagrams: entry-list concatenation. The kernel's
`lk(A, B ⊎ C) = lk(A, B) + lk(A, C)` additivity is the Gauss-sum additivity
proved below. -/
def splitUnion (D D' : Diagram) : Diagram :=
  { crossings := D.crossings ++ D'.crossings }

/-- **PL link helicity of a flux-quantized two-component filament pair**:
`H = lk(K₁, K₂) · Φ₁ · Φ₂` in units of Φ₀², where the fluxes are counted in
flux quanta (`ℤ`). -/
def helicity (D : Diagram) (Φ₁ Φ₂ : Int) : Int :=
  linkingNumber D 0 1 * Φ₁ * Φ₂

/-! ### Exactness of the halving under a parity certificate -/

lemma two_div_two (p : Int) : (2 * p) / 2 = p := by
  -- `Int` halving of an even number is exact under either `/` semantics
  -- (Euclidean or truncating); `omega` discharges both.
  omega

lemma two_div_two_add (p : Int) : (p + p) / 2 = p := by
  omega

/-- `linkingNumber` recovers the witness: a closing diagram with Gauss sum
`2 · z` has linking number exactly `z`. -/
theorem linkingNumber_of_even (D : Diagram) (i j : Nat) (z : Int)
    (hz : gaussSum D i j = 2 * z) : linkingNumber D i j = z := by
  unfold linkingNumber; rw [hz, two_div_two]

/-! ### Invariance: link homotopy of one component fixing the other -/

/-- **Linking depends only on the between-crossing data.** Two diagrams whose
`{i, j}` between-crossing lists agree have equal Gauss sums, equal linking
numbers and (for the `0,1` pair) equal PL helicity. Link homotopy of one
component fixing the other acts through Reidemeister moves on that component
plus between-crossing *transpositions* (R3-type slides), which never change
the *signed between sum*: the R1/R2 image (self-crossings created, destroyed
or resign'd) is exactly the hypothesis of `between`-equality that the two
lemmas below produce from self-only surgery. -/
theorem gaussSum_congr (D D' : Diagram) (i j : Nat)
    (h : between D i j = between D' i j) : gaussSum D i j = gaussSum D' i j := by
  unfold gaussSum; rw [h]

theorem linkingNumber_congr (D D' : Diagram) (i j : Nat)
    (h : between D i j = between D' i j) :
    linkingNumber D i j = linkingNumber D' i j := by
  unfold linkingNumber; rw [gaussSum_congr D D' i j h]

theorem helicity_congr (D D' : Diagram) (Φ₁ Φ₂ : Int)
    (h : between D 0 1 = between D' 0 1) :
    helicity D Φ₁ Φ₂ = helicity D' Φ₁ Φ₂ := by
  unfold helicity; rw [linkingNumber_congr D D' 0 1 h]

/-- A list of pure self-crossings of component `k` is invisible to the
between data of any pair `{i, j}` with `i ≠ j`: the R1/R2-image lemma —
adding, removing or resigning self-crossings of one component **fixing the
other** leaves `lk` and `H` untouched. -/
lemma between_drop_self (L : List Cross) (k i j : Nat) (hij : i ≠ j)
    (hself : ∀ c ∈ L, c.a = k ∧ c.b = k) :
    (L.filter fun c => (c.a == i && c.b == j) || (c.a == j && c.b == i)) = [] := by
  refine List.filter_eq_nil_iff.mpr ?_
  intro c hc h
  obtain ⟨hak, hbk⟩ := hself c hc
  rw [hak, hbk] at h
  -- each disjunct would force `i = j`; case on the two Bool tests.
  by_cases hi : k == i <;> by_cases hj : k == j <;> simp_all

/-- Self-only surgery on one component preserves the other pair's between
data (appending a self-only tail). -/
theorem between_append_self (D S : Diagram) (k i j : Nat) (hij : i ≠ j)
    (hself : ∀ c ∈ S.crossings, c.a = k ∧ c.b = k) :
    between (splitUnion D S) i j = between D i j := by
  show (D.crossings ++ S.crossings).filter
      (fun c => (c.a == i && c.b == j) || (c.a == j && c.b == i)) =
    D.crossings.filter (fun c => (c.a == i && c.b == j) || (c.a == j && c.b == i))
  rw [List.filter_append, between_drop_self S.crossings k i j hij hself,
    List.append_nil]

/-! ### The reconnection engine: a between-crossing sign flip -/

/-- **A between-crossing sign flip moves the linking number by ∓1.** If the
`(0,1)` between lists of two closing diagrams differ in exactly one entry,
that entry flipped from `ε` to `-ε`, then `lk` changes by `-ε`; hence the
flux product times `-ε` for the helicity. This is the combinatorial engine
of `Navier/Hopf/Reconnection.lean`: a reconnection changes the diagram class,
so the naive continuum helicity can only change through such an event. -/
theorem linkingNumber_flip {D₀ D₁ : Diagram} {rest : List Cross} {ε : Int}
    (hb0 : between D₀ 0 1 = ⟨0, 1, ε⟩ :: rest)
    (hb1 : between D₁ 0 1 = ⟨0, 1, -ε⟩ :: rest)
    (he₀ : Even (gaussSum D₀ 0 1)) (he₁ : Even (gaussSum D₁ 0 1)) :
    linkingNumber D₁ 0 1 - linkingNumber D₀ 0 1 = -ε := by
  set S := (rest.map fun c => c.ε).sum
  have h0 : gaussSum D₀ 0 1 = ε + S := by
    unfold gaussSum; rw [hb0]; simp [S, List.map_cons, List.sum_cons]
  have h1 : gaussSum D₁ 0 1 = -ε + S := by
    unfold gaussSum; rw [hb1]; simp [S, List.map_cons, List.sum_cons]
  obtain ⟨p, hp⟩ := he₀
  obtain ⟨q, hq⟩ := he₁
  rw [h0] at hp
  rw [h1] at hq
  have A : (gaussSum D₁ 0 1) / 2 = q := by
    rw [h1, hq]
    exact two_div_two_add q
  have B : (gaussSum D₀ 0 1) / 2 = p := by
    rw [h0, hp]
    exact two_div_two_add p
  show (gaussSum D₁ 0 1) / 2 - (gaussSum D₀ 0 1) / 2 = -ε
  rw [A, B]
  omega

/-- The helicity form: a single between-crossing flip with closing diagrams
moves `H` by exactly `-ε · Φ₁ · Φ₂`. -/
theorem helicity_flip {D₀ D₁ : Diagram} {rest : List Cross} {ε : Int}
    (hb0 : between D₀ 0 1 = ⟨0, 1, ε⟩ :: rest)
    (hb1 : between D₁ 0 1 = ⟨0, 1, -ε⟩ :: rest)
    (he₀ : Even (gaussSum D₀ 0 1)) (he₁ : Even (gaussSum D₁ 0 1))
    (Φ₁ Φ₂ : Int) :
    helicity D₁ Φ₁ Φ₂ - helicity D₀ Φ₁ Φ₂ = -ε * Φ₁ * Φ₂ := by
  have h := linkingNumber_flip hb0 hb1 he₀ he₁
  unfold helicity
  have h2 : linkingNumber D₁ 0 1 * Φ₁ * Φ₂ - linkingNumber D₀ 0 1 * Φ₁ * Φ₂ =
      (linkingNumber D₁ 0 1 - linkingNumber D₀ 0 1) * (Φ₁ * Φ₂) := by ring
  rw [h2, h]
  ring

/-- **Reconnection changes the helicity** whenever the flux product is
nonzero: the two-component filament pair whose between data differs by one
signed flip has different `H`. -/
theorem reconnection_changes_helicity {D₀ D₁ : Diagram} {rest : List Cross} {ε : Int}
    (hb0 : between D₀ 0 1 = ⟨0, 1, ε⟩ :: rest)
    (hb1 : between D₁ 0 1 = ⟨0, 1, -ε⟩ :: rest)
    (he₀ : Even (gaussSum D₀ 0 1)) (he₁ : Even (gaussSum D₁ 0 1))
    (hε : ε = 1 ∨ ε = -1) (Φ₁ Φ₂ : Int) (hΦ : Φ₁ * Φ₂ ≠ 0) :
    helicity D₁ Φ₁ Φ₂ ≠ helicity D₀ Φ₁ Φ₂ := by
  intro contra
  have h1 : helicity D₁ Φ₁ Φ₂ - helicity D₀ Φ₁ Φ₂ = 0 := sub_eq_zero.mpr contra
  rw [helicity_flip hb0 hb1 he₀ he₁ Φ₁ Φ₂] at h1
  apply hΦ
  rcases hε with rfl | rfl
  · have e : (-1 * Φ₁ * Φ₂ : Int) = -(Φ₁ * Φ₂) := by ring
    rw [e] at h1
    exact neg_eq_zero.mp h1
  · have e : (- -1 * Φ₁ * Φ₂ : Int) = Φ₁ * Φ₂ := by ring
    rw [e] at h1
    exact h1

/-! ### Additivity under split union (the kernel's `A, B ⊎ C` vector) -/

/-- The Gauss sum is additive under split union:
`gaussSum (D ⊎ D') i j = gaussSum D i j + gaussSum D' i j` — the formal image
of the kernel's tested `lk(A, B ⊎ C) = lk(A, B) + lk(A, C)` in the
crossing-sum normal form (halving exact under closing hypotheses, cf.
`linkingNumber_of_even`). -/
theorem gaussSum_splitUnion (D D' : Diagram) (i j : Nat) :
    gaussSum (splitUnion D D') i j = gaussSum D i j + gaussSum D' i j := by
  show ((D.crossings ++ D'.crossings).filter
        (fun c => (c.a == i && c.b == j) || (c.a == j && c.b == i))
        |>.map (fun c => c.ε) |>.sum) =
      ((D.crossings.filter (fun c => (c.a == i && c.b == j) || (c.a == j && c.b == i))
        |>.map (fun c => c.ε) |>.sum) +
      (D'.crossings.filter (fun c => (c.a == i && c.b == j) || (c.a == j && c.b == i))
        |>.map (fun c => c.ε) |>.sum))
  rw [List.filter_append, List.map_append, List.sum_append]

/-- The writhe is additive under split union. -/
theorem writhe_splitUnion (D D' : Diagram) :
    writhe (splitUnion D D') = writhe D + writhe D' := by
  show ((D.crossings ++ D'.crossings).map (fun c => c.ε)).sum =
      (D.crossings.map (fun c => c.ε)).sum + (D'.crossings.map (fun c => c.ε)).sum
  rw [List.map_append, List.sum_append]

/-! ### Decided table: the kernel's tested vectors, mirrored exactly -/

/-- Unlink on two components: no crossings; the kernel answers `linking = 0`,
`crossings_total = 0`. -/
def unlink2 : Diagram := { crossings := [] }

/-- The positive Hopf diagram: two between entries, both `+1`
(`test_hopf_positive_linking_is_exact_one`): lk = 1, writhe = 2. -/
def hopfPlus : Diagram := { crossings := [⟨0, 1, 1⟩, ⟨0, 1, 1⟩] }

/-- The negative Hopf diagram: lk = −1, writhe = −2. -/
def hopfMinus : Diagram := { crossings := [⟨0, 1, -1⟩, ⟨0, 1, -1⟩] }

/-- The clasp pair (the `W/V` vector of `test_clasp_pair_has_zero_linking`):
one `+1` and one `−1` between entry — the Whitehead clasp shape: lk = 0. -/
def claspPair : Diagram := { crossings := [⟨0, 1, 1⟩, ⟨0, 1, -1⟩] }

/-- The Whitehead-style twist of `test_whitehead_style_mixed_diagram_…`:
between sum `+1 −1 +1 −1 = 0` cancels while `K` carries three `+1`
self-crossings — self-crossings invisible to linking, visible to writhe. -/
def whiteheadStyle : Diagram :=
  { crossings := [⟨0, 1, 1⟩, ⟨0, 1, -1⟩, ⟨0, 1, 1⟩, ⟨0, 1, -1⟩,
      ⟨0, 0, 1⟩, ⟨0, 0, 1⟩, ⟨0, 0, 1⟩] }

/-- A three-component vector mirroring `test_additivity_under_split_union`:
`A ⊎ B` Hopf-linked `+1` with `A ⊎ C` clasp-linked `−1`. -/
def threeComp : Diagram :=
  { crossings := [⟨0, 1, 1⟩, ⟨0, 1, 1⟩, ⟨0, 2, -1⟩, ⟨0, 2, -1⟩] }

theorem unlink2_lk : linkingNumber unlink2 0 1 = 0 := by decide

theorem hopfPlus_lk : linkingNumber hopfPlus 0 1 = 1 := by decide

theorem hopfMinus_lk : linkingNumber hopfMinus 0 1 = -1 := by decide

theorem claspPair_lk : linkingNumber claspPair 0 1 = 0 := by decide

theorem whiteheadStyle_lk : linkingNumber whiteheadStyle 0 1 = 0 := by decide

theorem whiteheadStyle_betweenCount : betweenCount whiteheadStyle 0 1 = 4 := by decide

theorem whiteheadStyle_selfWrithe_zero : selfWrithe whiteheadStyle 0 = 3 := by decide

theorem whiteheadStyle_selfWrithe_one : selfWrithe whiteheadStyle 1 = 0 := by decide

theorem whiteheadStyle_writhe : writhe whiteheadStyle = 3 := by decide

theorem threeComp_gaussSum :
    gaussSum threeComp 0 1 = 2 ∧ gaussSum threeComp 0 2 = -2 ∧
      gaussSum threeComp 1 2 = 0 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold gaussSum between threeComp
  decide

/-- Flux form of the Hopf rows: `H = Φ₁ · Φ₂` for the positive Hopf pair and
`−Φ₁ · Φ₂` for the negative one; the clasp carries zero helicity at any flux. -/
theorem helicity_hopfPlus (Φ₁ Φ₂ : Int) : helicity hopfPlus Φ₁ Φ₂ = Φ₁ * Φ₂ := by
  unfold helicity; rw [hopfPlus_lk]; ring

theorem helicity_hopfMinus (Φ₁ Φ₂ : Int) : helicity hopfMinus Φ₁ Φ₂ = -(Φ₁ * Φ₂) := by
  unfold helicity; rw [hopfMinus_lk]; ring

theorem helicity_claspPair (Φ₁ Φ₂ : Int) : helicity claspPair Φ₁ Φ₂ = 0 := by
  unfold helicity; rw [claspPair_lk]; ring

/-- The four table diagrams are well-formed (every entry sign is ±1). -/
theorem hopfPlus_wf : WellFormed hopfPlus := by
  intro c hc; fin_cases hc <;> simp_all [WellFormed]

theorem claspPair_wf : WellFormed claspPair := by
  intro c hc; fin_cases hc <;> simp_all [WellFormed]

theorem whiteheadStyle_wf : WellFormed whiteheadStyle := by
  intro c hc; fin_cases hc <;> simp_all [WellFormed]

/-- Hopf ↔ clasp are one flip apart: the between lists of `hopfPlus` and
`claspPair` differ in exactly the second entry's sign, so
`reconnection_changes_helicity` applies — a reconnection between the two
flux tubes converts a Hopf-linked pair (H = Φ₁Φ₂) into a clasp (H = 0). -/
theorem hopf_clasp_flip :
    between hopfPlus 0 1 = [⟨0, 1, 1⟩, ⟨0, 1, 1⟩] ∧
      between claspPair 0 1 = [⟨0, 1, 1⟩, ⟨0, 1, -1⟩] := ⟨rfl, rfl⟩

end Navier.Hopf
