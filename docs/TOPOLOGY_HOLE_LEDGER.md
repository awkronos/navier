# Topology hole ledger — navier import-graph H2 voids

| field | value |
| --- | --- |
| instrument | `holedump` (campaign 1212 tool) over the `reality-graphhodge` library at `b2c5dcbd`; flag 2-skeleton of the file-level `import` graph |
| graph | `\|V\|=1102` tracked `.lean` files, `\|E\|=3146` import edges, 1 component, 1535 triangles, 104,916 chordless cycles ≤8 (complete), pure DAG (0 directed cycles) |
| baseline Betti | `H0=Z^1`, `H1=Z^808` (237 of the 808 free generators carry a named short representative, length 4–8; 571 are Smith-basis circuits with no named short witness), `H2=Z^298` — the 298 voids are this ledger's population |
| flow split (exact / coexact / harmonic) | 0.652 / 0.169 / 0.179 |
| baseline commit | `a325d5ae64ceb7fa5e26938dc80d43c07e38ac5c` — the tree the baseline dump was taken on. The lane then rebased twice: onto `7fb9e7c35420e073c4e7bceae97f052d5bef303b` (changes **zero** `.lean` files, so the dump transfers unchanged) and finally onto `39c600834b21` (PR #27 CI fix; carries PR #14's new module `Navier/Analysis/UnifiedDimCriticalityBridge.lean` + one `Navier.lean` line). Neither added module nor the CI fix touches the 41 filled files, and the re-measurement on the final rebased tree gives the same **`H2 = 164`** (see §Verification), so the dump remains the authority for the before side. |
| census cross-reference | `FULL_ESTATE_TOPOLOGY.md` row `navier`: 1102 / 3146 / β₁=2045 / 1535 tris / chordless 104,916 (complete) / homology **REFUSED** (`beta1=2045 exceeds census caps 2000/2500`) / 0.652-0.169-0.179 / DAG ✓ — i.e. the estate census never measured navier's voids; this ledger is the first uncapped measurement of them, and `H2=Z^298` is new data for the estate |
| seat / host | `~/seats/1213/HOLECLOSE-1213@navier`, lane `HOLECLOSE-1213`, `Tims-MacBook-Pro-2.local`, measured 2026-12-13 |
| docs convention | `docs/` exists and mixes `UPPER_CASE.md` (e.g. `FALSIFICATION_LEDGER.md`) with prose names; this file follows the campaign's `TOPOLOGY_HOLE_LEDGER.md` name |

## How the mechanics work

1. The graph is the flag 2-skeleton: vertices are files, edges are `import` lines,
   2-simplices are graph triangles, and the complex carries **no 3-cells by
   construction**. A void is therefore a 2-cycle — a set of triangles whose edge boundary
   cancels — that is not the boundary of any chain of triangles: `b2 = nullity(d2)`. That
   is what the instrument reports, confirmed independently on two corpora: navier
   1535 triangles, `rank d2 = 1237`, `1535 − 1237 = 298`; the estate census's tauceti row
   prints "tracked SNF 731×231 … rankC=229, H2=Z^2", i.e. `231 − 229 = 2`.
2. `ker d2` is monotone under **adding** edges: an apex cone over a K4 shell turns
   1 void into 4. Voids therefore shrink **only by deleting an edge** — apex
   nucleation is the `H1`/harmonic mechanic, never the `H2` one.
3. Lean 4 plain `import` is transitively re-exporting: if `C` imports `B` and `B`
   imports `A`, `C` sees `A`'s names. Deleting a line `import T` from `S` changes
   nothing, for `S` or for any consumer, **iff `T` is still reachable from `S` via
   one of `S`'s other imports** — exactly the predicate used here.
4. That is why each fill is compile-safe a priori; the batched Studio build then
   proves it per file, and the repository's own ratchet
   (`tools/module-closure-check.py`) proves no module left the axiom-audit reach of
   `Navier.lean`.
5. Deletion-only fills can **raise** `H1` (a bounding triangle dies with the edge),
   so both Betti numbers are reported before and after.

## Summary

| | voids | files | edges deleted |
| --- | --- | --- | --- |
| baseline population | 298 | — | — |
| **FILL** (this commit) | **152 predicted — 152 shells broken; 18 new shells appeared; net −134 (298→164)** | 41 | 62 |
| KEEP — `pin-overlay` (audit enumerator is the only plain edge) | 94 | 2 | — |
| KEEP — `vendored-pin` (`Navier/Construction` slice vs upstream pin) | 30 | 32 | — |
| KEEP — mixed audit + vendored | 6 | — | — |
| KEEP — umbrella/`PUBLIC`-only shell, no plain edge at all | 2 | — | — |
| DEFER — fillable, beyond the 40-file cap (debt backlog) | 14 | 13 | — |
| total | **298** | | |

Shape dominance (estate-level finding for navier): **root-star**. 246 of the 298
shells (83%) contain `Navier.lean` itself, and 244 shells carry both a `PLAIN` and
an `UMBRELLA` redundant edge. The repository law that the root umbrella must list
every module (`tests/test_module_closure_gate.py`, `tools/module-closure-check.py`)
is what *generates* the majority of navier's void population: the umbrella plus any
two files already related by a construction edge forms the triangle shell, and the
only killable edge in such a shell is the plain construction line, never the
umbrella line. navier's voids are the price of its own audit wiring, not rot.

Measured on the post-fill working tree with a second, independent implementation
(this lane's own GF(2) chain complex over the seat's `import` lines — which reproduces
the baseline exactly: `V=1102`, `E=3146`, tris 1535, `rank d2=1237`, `H2=298`, `b1=808`),
and confirmed by the `holedump`/`postcheck` run:

| quantity | baseline | after | delta |
| --- | --- | --- | --- |
| `H2` voids (2-skeleton `ker d2`) | 298 | **164** | **−134** |
| — of the 298 base witnesses: broken by a deleted line | 152 targeted | **152 broken** (postcheck-verified, unique) | every predicted kill landed |
| — intact witnesses | 146 | 146 | 0 |
| — **new** shells created by the deletions | 0 | **18** | +18 |
| `H1` (free generators) | 808 | **813** (814 on the rebased tree) | **+5** |
| triangles | 1535 | 1334 | −201 |
| `rank d2` | 1237 | 1170 | −67 |
| tetrahedra (`K4` count) | 1340 | 660 | −680 |
| import edges | 3146 | 3084 (3094 on the rebased tree — main added 10 lines of its own) | −62 from this commit |
| vertices | 1102 | 1102 (1103 rebased) | 0 from this commit |
| `H2` of the FULL flag complex (3-cells included) | 0 | 0 | 0 |

**Confirmed by the instrument itself.** The `holedump` re-run on the filled tree reports
`1102 nodes 3084 edges | H0=Z^1 H1=Z^813 H2=Z^164 | named reps 241 | voids 164`; its dump
metadata matches this lane's table line for line (`triangles 1334`, `rank_c 1170`,
`edges 3084`, `nodes 1102`), and
`holedump postcheck navier-base.json <seat> navier-post.json` attributes the 298 baseline
witnesses as **destroyed 152 / alive 146** — identical to this lane's independent per-witness
test and to its Betti numbers. Three separate computations, one result.

**Per-shell attribution** (each base witness's triangle set re-tested against the post-fill
edge set): all **152** shells the cover targeted had at least one edge deleted — i.e. the
cover's predictions were individually correct, not optimistic — while **18 shells that did not
exist at baseline appeared**, giving the net 298 → 164. Triangle removal is not a pure
subtraction: 62 lines took 201 triangles with them (3.2 per line, because a redundant line is
usually carried by several mutual triangles), and deleting a triangle from a complex whose
classes are all of `ker d2` can free a combination that was previously pinned by it. The 18
are the cost side of the fill and are listed in the debt backlog below rather than hidden in
the delta. `H1`
**rose** by 5 free generators, which is the expected direction: a triangle that bounded a
void also bounded a cycle, and when the triangle dies the cycle it was absorbing becomes
independent. The brief's warning that leaf cuts can raise `H1` is confirmed on this repo
rather than feared.

`H2` of the full flag complex stays 0 on both sides: with a 3-simplex admitted for every
`K4`, every one of these shells bounds a tetrahedral chain (`rank d3` = 298 at base, 164
after, always equal to `nullity d2`). The 298/164 void count is a statement about the
**2-skeleton** — the surface a reader sees when nothing but pairwise imports is drawn —
which is the definition the instrument and the estate census both use.

## Cluster table

Clusters are joined by shared redundant edge, then by directory family; each void
is assigned to exactly one row (152 + 94 + 30 + 6 + 2 + 14 = 298).

| # | members (files) | shape | interpretation | verdict | action | post-measure |
| --- | --- | --- | --- | --- | --- | --- |
| F1 | `ContinuousLeiLin*` ×10 (52 voids, 12 edges) | chain-closure | The continuous Lei–Lin mild-solution machine: `Space → Dissipation → TimeDuhamel → SelfMap{Mid,Top}{1,3,4,Aux1} → Reality/FrequencyODE/PhysicalCarrier`. Each stage re-imports not only its immediate predecessor but ancestors two and three hops back. `ContinuousLeiLinDissipation.lean`'s own header describes the chain it sits in ("This module supplies the exact continuous-space analogues on the literal Fourier carrier of `ContinuousLeiLinSpace`. It is the missing input named in the header of `ContinuousLeiLinTimeDuhamel`") — yet after this commit it keeps only `import Navier.Analysis.ContinuousLeiLinTimeDuhamel`, because `ContinuousLeiLinSpace` arrives through it. Checked concretely rather than assumed: the file
still says `open Navier.Analysis.ContinuousLeiLinSpace` and references that namespace 9 times,
and `ContinuousLeiLinTimeDuhamel.lean:1` is `import Navier.Analysis.ContinuousLeiLinSpace` —
so the surviving import is the one that supplies every name the deleted line used to. The shells encircle the Duhamel step: the same propagator is reachable through `Dissipation` and directly, and the direct line is the hole's only non-umbrella edge. | FILL | deleted 12 lines (`Dissipation→ContinuousLeiLin` 25 voids alone; `SelfMap→TimeDuhamel/Dissipation/Space` 12) | **broken — verified by `holedump postcheck`** |
| F2 | `Energy*`, `Galerkin*`, `LocalEnstrophy`, `ConvectionCurl` ×7 (15 voids, 7 edges) | chain-closure | The energy budget: pointwise balance, instantaneous integral balance, viscous dissipation, pressure integral, Galerkin projected/modeled/energy-budget. Each balance sheet imports the ingredient it differentiates *and* the sheet that already integrated it. | FILL | deleted 7 lines | **broken — verified by `holedump postcheck`** |
| F3 | `BKMLogBootstrap`, `BKMForcedBreakdownNecessity` ×2 (14 voids, 3 edges) | fan-diamond | Beale–Kato–Majda staging: `BKMLogBootstrap` fans to both `BealeKatoMajda` (the general theorem) and `BiotSavartKernel` (one input to it), so the general line is redundant against the specialised one already present. | FILL | deleted 3 lines | **broken — verified by `holedump postcheck`** |
| F4 | `CompactSupportHelicity`, `CompactSupportSteadyObstruction`, `SpinorMadelungYangMillsBridge`, `TorusHelicityTransport` ×4 (17 voids, 9 edges) | fan-diamond | Helicity transport across the three carrier pictures (compact-support, spinor/Madelung, torus). Each file imports `Navier.Problem` or a vorticity/curl primitive directly while reaching it through its own bridge module. The `→Navier.Problem` lines are ordinary layering debt here — `Problem.lean` stays inside the closure via the file's other imports. | FILL | deleted 9 lines | **broken — verified by `holedump postcheck`** |
| F5 | `DeadlineParameterizedWholeSpaceBreakdown` (11 voids, 6 edges), `CompactPathBreakdown` (6 voids, 2 edges) | fan-diamond | The breakdown consumers import the whole viscosity/admissibility/force-decay family *and* `MaximalNonextension`, which already re-supplies the endpoint forms. It holds 15 distinct transitively redundant lines — the most of any file outside the two protected families (repo-wide the leaders are `AxiomAudit.lean` 236 and the vendored `Construction/CorrectionStep.lean` 29, both kept by rule); the cover deleted 6 of its 15 because it stops once a shell is hit. | FILL | deleted 8 lines | **broken — verified by `holedump postcheck`** |
| F6 | `WienerH3PieceBalance`, `WienerMildGood`, `Envelope{FourierUniqueness,RepFamily,DatumSeed}` ×5 (15 voids, 10 edges) | chain-closure | Wiener/H3 envelope machinery; the envelope family imports both the restart lemma and the uniqueness result that already derives it. | FILL | deleted 10 lines | **broken — verified by `holedump postcheck`** |
| F7 | `LinkedBoxX2Carrier` ×1 (4 voids, 3 edges) | fan-diamond | The box carrier names three of its own representative suppliers (`CommonRepresent`, `EverywhereRepresent`, `Actual`) directly while importing the assembled carrier that re-exports them. | FILL | deleted 3 lines | **broken — verified by `holedump postcheck`** |
| F8 | `ConditionalRegularity`, `ParabolicCaccioppoli`, `WholeSpaceSolenoidalHeatViscousDomination`, `WeightIntegrability` ×4 (10 voids, 4 edges) | chain-closure | Conditional-regularity consumers importing their own transitive ancestors (`EnergyNormBridge`, `EnergyObstruction`, `MaximalNonextension`, `OfficialABEncoding`). | FILL | deleted 4 lines | **broken — verified by `holedump postcheck`** |
| F9 | `CrownBridgeReduction`, `CriticalMildRestart`, `LeiLinCoerciveTerminal`, `ForceNormBridge`, `ControlNRecord31` ×5 (6 voids, 5 edges) | misc leaf | single-hop redundancies in the crown/mild bridge layer. | FILL | deleted 5 lines | **broken — verified by `holedump postcheck`** |
| F10 | `Routes/R7/GeneratedSupportStrictGrowth` ×1 (2 voids, 1 edge) | chain-closure | `GeneratedSupportStrictGrowth → GeneratedSupport`, already reachable through `FullFieldLeakage`. | FILL | deleted 1 line | **broken — verified by `holedump postcheck`** |
| K1 | `Navier/AxiomAudit.lean`, `Navier/ConditionalAudit.lean` (94 voids; **236 + 16** distinct plain redundant lines across the whole shell set, 72 of them standing in these 94 voids after the fills) | pin-overlay | **KEEP.** Read first, as required. `AxiomAudit.lean` opens with 90 imports and the docstring "Raw axiom audit for the public formal infrastructure … Each command below asks Lean for the transitive axioms of a named declaration", followed by ~600 `#print axioms` commands; `ConditionalAudit.lean` is the same shape with `#check` + `#print axioms` and states it does not use "axiom output as current-source evidence". Their import list *is* the audit surface: a line there is not a convenience load, it is the assertion "this module is inside the audited cone". Both are also declared `INTENTIONAL_LEAVES` in `tools/module-closure-check.py`, i.e. deliberately outside the `Navier.lean` closure so that `make axioms` elaborates them standalone. Deleting a redundant line would leave the compiled names untouched but would silently narrow the audited cone of a future reader. 94 voids exist only because of these lines: they are the documented price of the repo's axiom-audit contract. | KEEP-DOCUMENTED | none | unchanged by construction |
| K2 | `Navier/Construction/*` — 32 files, 75 plain redundant edges (30 voids) | vendored-pin | **KEEP.** These files carry `Upstream source: NavierStokes/<file>.lean` headers and are graded against the pin `8937a8f4` by `scripts/check_construction_drift.py`, which splits the leading `import` lines and requires `navy_imports == ups_imports`; a deleted line is reported as `DRIFT … (imports differ only: body identical)` even with a byte-identical body. The vendored-slice equality contract outranks a layering cleanup here, and the fix is upstream-first, not local. (The `fill_plan` report lists only 15 of those 75 lines because its greedy cover stops once a shell is killable by any one edge; the shell tables carry the full 75.) | KEEP-DOCUMENTED | none | unchanged by construction |
| K3 | mixed audit + vendored (6 voids) | pin-overlay + vendored-pin | **KEEP.** Shell whose plain edges split between K1 and K2 sources; killing it needs one of the two contracts to move. | KEEP-DOCUMENTED | none | unchanged |
| K4 | umbrella-only shells (2 voids) | root-star | **KEEP.** No plain redundant edge at all: every redundancy in the shell is an `UMBRELLA` (no-declaration import surface) or `PUBLIC` line, which the brief and `eisler`'s umbrella law forbid touching. | KEEP-DOCUMENTED | none | unchanged |

## Harmonic-debt rows (navier harmonic share 0.179)

`H1` has rank 808 against a cycle space of dimension 2045 (rank ratio 0.395); the
energy-weighted split the census reports is 0.179 — the two differ because the split
weights the cycle space by `‖·‖_w`, so it is a mass share, not a rank count. Both are
given rather than one. At 0.179 navier is the third-most-harmonic Lean corpus in the
estate census (reimann 0.232, hong 0.186, navier 0.179, against tao 0.027 and the
estate floor 0.000 at fep/eisler).
The debt is not scattered — it is a handful of very long rings. The ten longest
circuit representatives in `navier-base.json` are **89–93 files** each, and every one
of them runs through **85–86 `Navier/Construction/` files** plus 2–5
`Analysis`/`Breakdown` files plus `Navier.lean` (and in one case `Navier/APIPin.lean`):

```
gen=4   len=93  Construction 85 | Analysis 4 | Breakdown 2
gen=104 len=93  Construction 85 | Analysis 5 | ROOT 1
gen=8   len=89  Construction 86 | APIPin 1 | ROOT 1
```

The census's top harmonic *edges* are the same object read locally: `#1` and `#3–#4`
are incident to `Construction/ActualCandidateAssembly.lean` (`|h|√w=2.38`, `cyc_part=3`),
`#2` is `Analysis/PeriodicConstructedBreakdown → Construction/ActualCandidateAssembly`,
and `#6` is the `Construction/R3/WholeSpaceUniqueness → Construction/R3FiniteEnergyComparison`
chord with `cyc_part=20` — the highest cycle participation among the census's ten
reported harmonic edges, i.e. one chord shared by 20 distinct short cycles.

Interpretation and verdict, per ring family:

| ring | what it encircles | verdict |
| --- | --- | --- |
| CriticalM→Construction→`Navier.lean` (gens 4, 104, 186, 795, len 93) | the crown assembly chain: `CriticalMild*` builds the mild solution, hands it to ~85 sequential `Construction/` stages, and the finished candidate returns to the root umbrella, which re-imports both endpoints of the chain | **KEEP-DOCUMENTED.** Both closing edges are mandated: the umbrella line by `tools/module-closure-check.py` + `tests/test_module_closure_gate.py` (a module outside `Navier.lean`'s closure is invisible to `scripts/AuditAllAxioms.lean`), and the chain-internal lines by the vendored pin (K2). The ring is a property of the audit wiring, not a missing lemma. |
| `ActualCandidateAssembly` star (top edges #1–#5, `cyc_part=3`) | the selected candidate's assembly hub, which the audit files and the breakdown consumers both name directly | **KEEP-DOCUMENTED** for the same reason; its cycles are inside the K2 population. |
| `R3/WholeSpaceUniqueness → R3FiniteEnergyComparison`, `cyc_part=20` | the R3 uniqueness/energy-comparison chord that 20 distinct short cycles share | **FILL-adjacent, kept:** the chord lives in `Navier/Construction/R3/`, a vendored slice (K2). Not free to cut. |
| `Analysis/ComplexFrequencyHeatLeray → CriticalMildDuhamel → …` long tail | the mild-series spine feeding the crown | partly in F1/F9 fills; residual ring is root-star (K4). |

The exact/coexact/harmonic **split** is reported for the baseline only
(0.652 / 0.169 / 0.179), as a measured absence rather than an estimate: that triple is a
product of the HODGECYX census pass, and its own caps refuse navier's homology
(`beta1=2045 exceeds census caps 2000/2500` — which is exactly why this lane had to run the
uncapped `holedump` to see the voids at all). Re-deriving a post-fill split would mean
re-running that capped instrument on a changed tree, and quoting a number it refuses is not
evidence. What the fills *do* say about the harmonic part is the directly measured
`H1: 808 → 813` above — the free-generator count that the harmonic share is built from — plus
the ring inventory in this section, which is unchanged in kind: every long ring still runs
through the vendored `Construction/` chain and the root umbrella.

Apex/bridge modules added: **zero.** An apex for these rings would be a theorem
stating something non-trivial about a 90-stage assembly chain (e.g. "the assembled
candidate inherits property P from stage k"), which is genuine mathematics on the
Clay-facing surface. `AGENTS.md` explicitly forbids adding "redundant chain records,
cofinality aliases, numerical surrogates, or result-as-hypothesis wrappers" — a
topology-motivated bridge lemma with no named consumer is exactly that class. Honest
per-ring verdicts are the result here, per the shared brief.

## Residual-KEEP reasons (named)

- `pin-overlay` — `Navier/AxiomAudit.lean` and `Navier/ConditionalAudit.lean`: the
  import list is the audit contract; both are declared `INTENTIONAL_LEAVES` in the
  repo's own closure ratchet. 94 voids.
- `vendored-pin` — 32 `Navier/Construction/*.lean` files (75 redundant lines) whose import *set* is
  compared against upstream pin `8937a8f4` by `scripts/check_construction_drift.py`.
  30 voids.
- `umbrella` — `Navier.lean` (root, full listing, 246 of 298 shells) and pure
  re-export files: designed API surface, `eisler`/quantum law. Never deleted.
- `public` — no `public import` / `import +` line was deleted (verdict tagged them
  `PUBLIC` and they were excluded from the candidate pool).
- `file cap` — 14 voids whose shell has a plain killable edge in a non-audit,
  non-vendored file, deferred to stay inside ~40 touched files (backlog below).

## Surviving population, measured (164 voids)

Tracked witness-by-witness, not by re-basing: each of the 298 baseline voids is re-tested
against the post-fill edge set — **152 broken, 146 intact**. The after-complex has
`nullity d2 = 164`, so 18 further independent classes appear out of the surviving triangle
set (removing triangles lowers `rank d2`, which frees combinations). Classifying the 146
carried-over survivors on the post-fill graph, with the root umbrella `Navier.lean` and every
declaration-less umbrella file counted as contract-gated (not ordinary):

| survivor class | voids | meaning |
| --- | --- | --- |
| audit / root-umbrella redundancy only | **96** | contract-gated: the only remaining killable line is the protected umbrella or an audit enumerator |
| vendored slice and/or root umbrella only | **30** | contract-gated (K2) |
| **has an ordinary fillable edge** | **20** | real remaining chain debt, cuttable without touching any contract |

Follow-up cost, measured: a cover over those 20 is **20 lines over 19 files** (each line
kills exactly one survivor — the residue is thin and scattered, unlike the pre-fill
population where one line killed up to 25). Top of that list:
`Analysis/LerayWeak → import Navier.Analysis.EnergyNormBridge`,
`Analysis/FourierBridge → import Navier.Analysis.OfficialABEncoding`,
`Analysis/GB_CurlNoncommuteFirstMode → import Navier.Analysis.GalerkinBasis`,
`Analysis/ViscosityEndpoints → import Navier.OfficialProblem`,
`Analysis/ConditionalRegularity → import Navier.Analysis.EnergyNormBridge`,
`Analysis/PeriodicConstructedBreakdown → import Navier.Analysis.ViscosityEndpoints`,
`Analysis/ContinuousLeiLinODEDominationSupply → import Navier.Analysis.ContinuousLeiLinSelfMap`.

So the sweep moved navier from *"152 of 298 voids are cheap"* to *"20 of 164 are cheap"*: the
remaining 126 need a contract decision (the `check_construction_drift.py` pin policy or an
audit-manifest format), not more line cuts. 115 of the 146 carried-over survivors
(79%; 133 of the 164 classes in the freshly-computed basis, 81%) still contain `Navier.lean`
— root-star is this repo's permanent topology as long as the audit ratchet requires the full
listing, and that is the correct trade for a repo whose whole `AxiomAudit`/`AuditAllAxioms`
pipeline reads the closure.

## Debt backlog (predicted kills, not applied in this commit)

The 14 voids the set-cover left beyond the 40-file cap, from 13 further source files, one
sweep each — all `chain-closure`, same mechanic as F1–F10 (they are part of the 20 ordinary
survivors counted above):
`Navier/Analysis/BKMEnvBoundedSchedule.lean`,
`Navier/Analysis/BiotSavartKernel.lean`,
`Navier/Analysis/CompactSupportTimeDependentObstruction.lean`,
`Navier/Analysis/ContinuousLeiLinActualMixedJoint.lean`,
`Navier/Analysis/ContinuousLeiLinODEDominationSupply.lean`,
`Navier/Analysis/ContinuousLeiLinPhysicalODEDomination.lean`,
`Navier/Analysis/FourierBridge.lean`,
`Navier/Analysis/GB_CurlNoncommuteFirstMode.lean` (+5 more in
`Navier/Analysis/`, `Navier/Breakdown/`, `Navier/Routes/`).

Beyond that, the estate-size prize is **not** more leaf cuts: 124 of the 298 voids
live or die on the two contracts in K1/K2. Moving them means either (a) teaching
`check_construction_drift.py` to allow a *declared* import-adaptation list per
vendored file, which is an upstream-pin question, or (b) splitting `AxiomAudit.lean`
into an audited-cone manifest that the closure ratchet reads, instead of 90 literal
`import` lines. Both are design changes owned by navier, not by this sweep.

## Verification

- **Second implementation of the homology itself.** The baseline was re-derived from
  `navier-base.json`'s own edge list in an independent GF(2) chain-complex computation
  (bitset Gaussian elimination on `d1`, `d2`, `d3` of the flag 2-complex, tetrahedra
  enumerated as `K4`s): `V=1102`, `E=3146`, triangles 1535, **b0=1, b1=808, b2=298** —
  identical to `holedump`'s reported `H0=Z^1 H1=Z^808 H2=Z^298` and to its 298 listed void
  witnesses. The **same check was run against `navier-after.json`** and again matched line for
  line: `V=1102`, `E=3084`, tris 1334, `b0=1, b1=813, b2=164`, 164 listed voids. Neither the
  headline nor the result is a single-instrument claim.
- joint re-verification (not per-edge): after applying all 62 deletions, every
  deleted target is still reachable from its source in the final graph — 0
  interaction failures. A per-edge predicate alone is unsound here, because two
  selected deletions could share the alternate path.
- Re-checked over **visible** imports only: transitive name visibility fails if a witness
  path crosses a hidden hop (`import -` / `private import`), so the reachability test was
  re-run on the subgraph excluding such lines — 0 of the 62 edges depends on one. Direct
  measurement: this tree contains **no** hidden import line and **no** `public import` /
  `import +` line at all (the two `grep` hits for `^import -` are prose inside doc
  comments: `ContinuousLeiLinODEDominationSupply.lean:123`,
  `WholeSpaceCarrierReconstruction.lean:255`), so the `PUBLIC` exclusion was vacuous for
  navier and every kept umbrella line is a `UMBRELLA` tag.
- `python3 tools/module-closure-check.py --verbose` run on the filled tree **and**, by
  stashing the same working tree, on its base — at the dump base (`modules: 1100`,
  `reachable … 1352`) and again on the final rebased tree `39c6008` (`modules: 1101`,
  `reachable … 1353`, the extra module being PR #14's `UnifiedDimCriticalityBridge`):
  **both sides exit 0 with 0 orphans and 0 dangling, identically**. (The reachable count
  includes every name the closure enqueues, external ones included.) Nothing entered or left
  the audit closure.
- The repository's own graph instrument, run at base and after by stashing the same
  working tree (`scripts/proof_graph.py --root . --dirs Navier --crown
  Navier.Breakdown.ConstructedBreakdown --crown
  Navier.Breakdown.DeadlineParameterizedWholeSpaceBreakdown --crown
  Navier.Analysis.PeriodicConstructedBreakdown --umbrella Main`): edges **3,143 → 3,081**
  (exactly −62), modules 1,100 → 1,100, **cycles 0 → 0** (DAG preserved),
  longest chain `max_depth_edges` **78 → 78**, crown import closures
  **616 / 614 / 538 unchanged**, crown-consumed modules 622 → 622, `Main` umbrella
  closure 1,100 with **0 coverage holes both before and after**. Nothing about
  reachability, depth or crown consumption moved — the deletions removed load lines and
  nothing else.
- `docs/OPEN_FRONTIER_MAP.md` §"Structural certification" pins 1,076 modules / 3,018
  import edges / longest path 77 / closures 616-538-613, measured 2026-11-22 at trunk
  `ec9b6fe`. It is a dated lane receipt, not a live assertion — no test in `tests/` or
  `scripts/` reads those numbers — and the tree has since grown to 1,100 modules
  independently of this commit. It is left as written rather than retro-edited; the
  post-fill numbers above are the current ones.
- `make test` history on this lane, stated per tree because `main` moved underneath it:
  - at the dump base `a325d5ae64ce`: 212 tests, **2 failures** — `test_battery_schedule`
    flagging `solver/interval_cert/test_ns_interval_cert.py`, and
    `test_navier_worldsense_receipt_1126`'s `_DOMAIN_MARKERS` drift.
  - after rebasing onto `7fb9e7c35420`: the first failure was gone (7/7 OK on that file alone).
  - at `d62c3c475d78` (PR #23, current at the time of the fills): 2 failures again — the
    ratchet now flagged `solver/interval_cert/ab15/tests/test_ab15_synthetic.py`, and
    `_DOMAIN_MARKERS` drift persisted (cured by PR #11, merged `786fb89` 06:15:18Z).
  - **on the final rebased tree `39c6008`: `tests` root 212 tests **OK** (1 skipped) in 75.6s,
    `scripts` root 8 tests OK, and both formerly failing tests pass individually
    (7/7 and 1/1).** The remaining non-zero exit comes from the third scheduled root
    `solver/interval_cert/ab15/tests`, which imports `flint`
    (`arbcore.py:19 from flint import arb, fmpq, ctx`) and errors on this laptop because
    `python-flint` is not installed here. PR #27 (`39c6008`) added `python-flint` to the CI pip
    line for exactly this reason, so the gate is expected green in CI; this lane did not install
    a package into the shared interpreter to prove it locally. No test pins navier import counts,
    so no pinned number was updated by this commit.
- Post-rebase re-verification (the lane rebased twice more while the build ran; `main` gained
  PR #14's `Navier/Analysis/UnifiedDimCriticalityBridge.lean` + one `Navier.lean` line and
  PR #27's CI fix): none of the 41 touched files overlaps any of it; the joint redundancy test
  re-run on the rebased graph gives **0 failures**; `tools/module-closure-check.py` exits 0 with
  **0 new orphans**; and the same chain-complex implementation on the rebased tree gives
  `V=1103, E=3094, tris=1342, b1=814, H2=164` — **the void count is unchanged by the rebase**.
  and, most usefully, **both sides were re-measured on the same final base**: at `39c6008` with
  the fills reverted, `V=1103 E=3156 tris=1543 rank_d2=1245 → H2=298, b1=809`; with the fills,
  `V=1103 E=3094 tris=1342 rank_d2=1178 → H2=164, b1=814`. Edges fall by exactly 62 and voids by
  exactly 134 on one identical tree, which is the cleanest statement of this commit's effect and
  does not depend on the dump's older base at all. The witness-by-witness survivor
  classification was re-run there too: the same 146 survivors in the same 96 / 30 / 20 split and
  the same 20-line / 19-file follow-up cover
  (new edges only ever add reachability, which is why a fill cannot be invalidated by an
  upstream addition, only by an upstream deletion).
- Studio batched build of the 41 touched modules, two submissions against these exact bytes:
  - **run 1** (submitted before the seat-driver fix in `~/.claude` 7e42eb30, so it carries the old
    emitter): `compiler_ran=true`, **30 of 41 modules `built`, 11 `not_built`, 0 module errors**,
    cut by a builder cap — `rc 143`, `class refused:builder`, `why lean_failed`,
    `wall_s 7595.7`, checkpoint `86cb9057dccf` on parent `7fb9e7c35420`, 41 paths +0/−62. Its
    773 streamed `depends on axioms` rows were **not** used as the commit's census, both because
    the run never reached its structured verdict (`axioms: []`) and because private rows came out
    mangled as `_private.<Module>.<idx>.<name>`.
    Operational note for the other lanes: `lake` does not stream — in run 1's log the first
    `Built …` line appears only at log line 124, after 56 heartbeat lines (≈28 minutes of the
    126-minute run). A quiet `[ssc] heartbeat` tail therefore means *compiling*, not stalled.
  - **run 2** (same 41 modules, fixed emitter, rebased onto `39c6008`, checkpoint `8cd0f61dfac0`):
    BUILD2-PENDING. Resumption command if a later lane has to repeat it:
    ```
    python3 ~/.claude/scripts/studio-seat-compile.py \
      --seat ~/seats/1213/HOLECLOSE-1213@navier --lane navier-HOLECLOSE-1213 \
      --modules "$(tr '\n' ' ' < ~/.claude/campaigns/1213/artifacts/HOLECLOSE/lane-scripts-navier-tauceti/navier-modules.txt)" \
      --checkpoint --host studio --receipt-dir /tmp/hc-navier/receipts2
    ```
    The 41 module names are archived beside this ledger at
    `~/.claude/campaigns/1213/artifacts/HOLECLOSE/lane-scripts-navier-tauceti/navier-modules.txt`,
    together with the verification scripts that produced every number above.
- re-measurement: `holedump <seat> navier-after.json` → `H0=Z^1 H1=Z^813 H2=Z^164`, voids
  164; `holedump postcheck navier-base.json <seat> navier-post.json` →
  `b1=813 b2=164`, baseline witnesses **destroyed 152 / alive 146**, H1 generators
  **surviving 807 / broken 1**. Artifacts:
  `~/.claude/campaigns/1213/artifacts/HOLECLOSE/navier-after.json`, `navier-post.json`.
- This lane's own computations are archived for re-measurement at
  `~/.claude/campaigns/1213/artifacts/HOLECLOSE/navier-selfgraph.txt`, and the code that
  produced it is archived beside it in
  `~/.claude/campaigns/1213/artifacts/HOLECLOSE/lane-scripts-navier-tauceti/` (`analyze.py`
  = joint re-verification + set cover, `betti.py` = independent homology of a dump,
  `selfgraph.py` = base/after chain complex from the seat, `nav-survivors.py` =
  witness-by-witness survivor classification, `cluster.py`/`assign.py` = cluster
  bookkeeping; stdlib only, `python3 -I <script>`).
