# Navier: forced whole-space alternative C (`wholeSpaceBreakdown`) and forced periodic alternative D (`periodicBreakdown`) are proved

For every positive viscosity, a smooth force can prevent a global classical
three-dimensional Navier–Stokes solution. We formalized both forced cases:
whole space (C) and periodic space (D).

The Clay Millennium problem asks for unforced (zero-force) global existence
and smoothness for arbitrary admissible data: `WholeSpaceGlobalRegularity` (A)
and `PeriodicGlobalRegularity` (B). The checked source does not establish
these endpoints. The required arbitrary-data, horizon-independent critical
bound is not established by the periodic small-data result or the
conditional continuation criteria.

**For the humans.** Follow the shrinking flow, the smooth force and the energy
bound in the [interactive Navier Echo](https://awkronos.com/echoes/navier),
or read the [mathematical result map](docs/RESULT_MAP.md).

**For the robots.** Read [formalization.yaml](formalization.yaml) for exact
declarations, status, premises, source paths and dated evidence. It lists
6 `THEOREM`, 4 `OPEN`, 5 `CONDITIONAL_THEOREM`, 15 rows total. The
[scope test](scripts/test_readme_scope_truth.py) checks that the public
summaries match the manifest; it does not run Lean.

The analytical construction is OpenAI's. Awkronos adapts it into its native
PDE carrier and develops the periodic construction, comparison theorems and
spectral fluid solvers. See the [position](docs/POSITION.md) and
[upstream provenance](docs/OPENAI_CONSTRUCTION_PROVENANCE.md).

## The problem

Fefferman's official problem statement names four alternatives. This
repository formalizes each of them in [`Navier/Problem.lean`](Navier/Problem.lean)
and [`Navier/OfficialProblem.lean`](Navier/OfficialProblem.lean), and claims
exactly the two on the forced side.

| Alternative | Question | Lean surface | This repository |
| --- | --- | --- | --- |
| A, unforced whole space | Does every admissible datum produce a global smooth bounded-energy solution at zero force? | `ProblemStatements.WholeSpaceGlobalRegularity` | **Required:** arbitrary-data critical control; not established by checked source. |
| B, unforced periodic | Same, on the unit torus with periodic pressure | `ProblemStatements.PeriodicGlobalRegularity` | **Required:** arbitrary-data, horizon-independent critical bound; small-data lattice case proved. |
| C, forced whole space | Can admissible data and a smooth rapidly decaying force prevent every global classical solution? | `ProblemStatements.WholeSpaceBreakdown` | **proved**, inhabited by `wholeSpaceBreakdown` |
| D, forced periodic | Can smooth periodic forcing prevent every global smooth periodic solution? | `ProblemStatements.PeriodicBreakdown` | **proved**, inhabited by `periodicBreakdown` |

The logical shape is two different paths:

```text
FORCED CONSTRUCTION (proved: whole-space alternative C)
selected compact (u, p, f)
  -> smooth, rapidly decaying force
  -> classical solution on 0 <= t < 1 with uniformly bounded energy
  -> uniqueness among smooth finite-energy competitors on every closed slab before t = 1
  -> unbounded speed as t approaches 1
  -> no same-force continuation that is smooth before t = 1, continuous through it,
     and finite-energy on every closed pre-singular slab

UNFORCED REGULARITY (Clay Millennium targets A and B)
every admissible u0, with f = 0
  -> local classical solution                                  [native input required]
  -> continuation controlled by one critical quantity           [native input required]
  -> a uniform bound for that quantity, for arbitrary large data    [missing]
  -> global smooth bounded-energy solution
```

The forced and unforced statements quantify over different forces. The
constructed velocity is smooth before its singular time; the force is smooth
through it. Comparison excludes a classical continuation even when each
closed pre-singular slab has its own finite energy bound. It does not assert
uniqueness of a weak continuation after the singular time.

## What Awkronos proves

The checked theorem
[`Navier.Breakdown.ConstructedBreakdown.wholeSpaceBreakdown`](Navier/Breakdown/ConstructedBreakdown.lean)
inhabits the repository's original whole-space alternative C: for every
positive viscosity, there are admissible initial data and a smooth rapidly
decaying force for which no global smooth bounded-energy classical solution
exists. The proof supplies the constructed candidate and derives comparison
with every hypothetical global competitor.

The native periodic alternative D is inhabited by
[`PeriodicConstructedBreakdown.periodicBreakdown`](Navier/Analysis/PeriodicConstructedBreakdown.lean):
for every positive viscosity, the selected periodic construction supplies
admissible forcing excluding every global smooth periodic velocity-pressure
pair.

The provenance boundary is explicit. The analytical construction is OpenAI's:
the adapted modules under `Navier/Construction` come from
[`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler)
at pinned revision `8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538` (Apache-2.0;
per-file upstream notices preserved), released with the paper *Finite time
blowup for Navier–Stokes*
([cdn.openai.com](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf)).
The [native source adaptation](docs/OPENAI_CONSTRUCTION_PROVENANCE.md) pins
that revision and compiles on the toolchain this repository pins today
(`v4.36.0-rc2` in `lean-toolchain`, Mathlib at
`1b1ccf4b088b32fa3f23f2de1127433254a81e1e`); there is no OpenAI Lake
dependency. Awkronos contributes the transport into the original native PDE
carrier, the additional force-derivative comparisons, the solver work, and
the interactive explanation. Raw compiler receipts are retained locally under
`reports/receipts/` and are excluded from Git history; the proof sources
remain reproducible, and the manifest records which rows carry them.

The periodic program has checked native Fourier initialization and exact
initial reconstruction, a correctly normalized local physical trajectory with
pointwise Fourier balance, classical velocity uniqueness, energy and
enstrophy identities, and local smoothing estimates. It does not carry the
arbitrary-data, horizon-independent critical bound needed for B. The [result
map](docs/RESULT_MAP.md) records that boundary.

## Required estimates and constructions

- `ProblemStatements.WholeSpaceGlobalRegularity` (A): construct local
  existence, normalized continuation and arbitrary-large-data critical
  control in one faithful whole-space consumer.
- `ProblemStatements.PeriodicGlobalRegularity` (B): supply a
  horizon-independent critical bound for arbitrary data; the small-data
  lattice construction does not supply that bound.
- `open_bkm_vorticity_integral_divergence_residual`: supply the scalar
  vorticity-rate estimate `VorticityRateBound` for the selected forced
  profile. The implication from this estimate to the divergence corollary
  is proved; the estimate itself is not established by that implication.
- `open_mild_assembly_leaves_instantiation`: construct a common
  almost-everywhere-in-time linked `X¹` section with pointwise `X⁻¹`
  compatibility. The universal every-time box leaf is refuted by
  [the cascade counterexample](Navier/Analysis/MildTimeLeafX1CascadeFalsification.lean),
  `not_mildTimeLeaf_hmX1_everyTime`, at `ν=T=1` and zero initial datum.
  Its companion `mildTimeLeaf_hmX1Time_obstruction` refutes the existing
  section constructor premise. This is a counterexample to the auxiliary
  completed-box assertion, not to a Navier–Stokes solution or to A/B.

The forced C and D endpoints do not depend on these residual constructions.
The [claim manifest](formalization.yaml) retains the machine status of each
row and names the explicit premises of the conditional theorems. The
[obligation map](docs/OPEN_FRONTIER_MAP.md) gives the precise source inputs.

## Evidence discipline

Solver output is numerical evidence, not proof. The numerical tools include a
finite analytic-axis stage of the construction and a separate periodic
spectral solver; their computed fields and residuals quantify a truncated
model. See the [computed construction method](docs/COMPUTED_AXIS_CONSTRUCTION.md).

Two standing instruments keep claims inside their scope. The [barrier and
kill matrix](docs/BARRIERS.md) is the test list that prevents a conditional,
weak, numerical, or altered-model result from being promoted past its scope;
it is current method, not history. The [falsification
ledger](docs/FALSIFICATION_LEDGER.md) is the append-only record of killed
claim classes with their repair conditions; every entry names the witness
that refuted the claim. The text-as-proof barrier binds this page itself:
every status claim must stay tied to a compiler receipt at a named revision,
and a source grep or a prose line is never closure evidence.

## Related mathematical work

The analytical construction adapted here is credited to OpenAI in the
[provenance note](docs/OPENAI_CONSTRUCTION_PROVENANCE.md). The independent
Alpöge–Buckmaster paper of 20 November 2026 follows a different construction.
The repository's dated 12 December 2026 source audit, including its exact
revision, conditional statements and outstanding verification, is retained in
[the position statement](docs/POSITION.md). That historical audit is not a
current verification of their package or evidence for this repository's
theorems.

## Status summary

| Object | Status claimed by this repository | Manifest row and evidence |
| --- | --- | --- |
| Forced whole-space alternative C, `Navier.Breakdown.ConstructedBreakdown.wholeSpaceBreakdown` | **proved** | `crown_C_whole_space_forced`, status `THEOREM`, transitive axioms `propext`, `Classical.choice`, `Quot.sound` |
| Forced periodic alternative D, `Navier.Analysis.PeriodicConstructedBreakdown.periodicBreakdown` | **proved** | `crown_D_periodic_forced`, status `THEOREM` |
| Clay unforced three-dimensional Navier–Stokes Millennium problem: alternatives A (`ProblemStatements.WholeSpaceGlobalRegularity`) and B (`ProblemStatements.PeriodicGlobalRegularity`) at zero force | **Not established by the checked source**; requires arbitrary-data critical control | `open_A_whole_space_unforced`, `open_B_periodic_unforced`, status `OPEN` |

Manifest counts recomputed from [`formalization.yaml`](formalization.yaml) at
this head: 6 `THEOREM`, 4 `OPEN`, 5 `CONDITIONAL_THEOREM`, 15 rows total. The
structure behind those numbers is validated by

```bash
python3 scripts/check_formalization.py --check --manifest formalization.yaml --root .
```

and the claim-to-declaration mapping by [`scripts/test_readme_scope_truth.py`](scripts/test_readme_scope_truth.py),
which recomputes the counts and fails if this page stops naming forced
whole-space alternative C (`wholeSpaceBreakdown`) or forced periodic alternative D
(`periodicBreakdown`), stops
stating that the unforced Clay Millennium endpoints are not established by the checked source, or
drifts from the manifest. The `OPEN` rows are the two unforced Millennium
alternatives A and B, the vorticity-rate residual inside the forced
construction (`open_bkm_vorticity_integral_divergence_residual`), and the
mild-assembly replacement time section (`open_mild_assembly_leaves_instantiation`).
The first two are the Clay endpoint targets; the auxiliary rows retain their
individual mathematical scopes.

## How to cite

If you use this repository, cite it as the project below; if you use a
specific result, cite that result's entry in
[docs/CITATIONS.md](docs/CITATIONS.md), which carries the exact Lean
declaration name, its quantifiers, and what it does and does not claim.
`CITATION.cff` is the machine-readable form of the project citation.

```bibtex
@software{navier2026,
  title  = {Navier: Lean formalization of forced Navier-Stokes breakdown,
            unforced regularity frontiers, and a Rust spectral fluid solver},
  author = {Jacoby, Tim and Awkronos},
  year   = {2026},
  license = {MIT AND Apache-2.0},
  url    = {https://github.com/awkronos/navier}
}
```

**Prior work, by identifier.** The full bibliography with DOIs and URLs is
[`references/manifest.json`](references/manifest.json) (17 sources). The
load-bearing ones: Fefferman, *Existence and Smoothness of the Navier-Stokes
Equation* (2000,
[Clay](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf))
for alternatives A–D; Leray (1934, [doi:10.1007/BF02547354](https://doi.org/10.1007/BF02547354))
for the weak-solution boundary; Tao (2016, [doi:10.1090/jams/838](https://doi.org/10.1090/jams/838))
for the averaged-equation barrier that gates every positive route here;
Buckmaster–Vicol (2019, [doi:10.4007/annals.2019.189.1.3](https://doi.org/10.4007/annals.2019.189.1.3))
and Albritton–Brué–Colombo (2022, [doi:10.4007/annals.2022.196.1.3](https://doi.org/10.4007/annals.2022.196.1.3))
for non-uniqueness context. The hydrodynamic-comparison notes cite
Carles–Danchin–Saut (2012, [arXiv:1111.4670](https://arxiv.org/abs/1111.4670)),
Wallström (1994, [doi:10.1103/PhysRevA.49.1613](https://doi.org/10.1103/PhysRevA.49.1613)),
Meng–Yang (2024, [doi:10.1103/PhysRevResearch.6.043130](https://doi.org/10.1103/PhysRevResearch.6.043130)),
Khesin–Misiołek–Modin ([arXiv:1711.00321](https://arxiv.org/abs/1711.00321)),
and Ding–Chung–Illingworth ([doi:10.1017/jfm.2024.1193](https://doi.org/10.1017/jfm.2024.1193)).
`docs/CITATIONS.md` marks where the repository does not state titles or full
author lists. Entry ids follow the carrier's lowercase `citation_id` pattern
(`doi:10.1103/physreva.49.1613`, `arxiv:1711.00321`); each entry's
`stable_link` keeps the publisher's own capitalisation, so no identifier is
rewritten to satisfy the pattern.

**Toolchain.** Lean `leanprover/lean4:v4.36.0-rc2` with Mathlib at
`1b1ccf4b088b32fa3f23f2de1127433254a81e1e` (both pinned in `lean-toolchain`
and `lake-manifest.json`); cite those pins, not a moving branch.

## Mathematics

| Entry point | Content |
| --- | --- |
| [POSITION.md](docs/POSITION.md) | The full position statement: claims, scope, standing barriers, falsifiers |
| [Problem.lean](Navier/Problem.lean), [OfficialProblem.lean](Navier/OfficialProblem.lean) | Exact PDE, data, smoothness, energy, and alternative statements |
| [ConstructedBreakdown.lean](Navier/Breakdown/ConstructedBreakdown.lean) | Constructed C endpoint and bounds for successive coordinate partials |
| [ConstructedFiniteTimeObstruction.lean](Navier/Analysis/ConstructedFiniteTimeObstruction.lean) | One selected witness carrying finite energy, slab uniqueness, compact support, and terminal nonextension |
| [EuclideanPDETransport.lean](Navier/Analysis/EuclideanPDETransport.lean) | Coordinate isometry, derivatives, energy, and force transport |
| [R3FiniteEnergyComparison.lean](Navier/Construction/R3FiniteEnergyComparison.lean) | Comparison on every pre-singular time interval |
| [ForceRecursivePartials.lean](Navier/Analysis/ForceRecursivePartials.lean) | Actual successive differentiation versus multilinear jets, including the initial boundary |
| [ForceCoordinateEquivalence.lean](Navier/Analysis/ForceCoordinateEquivalence.lean) | Exact equivalence between the force predicate and decay of every genuine ordered coordinate partial |
| [ConstructedForceExtension.lean](Navier/Analysis/ConstructedForceExtension.lean) | The selected force is globally smooth across time zero at every positive viscosity |
| [ConditionalAudit.lean](Navier/ConditionalAudit.lean) | Selected theorem types and raw transitive axioms |
| [Result and frontier map](docs/RESULT_MAP.md) | Authoritative claim-to-declaration map, trust evidence, and current status |
| [Native mathematics and solver guide](docs/NATIVE_BREAKDOWN_AND_SOLVER.md) | Detailed construction, useful conditional results, and numerical validation |
| [Documentation index](docs/README.md) | Current evidence, open obligations, interpretation notes, and historical records |

[Formalization conventions](docs/FORMALIZATION.md), the
[construction carrier review](docs/CONSTRUCTION_REVIEW.md), the
[open-obligation map](docs/OPEN_FRONTIER_MAP.md), and the
[falsification ledger](docs/FALSIFICATION_LEDGER.md) preserve the distinction
between completed endpoints, conditional estimates, and rejected approaches.
[CONTENT-STRATEGY.md](CONTENT-STRATEGY.md) maps this repository's two public
faces (the GitHub repo and the live companion), the link discipline for
`docs/`, and why the Polya relationship stays a Lean-identifier citation,
never a hyperlink.

Dated records live in [docs/history/](docs/history/): the prepublication
review, the residual ledger of the wave era, and the measurement snapshot
this page replaced. They are kept as evidence of how the program was run, and
they are not current claims.

## Reproduce the proof

With the pinned Lean toolchain and Mathlib cache installed as described in
[REPRODUCIBILITY.md](REPRODUCIBILITY.md):

```bash
python3 scripts/verify_construction.py
```

The verifier compiles the endpoint's local source dependencies in order and
prints its exact type and raw axiom closure. Receipts include source and
dependency fingerprints; source parsing determines build order, never proof
status. Existing `.olean` files alone are not evidence of a current source
check.

## Run the solver

[`solver/`](solver/README.md) contains the Rust crate and browser build. Its
Fourier method uses the rotational nonlinearity, Leray projection,
componentwise 2/3 dealiasing, and integrating-factor RK4. CPU/WASM and WebGPU
backends identify their precision and diagnostics explicitly.

```bash
cd solver
cargo test
cargo build --release --target wasm32-unknown-unknown
```

The Python adaptive solver remains canonical in the Reality development
workspace. [`scripts/build_solver_release.py`](scripts/build_solver_release.py)
exports a deterministic standalone bundle with provenance and tests, so a
release does not require access to that private workspace. The Rust crate is
self-contained and tested against independently generated Python fixtures.

The interactive companion is
[navier.awkronos.com](https://navier.awkronos.com/). It explains the
construction and runs the Rust solver; this repository supplies the exact
[results and open obligations](docs/RESULT_MAP.md),
[triad analysis](docs/TRIADS_AND_SYMMETRY.md), and
[reproducible experiments](solver/README.md).

The [Blender optical pipeline](tools/blender/README.md) imports the live
laboratory's computed particle paths into an editable Cycles scene. The
browser traces refracted light through local cylindrical approximations of
those same paths; the glass geometry is a visualization of the velocity
field.
