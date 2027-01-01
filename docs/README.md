# Research documentation

**For the humans:** explore the [Navier Echo](https://awkronos.com/echoes/navier)
and the result map below. **For the robots:** consume the
[claim manifest](../formalization.yaml) for the exact declaration, status,
premises and dated evidence. Use the same mathematical sources for both
interfaces; numerical experiments and historical plans are separate.

## Current result and evidence

| Document | Purpose |
| --- | --- |
| [Result and frontier map](RESULT_MAP.md) | Authoritative claim-to-declaration map, exact premises, trust boundary, and current open/closed status |
| [Position statement](POSITION.md) | The standing Awkronos position: claims, non-claims, barriers, falsifiers, and relation to external formalizations |
| [Structured citations](CITATIONS.md) | Per-result citation entries (id, kind, authors, status, stable link, cites/cited-by), upstream attribution, the verification receipt for this file, and the typed-absence register for works repo prose cites without an identifier |
| [Native breakdown mathematics and adaptive simulation](NATIVE_BREAKDOWN_AND_SOLVER.md) | Detailed guide to the constructed forced endpoint, useful conditional results, and solver validation |
| [Breakdown, uniqueness, and concentration](DYNAMICS_AND_CONCENTRATION.md) | Focused account of the pre-singular flow, slab uniqueness, terminal obstruction, and concentration scales |
| [Exact constructed force and the regularity obstruction](EXACT_FORCE_AND_REGULARITY.md) | The selected force formula, properties proved for that same force, and the exact competing classes excluded |
| [Computed analytic-axis construction](COMPUTED_AXIS_CONSTRUCTION.md) | Equations, truncation, reconstruction, residuals, and the exact boundary between the executable axis stage and the completed Lean witness |
| [Construction carrier review](CONSTRUCTION_REVIEW.md) | Clause-by-clause comparison with the official whole-space alternative-C carrier |
| [OpenAI construction provenance](OPENAI_CONSTRUCTION_PROVENANCE.md) | Pinned upstream revision, adaptation boundary, licensing, and source verification |
| [Reproducibility](../REPRODUCIBILITY.md) | Pinned toolchain, focused compiler commands, receipt semantics, and solver checks |

The [prepublication review](history/PREPUBLICATION_REVIEW.md) is a dated release record.
It supplements the files above and does not define mathematical status.

## Open mathematical frontier

| Document | Purpose |
| --- | --- |
| [Mathematical dependencies](DECOMPOSITION.md) | Exact inputs needed by the checked consumer for unforced whole-space global regularity |
| [Mathematical obligation navigation](OPEN_FRONTIER_MAP.md) | Short map from each live surface to its nearest unresolved input |
| [Formalization and verification](FORMALIZATION.md) | Representation comparisons, trust rules, and acceptance criteria for new proofs |
| [Barrier and kill matrix](BARRIERS.md) | Tests that prevent conditional, weak, numerical, or altered-model results from being promoted past their scope |
| [Falsification ledger](FALSIFICATION_LEDGER.md) | Append-only record of rejected claim classes and their repair conditions |

## Adjacent interpretation

The [Madelung correspondence note](MADELUNG_CORRESPONDENCE.md) records the
precise scalar and spinor hydrodynamic correspondences and the obstructions to
turning the selected forced flow into a quantum-mechanical result.

The Rust crate contains two numerical instruments with different domains and
claims. The finite analytic-axis evaluator reconstructs one explicitly
computable stage of the forced construction; the Fourier solver advances
periodic benchmark flows. Neither is proof evidence. Their roles and measured
quantities are separated in the [solver guide](../solver/README.md).

## Historical research records

These files retain unique development evidence. Their dated status and route
labels are historical and are superseded by `RESULT_MAP.md` for current claims.

| Document | Snapshot |
| --- | --- |
| [Attack blueprint](ATTACK.md) | Original route architecture and proposed proof program |
| [Polya strategy map](POLYA_MAP.md) | Match between an earlier Polya catalogue snapshot and Navier proof shapes |
| [Residual ledger 2026-08-17](history/NAVIER-RESIDUALS-2026-08-17.md) | Dated sorry-count and wave reconciliation; its 2026-09-16 census note (zero sorries at `3ed567cd`) supersedes the earlier counts in the same file |
| [Measurement snapshot 2026-11-13](history/MEASUREMENT-2026-11-13.md) | Source census, sorry audit, carried axiom receipts, and the construction file-count erratum removed from the position README |

The [history index](history/README.md) lists what each snapshot freezes.

Deterministic numerical artifacts have their own scope note in
[`artifacts/README.md`](../artifacts/README.md). Raw compiler and axiom evidence
lives locally under `reports/receipts/`, which is excluded from Git and its
published history. Each directory binds a distinct verification snapshot.
The source modules and audit commands remain available for reproduction.

The [periodic classical uniqueness module](../Navier/Analysis/PeriodicClassicalUniqueness.lean)
proves velocity uniqueness for every positive viscosity under the native
periodic velocity/pressure contract. Alternative B existence is still open;
see its current compiler receipt (local report).
