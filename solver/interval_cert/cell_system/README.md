# cell_system — estate-side verifier for the fifteen-field cell-system condition

Lane CELLATTACK-1213 (2026-12-13). Independent re-implementation of the
numeric decision surface of the Alpöge–Buckmaster unforced route's
`CellSystemCondition` (15 explicit fields over 7 data families, their
`CellLayerChallenge.lean:7027` at `ad53419`). **Zero upstream proof code is
reproduced** — their repo carries no license; only the published
mathematical structure (field list, clause shapes, pinned constants
`coercivity = 3/50`, `pinWeight = 1000`, `weight = 39/50`,
`rowWeightMax = 400·(1+2⁻¹⁸)`, 19 symmetries) is re-derived here, estate-side
and in our own wire format.

Named consumers: our F-033 successor cell and every future external NS
claim — the first estate component that can independently verify ANY
released certificate (theirs at `3f7a335b…22c5` when published, or ours)
in one command.

## Use

```bash
# one-shot verification of a certificate JSON
../../.venv/bin/python -m cell_system path/to/cert.json          # rc: 0 PASS, 1 FAIL, 2 WIDE, 3 residues
.venv/bin/python -m pytest solver/interval_cert/cell_system -q  # 17-test battery
.venv/bin/python -m cell_system.attack_scalar --json chain.json # scalar coupling web + family Pareto
# batch intake: classify a DIRECTORY of candidate bundles in one command
# (NUMCLOSE-1213): per-field matrix CSV + per-clause ball-string detail,
# column vocabulary per the AB lane 45-slot appendix; reruns reproduce bit-identically
python -m cell_system --bundle CANDDIR --matrix matrix.csv --clauses clauses.csv --details RECEIPTDIR
```

## What the verifier is

* **128-bit Arb intervals** via python-flint (same precision class the
  authors state for their unreleased verifier). All decision inputs are
  parsed as EXACT rationals (decimal/rational strings; binary floats are
  accepted only as grid bytes, where they are exact binary rationals once
  decoded; float-valued bounds are refused by the loader).
* **Three-valued verdicts** PASS / FAIL / WIDE per clause, with a
  precision ladder 64/128/192/256 bits: the rung that resolves a clause
  is recorded as its explicit precision requirement; WIDE-to-256 names
  the enclosure-width wall.
* **Sound decision law** — measured python-flint 0.9.0 trap: `arb <= arb`
  compares MIDPOINTS, so overlapping balls can compare True; the verdicts
  here go through exact-rational comparison for exact balls and
  disjointness (`overlaps`) otherwise. Never the raw operator.
* **Grid clauses** use the certificate's own declared envelopes:
  `pointwise` E (stored bytes enclose f everywhere within E) and
  `quadrature` Q (grid sum ± Q encloses the period integral). The
  verifier checks the ALGEBRA; the enclosure claims are part of the
  bound data, pinned by the certificate hash.
  Norms are Euclidean for vectors and Frobenius for matrices. L² on the
  joint domain may use outward-rounded Z8 accumulation of exact binary64
  samples. The exact-rational path handles an unavailable kernel,
  non-finite output, or comparisons still inconclusive at 128 bits.
* **Spatial norm suprema** use the spatial volume of each cell and the
  worst sigma slab. The joint-domain quadrature radius cannot certify
  these suprema. Gradient bounds require separate matrix blocks
  `shift_centre_grad` and `shift_box_grad`. The model and adjoint spatial
  bounds require `model_grad_uniform_q`, `adjoint_uniform_q_<j>`, and
  `adjoint_quad_uniform_q_<j>`.
  These blocks declare a per-component envelope valid for every admissible
  parameter q. A single-parameter grid cannot supply that assertion.
  The box gradient envelope must also hold over the full parameter box.
  Strain and defect bounds require explicitly uniform blocks named
  `model_jacob_uniform_q`, `defect_uniform_q`, and `defect_rows_uniform_q`.
  A grid of the vector sum of actuators leaves the sum of their individual
  L² norms unresolved.

* **Hash binding**: the receipt's `certificate_sha256` is over the
  canonical certificate JSON excluding `binding`, so
  `binding.published_hash` pins the exact bytes a PASS refers to.

## Field map (15 fields, 7 data families)

| # | field | decidable here | structural residue |
| - | ----- | -------------- | ------------------ |
| 1 | cell | constant pins, κ-sum ≤ globalError, symmetry count | instance/tree/continuum conditions, mesh well-formedness |
| 2 | shape_valueSets | byte-identity links | spline value-set facts |
| 3 | entry_conditions | byte-identity links | R/T/Y entry coherence |
| 4 | enclosure_numbers | sup/sum/ratio clauses over grid blocks, freq bound, amp pairs | flip/axi symmetry equalities |
| 5 | coerciveL2_ge | full formula, closed form at pins: L2 ≥ 16.667 | — |
| 6 | coercivePin_ge | full formula: Pin ≥ sqrt(50000/3) = 129.0994 | — |
| 7 | certificate | all ~30 scalar clauses (transfer_lt, small_first/second/third, size, adjoint_inclusion, stiff_*…), integral legs from grids, frame inverse exact | weightFn invariance |
| 8 | instantiation | link residues | shape-family identities |
| 9 | offset_expansion | link residues | expansion identities |
| 10 | shift_numbers | sup/L2/L3 grid legs + gap_sum/shift_sum (published coeff shapes) | — |
| 11 | frozen_form | strain via exact Gershgorin λ_min lower, L³ gradient leg, sum_le | — |
| 12 | adjoint_quadratic | size L2/L3 legs, coeff_le | — |
| 13 | adjoint_links | link residues | adjoint-entry identities |
| 14 | potential_entries | number nonnegatives, theta leg, links | spline validity predicates |
| 15 | adjoint_defect | coord relations, full defectSum+pinCharge ≤ adjointDefect | remainder/free/pin integral legs (grid slots defined) |

Scope (F-012 law, verbatim in every receipt): a PASS is an interval
statement about the arithmetic and declared envelopes of the bytes in
hand — not a continuum residual bound, not Lean proof evidence.

## Files

| file | role |
| ---- | ---- |
| `ball.py` | exact-input Arb core, sound verdict law, precision ladder |
| `schema.py` | `awkronos.cell-certificate/v1` loader + refusals + sha256 |
| `integrals.py` | grid functionals: sup, L2/L3, Gershgorin, diff |
| `fields.py` | the fifteen field checkers, clause-level receipts |
| `verify.py` / `__main__.py` | one-command JSON verification + exit codes |
| `attack_scalar.py` | witness-attack harness: scalar coupling web + single-mode-shear Pareto |
| `attack_triad.py` | Taylor-Green/Dorrejee-Soward sweep: SKEW-ADJOINTNESS LAW <W,P[(W.grad)W]>=0 measured -4e-18 — flux cannot balance the Laplacian arm for ANY sigma-periodic L2 family; class inf K = sqrt(nu) = 1.0 = 38x ceiling; mints fail on defect_l2 alone at 61-201x; AB-IMPROVE rank-1 prepruner folded |
| `attack_beltrami.py` | Beltrami/ABC class sweep: scale-free exclusion (class-min K = 3.689 vs closure ceiling 0.0261, 141x), verifier mints at lattice m=1..3 all FAIL on the defect chain |
| `fixtures.py` | SYNTHETIC test certificates (algebraically consistent, not PDE data) |
| `test_cell_system.py` | battery: good path, planted FAILs (pin/L2/small_first/frame/nontrivial), WIDE boundary, hash shift, refusals |

## Beltrami/ABC class sweep (follow-up, 2026-12-13)

`attack_beltrami.py` — scale-free exclusion of the sigma-modulated
Beltrami/ABC class on the declared surrogate. The class's
defect-per-energy factor `K(kappa) = sqrt(Omega^2 + (nu*kappa^2 + c)^2)/kappa`
has infimum **3.689** over ALL kappa > 0 (its AM-GM optimum sits below the
lattice floor; the lattice fundamental mode gives K = 6.44). The
verifier's own chains (size >= L2*defect/(1-tl); nontrivial:
I >= 4 size^2/w) combine into a **closure ceiling K <= 0.02605**
(sqrt(w)(1-tl)/(2*L2min)) — a **factor-141 wall that no re-tuning of the
certificate's bounds can cross** (c = 1/2 favourable end; their -zeta leg
makes c >= 1 and the wall grows). Mints at lattice m = 1, 2, 3 run through
the full verifier: **FAIL**, measured defect 0.65 / 1.27 / 1.90 against
the 2.60e-3 budget (250x / 490x / 733x); the failing chain is
defect_l2 -> small_second/small_third -> stiff/adjoint_inclusion, while
nontrivial PASSES at the target energy (the wall is the defect arm, not
the energy arm). Envelope law: 4-point grids are band-limited-exact at
m=1 only; m>=2 mints use N = 4m grids with 1e-9/1e-12 envelopes.

## Attack status (2026-12-13)

No certificate bytes exist to verify yet (nothing published since
`ad53419`; priority-dispute context in `reports/receipts/2026-12-12-alpoge-buckmaster-recheck/`).
The witness-attack outcome is **(c) decidable residue** so far, with
numbers: at the published pins the fifteen fields force
`coerciveL2 ≥ 16.667`, `coercivePin ≥ 129.099`, `gapSize < 0.06`,
`sizeBound ≤ 0.0441`, `supBound < 0.0999`, and a witness profile must
carry energy `I ≥ 9.99e-3` while its similarity defect obeys
`defectMax ≤ 2.65e-3` and `targetGap ≤ 3.42e-4`. The single-mode shear
family on the periodic surrogate measures defect L2 ≥ 0.1 at that energy
(fundamental mode, ν=1) — a factor ~38 wall, growing as k²; any witness
must leave that class via advection–Laplacian cancellation
(Beltrami/Euler-stationary families), which is the armed next attack.
