# ab15 — standalone 15-field verifier for the Alpöge–Buckmaster certificate format

Lane AB-DATA-1213, 2026-12-13. Closes the external-data gap from OUR side:
any future release of the certificate behind hash
`3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5` — or our
own reconstructed data — verifies here in one command, estate-side.

## Provenance and licensing

Statements transcribed from `Breakdown.CellLayerSystem.CellSystemCondition`,
`lean/CellLayerChallenge.lean:7027-7046` of
`github.com/tristanbuckmaster/navier-stokes` at pinned revision
`ad53419de079eb8f95f60313473374624a348546`.
The upstream Git tree at that revision records
`lean/CellLayerChallenge.lean` as blob
`5d8b4e1cfebd780b2b196d33b11180c737a50f97`
(SHA-256 of raw file:
`1f62bd1c177a662a96f1a9c642d839c743f0082d58ab51ab0e13439b64244943`).
The `…f2031347…` spelling in the earlier AB15 notes does not resolve
upstream. The bytes at the corrected pin contain all 15 fields at the
cited lines. That repository is UNLICENSED
(default copyright reserves all rights): this package contains an extracted
SPECIFICATION only — field names, inequalities, formulas and file:line
anchors read from the published statements. No proof code, no Lean source,
no data from their tree is vendored. The numeric engine is our own:
`python-flint` (LGPL, used as a dependency only) at 128-bit `arb` balls —
the precision their paper names for the verifier they have not released.

## What the condition is

`CellSystemCondition` (15 fields over seven data families
D/X/R/T/Y/N/B) is the published cell-layer route to
`BreakdownOnSpace ∧ BreakdownOnTorus`. Field names and their statement
anchors (all CLC = CellLayerChallenge.lean at the pin):

| field | anchor |
|---|---|
| cell | `CellHypothesis` CLC:5182 |
| shape_valueSets | `ShapeValuesFacts` CLC:3050 |
| entry_conditions | `CellLayerEntryConditions` CLC:6657 |
| enclosure_numbers | `EnclosureAdmissibleClauses` CLC:2987 |
| coerciveL2_ge / coercivePin_ge | CLC:7034/7035 |
| certificate | `CertificateClauses` CLC:6911 |
| instantiation | `InstantiationBounded` CLC:3918 |
| offset_expansion | `IsOffsetExpansionEntry` CLC:3991 |
| shift_numbers | `ShiftNumbersBounded` CLC:6981 |
| frozen_form | `FrozenFormBounded` CLC:3724 |
| adjoint_quadratic | `AdjointQuadraticBounded` CLC:3745 |
| adjoint_links | `AdjointEntryLinks` CLC:4017 |
| potential_entries | `PotentialEntriesBounded` CLC:7007 |
| adjoint_defect | `AdjointDefectBounded` CLC:3663 |

Constants the package pins inside the hypothesis: w∗=39/50, coercivity=3/50,
pinWeight=1000, rowWeightMax=400(1+2⁻¹⁸), κ=azimuthOrder≥3 (CLC:5195-5202);
the paper fixes 50/3, 1000, 400(1+2⁻¹⁸), √(7/2), √(9/2) (B.21/B.22/B.4, p.69).

Leaf classes: **A** pure numeric (decided here), **B** pointwise function
bound, **C** integral/Lp bound (both via bundle `oracle` enclosures),
**D** structural identity (exact when rational data allow, else STRUCT).
A missing slot NEVER reads as true: it reports UNDECIDED naming the exact
quantity.

## One-command use

```bash
python3 -m pip install python-flint        # or the lane venv
cd ~/navier          # or this seat
python -m solver.interval_cert.ab15.run --paper-constants   # fixed-constants chain
python -m solver.interval_cert.ab15.run --selftest          # SYNTHETIC teeth tests
python -m solver.interval_cert.ab15.run --candidate         # our profile-family bundle
python -m solver.interval_cert.ab15.run --bundle THEIR.json # future release
```

`--out FILE` writes the full per-leaf JSON (status, balls, margins, widths).

## Results (2026-12-13 run, 128-bit)

* **Paper fixed-constants chain: all PASS.** c₁ ≥ 50/3 (exact), rowBound ≥
  √(50/3·400(1+2⁻¹⁸)) = 81.6498 > 81.64 (margin 9.8e-3), coercivePin ≥
  √(50000/3) = 129.0994 > 129 (9.9e-2), coerciveTotal > 98.3 (1.6e-2),
  supBound < 0.01695 (7.7e-6), sizeBound < 0.0075 (1.8e-5). Their published
  numeric self-claims are arithmetically valid.
* **Profile-family reconstruction (`profile.py`)**: κ=19 harmonic invariance
  exact; the C.1 radial phase f(t)=2π/S̄·log(1+t/rc²) satisfies
  IsRadialPhase.scaled_bounded with rc-independent enclosures (B₁=B₂=2c_f,
  B₃=4c_f class); (B.7)/(B.8) divergence-free verified as an EXACT rational
  polynomial identity; (7.8)-decay envelopes C₀,C₁,C₂ computed interval-wise.
* **Candidate attack (out of 168 leaves)**: 89 PASS, 34 STRUCT, 45 UNDECIDED
  — every undecided leaf names the certificate slot it needs (cells, tree,
  assembly, multiplier weights, far-field value sets). No falsification of
  the published route was found; the witness gap is the bundle data itself,
  not the analytic form. See `RUN-2026-12-13.md` and `out/`.
