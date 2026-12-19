# AB-IMPROVE-1213 — search reformulation: lowest-dimensional witness parameterization and the one scaling regime

Analysis leg of lane AB-IMPROVE-1213 (companion to
`docs/ab-schema-field-graph-1213.md` and the two Lean modules
`Navier/Transfer/ABSchemaAnalysis.lean`, `Navier/Transfer/LinearCarrierObstruction.lean`).
All clause citations are to the read-only UNLICENSED clone
`reports/lane-work/AB-NONFORCED-1212/clone/lean` (`SD` =
`Breakdown/CertCell/StatementDefs.lean`); paper cites to `../paper-txt/full.txt`.
No package code copied; everything numeric re-derived from clause text.

## 1. The reduced continuous surface

`CoerciveNumbers N` is exactly **four reals** — `epsSup, epsGradSup, ratio,
globalError` (SD:6165–6169). The certificate cluster couples them to
`ExtendedCertificateData` (48 fields, `Breakdown/Cert/ExtendedStatement.lean:19–66`)
through exactly **two rank-1 combinations** plus one chain:

- `u = 1 + epsSup + epsGradSup/√(39/50)`  (weight and coercivity are pinned
  equalities: SD:4395–4396; `1/√(39/50) = √(50/39) = 1.13266…`)
- `R = ratio / (D.pieces 0).cμ`  (SD:6231, `IsWeightValues` forces
  `0 < cμ < 1` at SD:1697–1700)
- `e = globalError`, entering only twice (see §2 item 4).

So the five reals `N.epsSup, N.epsGradSup, N.ratio, (pieces 0).cμ` plus the
free certificate constants reduce, for the purposes of fields 4–7, to the
2-dimensional feasibility picture `(u, R)` against the certificate ceiling —
**the lowest-dimensional parameterization of the whole coupling cluster.**

Remaining continuous freedom (what a witness actually searches): per-cell
`CellBox ⟨r₁,r₂,z₁,z₂⟩` and harmonic Finsets (`resolved/tested/band`)
(SD:953–960); chart data `ShapeParams{chartLength L > 0 (SD:1997),
azimuthOrder κ, radialPhase ρf′,ρ²f″,ρ³f‴-bounded (SD:1985–1993),
origin{poly, edge ∈ (0,1], tail}}`; step profile `breaks, stepEdge ∈ (0,1)`;
k tangent `TimeFieldData` splines (`MvPolynomial (Fin 2) ℂ` pieces —
`FracCell/StatementDefs.lean:2522–2540`); `offset` 12 numeric fields
(SD:3140–3152); `shift` 4 reals (SD:6171–6175); `modelForm` 2 reals;
`adjointQuad` (bool k + reals k); `adjointDefect` 21 fields per j
(SD:2791–2812); certificate scalars `radius j, scale j, stiffRadius, gapSize,
defectBound q, supBound, sizeBound, coerciveL2/Pin/Total, …`.

Discrete: `k, nE, nM, rowCount, mesh.count, twist ∈ {1,2}` (SD:6128),
`adjointSet, fittedSet (= ∅ forced by adjoint_links.fitted_empty SD:3218)`,
degree Finsets. The brief's "κ = 19 symmetry parameters": κ is
`azimuthOrder` (SD:1084), **19 in their computed certificate**
(paper 6885, 6992; "nineteen spiral arms" 6917/6925); exponents are
`h₀ = 2, h = 1` (paper 6992–6996) realized as `KeyAmp.lowOrder/highOrder`
(SD:2092–2099); there is **no `ProfileData`/`ModelData` in the CertCell
variant** (`git grep ProfileData|ModelData -- lean/Breakdown/CertCell` → 0
hits; they exist only in the FracCell homonym) and **"DLAA" appears nowhere**
in the clone or paper text (both greps 0 hits) — the family is the B.1 affine
harmonic field, not a named DLAA object.

## 2. Sensitivity ranking — which fields constrain which parameters hardest

(1) **The parameter box `(radius j, scale j, stiffRadius, adjointSet)`** —
   constrained by **8 of 15 fields** (`enclosure_numbers, shift_numbers,
   offset_expansion, certificate, frozen_form, adjoint_quadratic,
   adjoint_defect, potential_entries` are all quantified `∀ q ∈ cert.params`,
   SD:6229–6241; `cert.params` itself is the box intersection
   `ExtendedStatement.lean:72–74`). `adjoint_inclusion` (SD:6152–6155) and
   `stiff_inclusion` (SD:6161) close the box **from the other side**, so the
   binding case is the box corner: smallest-margin inequality in the schema.
   `scale_ne_zero` (SD:6110) makes every `|scale j|·radius j` product a strict
   enclosure budget — the corner search must treat `radius` and `scale` as one
   product variable per j.

(2) **The transfer chain `(coerciveL2, coerciveTotal, rowBound, gapSize)`** —
   5 fields (coerciveL2_ge floor; `coerciveTotal_ge` SD:6119; `size` SD:6136;
   `small_first` SD:6138; `gap_sum` SD:6190–6192). This is the chain our Lean
   module `ABSchemaAnalysis.lean` (`ab_witness_feasibility_filter`) pins
   exactly: `coerciveL2 ≥ (50/3)·(1 + u−1)` with **elasticity 16.667 per unit
   epsSup, 18.878 per unit epsGradSup, 0.5 per unit R at the floor**
   (∂floor/∂R = 1/(2a·floor), a = 3/50); `rowBound ≥ √(400(1+2⁻¹⁸)/(3/50))
   ≈ 81.646` (paper `c₀ > 81.64`, 6873); `coercivePin ≥ √(50000/3) ≈ 129.099`
   (paper `c₂ > 129`, 6874).

(3) **`(epsSup, epsGradSup, ratio)`** — only 2 fields touch them
   (`enclosure_numbers` SD:2203–2208 as ceilings, `coerciveL2_ge` as cost),
   but they are the **unique conduit** from the weight family to the
   coercivity constants: three reals, one inequality, rank-2 image `(u,R)`.
   Search consequence: optimize the enclosure sums to their infimum, then
   `(u,R)` fully replaces the triple — a 2-parameter, not 3-parameter, probe.

(4) **`globalError e`** — 2 fields, tightest chain: `pair_surrogate`
   (`∑_K R.kappaCost K + ∑_K ePair K ≤ e`, SD:4383–4384) and `tree_rows`
   (`y·(globalLeaf)y ≤ globalForm`, SD:5886→5733–5736) where
   `globalForm = −(coercivity·multiplierWeight²/(4π) + e)·∑κ² − ∑ζ²/(4π·1000)`
   (SD:4218–4220). e is bought with the sum of **all per-cell `kappaCost`**
   and spent **linearly against the κ-block form**: minimize mesh count and
   per-cell surrogate sums jointly; every 4π/e·(coercivity·multiplierWeight²)
   of e shrinks admissible κ-energy by the same factor.

(5) **`D.cert.weight`** — 6 fields reference it (`small_*`, `nontrivial`,
   shift/frozen/adjoint denominators) but it is **pinned 39/50**: no freedom,
   only cost. All `√(1/w) = 1.13266` factors below are constants.

## 3. THE scaling regime (where a witness must live, if anywhere)

Chaining fields 5–7 at the published pinned constants
(`ABSchemaAnalysis.lean`, all four ceilings simultaneous, `q = 0 ∈ params`
always):

```
   supBound      < (5/293)·(1 − transferLoss)          ≈ 0.017065·(1−tl)
   sizeBound     < (1/130)·(1 − transferLoss)          ≈ 0.007692·(1−tl)
   defectBound q < 1/2000 = 5·10⁻⁴                     (for every q ∈ params)
   coerciveL2    ≥ (50/3)·(1 + epsSup + 1.13266·epsGradSup)
   rowBound      ≥ 81.646  ;  coercivePin ≥ 129.099    (free floors, see §4)
```

with `transferLoss = (coerciveL2 + rowBound)·gapSize ∈ [0,1)` (`tl → 0` is the
**most permissive** end). The eps budget inverts to the residual budget:
`coerciveL2 ≤ (1−tl)·sizeBound/defectBound` (from `size`), so a witness
choosing defect ceiling δ has eps tolerance

```
   epsSup + 1.13266·epsGradSup  ≤  (3/50)·(1−tl)·sizeBound/(δ) − 1
```

i.e. every ×2 in certified residual δ buys 8.3 extra eps-slack units — at the
filter floor δ = 5e-4 the tolerance is already ≈ +4.4 beyond the structural
minimum. **The regime is tight-residual / small-transfer-loss / low-eps**:
unit-normalized profiles must certify the NS-residual L² envelope below
~5·10⁻⁴ with `supBound`-controlled nonlinearity budget < 0.0171, near period
`S̄ ≈ 0.36` (paper 6897) with κ=19 spiral arms, and the localization scale
`L` of their torus corollary enters only as `period = S̄·L`.

**Mesh-resolution budget curve** (z8_jit `heat_trace_two_sided` batch, 2026-12-13,
12/12 grid cells enclosing the f64 oracle; tail fraction beyond K modes for
decay λ = a·t):

| λ \ K | 16 | 64 | 256 |
|---|---|---|---|
| 0.25 | 1.8e-2 | 1.1e-7 | 1.6e-28 |
| 0.5  | 3.4e-4 | 1.3e-14 | — |
| 1.0  | 1.1e-7 | 1.6e-28 | — |
| 2.0  | 1.3e-14 | — | — |

Rule of thumb `K ≥ ln(1/eps_budget)/λ`: with a `1e-4` epsSum target, λ ≥ 1
admits K = 16 harmonics, λ = 0.5 needs K ≥ 32, λ = 0.25 needs K ≥ 64 —
cell sizes `(r₂−r₁)` (entering λ via `Λr_j = j(j+1)(2/(r₂−r₁))²`, paper
5462–5463) and harmonic count are **one trade-off curve, not two** free
mesh parameters.

## 4. Candidate subfamilies ranked for PASS-margin potential

1. **`κ=19, h₀=2, h=1, twist ∈ {1,2}` computed family** (paper C.2,
   6985–7060) — the only family with any known numerical existence; their
   certificate re-check is exactly what our `fluid/ns-certcheck` node
   (24,576-row cap) does with our own rounded kernels. Rank 1.
2. **`twist=1` sub-branch** (no `(Q,½)` mirror-symmetry requirement,
   SD:6128) — one fewer discrete constraint on `symmetries`; use unless the
   profile itself is mirror-symmetric.
3. **axis-cell harmonics `ι₁=0`** (paper 5403–5407 ↔ `IsCellMesh.axis_resolved`
   SD:984) — fewer harmonics per cell → cheaper enclosure sups; margins on
   fields 3/4 relax by the harmonic count directly.
4. **`h=3` test variant** (paper 7005–7006) — search-state only.
5. **DEGENERATE branch to EXCLUDE**: any branch reaching
   `D.cert.weight ≤ 0` or `D.coercivity ≤ 0` makes `small_first` read `0 < 1`
   and both coercive floors collapse to `0 ≤ x` (Lean total-arithmetic
   degeneracy; field-graph doc D2) — "PASS" on such data is vacuous, and our
   filter theorems do not apply there. Reject any verifier config whose weight
   is not the pinned positive constant.

**Non-binding but load-bearing — the coercivePin nuance**: field 6
(`coercivePin_ge`) constrains **no computed quantity**: the `size` clause
multiplies `coercivePin` by `vecNorm(targetGap q)`, and `target_eq`
(SD:3050 = `ExtendedStatement.lean:84–85`'s second operand) forces that factor
to **0**, so no schema clause upper-bounds `coercivePin`; any witness sets it
to `130` (field-graph doc D1). It remains necessary **in the proof**
(`CoerciveStatement.lean:174` transfers `√(t/c) ≤ coercivePin` into the
coercive estimate) — the estate witness-search burden is therefore
`{fields} \ {coercivePin constraint as data-search}` with the single standing
choice `cert.coercivePin := 130`.

## 5. Handoff to CELLATTACK-1213

- Import: `Navier.Transfer.ABSchemaAnalysis.ab_witness_feasibility_filter`
  (once built) as a pre-pruner: run the cheap gates first —
  (i) `defectBound q < 1/2000` gate on existing interval residuals,
  (ii) box-corner `radius·scale` budget (§2.1),
  (iii) then full enclosure pointwise sups.
- Verification target (the real hypothesis, per field-graph doc): the ten
  bridge predicates `InstantiationHolds ∧ OffsetClauseHolds ∧
  GapTransferBridgeHolds ∧ FormShiftBridgeHolds ∧ FrozenFormBridgeHolds ∧
  AdjointQuadraticBridgeHolds ∧ AdjointDefectBridgeHolds ∧
  AdjointStructureHolds ∧ SmoothShiftPiecesHolds ∧ PotentialPieces` + the
  `IsExtendedCertificate` record slots (`CellLayerBreakdownCompose.lean:171,
  299`) — NOT the 15 monolithic fields; every interval computation should
  terminate at the slot it feeds.
- Carrier bridge status: **OBSTRUCTION FORMALIZED, generalized** — no
  invertible linear carrier `A : Space ≃ₗ[ℝ] Space` transports periodic-side
  breakdown data to any nonzero Schwartz whole-space datum
  (`Navier/Transfer/LinearCarrierObstruction.lean`), so a torus witness hits
  B directly and reaches A only via the growing-period localization limit
  (L → ∞, per their own `u_per = L·u(L²t, Lx)` direction being the one that
  works) — plan witness scoring so the SAME profile data serves both the
  torus-side (B) hit and the localization-family (A) hit; there is no
  change-of-variables shortcut between them.
