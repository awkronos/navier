# AB-IMPROVE-1213 — field graph of `CellSystemCondition` (Alpöge–Buckmaster schema)

Analysis leg of lane AB-IMPROVE-1213. Read-only static analysis of the public
package clone at `~/reports/lane-work/AB-NONFORCED-1212/clone/lean`
(commit `ad53419`, patched statements of 20 Nov 2026). No package code is
copied; only file:line references.

## Subject

`Breakdown.CertCell.CellLayerSystem.CellSystemCondition` — the 15-field bundle
whose satisfaction claims breakdown on ℝ³ and on the torus:

- live definition: `Breakdown/CertCell/StatementDefs.lean:6223`
- byte-equivalent flattened duplicate: `CellLayerChallenge.lean:7027` (its
  consumer theorems are `sorry` stubs; verdicts below concern the live
  `Breakdown/` tree reached via `Solution.lean:341–355`)
- the FracCell homonym `Breakdown/FracCell/StatementDefs.lean:4427` is a
  distinct 7-argument structure and is out of scope here.

## Chain topology

Both endpoints funnel through one bundle consumer:

```
CellSystemCondition (15 fields)
  └─ isExtendedCertificate_of_parts          CellLayerBreakdownCompose.lean:171
       ├─ layerJunctionFacts_of_parts         :compose 180
       ├─ admissible_of_parts                 :compose ~31/38 path
       ├─ coerciveClause_of_parts             → record slot `coercive` (:290)
       ├─ bridgeStanding_of_parts             :compose 226
       ├─ periodContinuous_of_parts           :compose 230
       ├─ multiplierContinuous_of_parts
       ├─ shiftValid_of_parts
       ├─ adjointPotentialFacts_of_parts      :compose 143–156
       └─ ten abstract `…Holds` parts (hI hO hG hF hM hQ hA hAS hSm hPN)
            composed in CellLayerBreakdownClosed.lean:42–58
  ├─ spaceBreakdown_of_cell_system_condition  → BreakdownOnSpace
  └─ torusBreakdown_of_cell_system_condition  CertTorus/CertificateCorollary.lean:10
       → isExtendedCertificate → extended_certificate_orbit_proved
       → FarField.breakdownOnTorus_of_weak → BreakdownOnTorus
```

`git grep -n 'variable.*CellSystemCondition'` = 0 hits: the bundle is never a
section variable; every field flow is a visible `h.<field>` projection or a
whole-bundle forward. The only destructuring is
`obtain ⟨F, S, Hs, hSR, -⟩ := h.cell.given_shape` (compose:186).

## Per-field consumption verdicts

| field | direct projections (Breakdown/CellReduction/CellLayerBreakdownCompose.lean unless noted) | chain consumer | verdict |
|---|---|---|---|
| cell | :19, :36, :184 | layerJunctionFacts_of_parts, coerciveClause_of_parts, hI/hAS slot (`h.cell.instance_entry.symmetries`, `h.cell.box_uniform.model_eq` :28/:50/:102/:288/:289) | CONSUMED-DIRECT |
| shape_valueSets | :19, :48, :183 | bridgeStanding_of_parts, periodContinuous_of_parts (:60), `hT.weight_pos/weight_const/period_pos` (:279) | CONSUMED-DIRECT |
| entry_conditions | :36 | coerciveClause_of_parts → `extendedCoerciveClause_closed` (CertCell/CellLayerClosed.lean:132) → `coercive` record slot | CONSUMED-DIRECT (single site) |
| enclosure_numbers | :31 | admissible_of_parts (`h.enclosure_numbers q hq` → `InstanceSplit.otherAdmissibleClauses_of_split`, InstanceClauseSplit.lean:28) → coerciveClause_of_parts | CONSUMED-DIRECT |
| coerciveL2_ge | :38 | coerciveClause_of_parts final args → `coercive` slot | CONSUMED-DIRECT |
| coercivePin_ge | :38 | same | CONSUMED-DIRECT |
| certificate | :36, :38, :182 | drives ~20 record slots (`radius_nonneg`, `defect_l2`/`adjoint_l2` :191–192, `scale_ne_zero` :184/:189/:195, `weight_le_weightMax`) | CONSUMED-DIRECT |
| instantiation | :91, :185, :190 | shiftValid_of_parts (`h.instantiation.1`), `instantiationBounded_with_givenHess`, hAS arg :193 | CONSUMED-DIRECT |
| offset_expansion | :59, :81, :190 | periodContinuous (`period_eq`), multiplierContinuous (`multiplier_eq`), `offsetExpansion_with_givenHess` | CONSUMED-DIRECT |
| shift_numbers | :92, :202, :207 | shiftValid_of_parts (`supNum/gradNum/piece_sup/piece_grad`), `gap_sum`/`shift_sum` | CONSUMED-DIRECT |
| frozen_form | :277 | record slot via hM: FrozenFormBridgeHolds; downstream `hd.frozen_form` (Cert/ExtendedFrozenBridge.lean:80) | CONSUMED-DIRECT |
| adjoint_quadratic | :278 | record slot via hQ; downstream `hd.adjoint_quadratic` (Cert/ExtendedAdjointEnclosure.lean:236) | CONSUMED-DIRECT |
| adjoint_links | :154, :193 | adjointPotentialFacts_of_parts (`fitted_empty`), hAS arg | CONSUMED-DIRECT |
| potential_entries | :146 | adjointPotentialFacts_of_parts (`params_valid/series_valid/pins_valid` :147–148, `centre_eq` :152, `pinField_eq/pins_eq` :156) | CONSUMED-DIRECT |
| adjoint_defect | :279 | record slot via hA; downstream `hd.adjoint_defect` (ExtendedAdjointEnclosure.lean:182, ExtendedAdjointPairing.lean:151) | CONSUMED-DIRECT |

Downstream survival past `IsExtendedCertificate` is verified in
`Breakdown/Cert/`: `hd.coercive` (ExtendedCoerciveDefs.lean:466,
ExtendedAtProfile.lean:304, ExtendedUnitWeight.lean:177,
CoerciveBordered.lean:391), `hd.frozen_form`, `hd.adjoint_quadratic`,
`hd.adjoint_defect`, `hd.period_continuous` (ExtendedHeldLimit.lean:79–84),
`hd.multiplier_continuous` (ExtendedMultiplierContinuity.lean:59), all reaching
`extended_certificate_orbit_proved ⟨k, _, hb⟩` (compose:301).

## Verdict

**No USELESS field at the syntactic level: 15/15 CONSUMED-DIRECT. No
inconsistency: the 15-field conjunction is satisfiable as stated — the
FALSIFIED-SCHEMA outcome is REFUTED.** What is established: two literal
duplicate clauses across fields (R1), one vacuous upper-bound slot in the pin
mechanism (D1), and degeneracy guards living outside `certificate` (D2) — all
source-verified below.

## Redundancy / consistency findings (leg B, source-verified)

Satisfiability: **no contradiction found anywhere** in the 15-field conjunction.
The FALSIFIED-SCHEMA (vacuous route) outcome is refuted as released; the route
is consistent, so the headline claim's *statement* stands. What survives for
the estate:

**R1 — literal duplicates (field i carries field j's clause verbatim):**
- `cell` ⟹ a clause of `certificate`: `IsRowInstance.rowBound_nonneg`
  (`StatementDefs.lean:1540`, reached by `cell.instance_entry.rows` at :1792)
  is the identical proposition as `CertificateClauses.rowBound_nonneg`
  (:6115) — same quantity `D.cert.rowBound`.
- `certificate` ⟹ a clause of `adjoint_defect`: `scale_ne_zero` "∀ j,
  d.scale j ≠ 0" (:6110) contains `AdjointDefectBounded.coordBound_stiff`'s
  conjunct "d.scale i ≠ 0" (:2862) restricted to `adjointSet`.
- Within-field: `coerciveL2_ge`/`coercivePin_ge` (:6231/:6233) imply
  `CertificateClauses.coerciveL2_nonneg/coercivePin_nonneg` (:6113–6114)
  because `Real.sqrt` is unconditionally ≥ 0 in Lean; the converse fails
  (certificate never mentions N, B, or D.coercivity).
- `cell.weightFn_eq` ("D.cert.weightFn = fun _ => 39/50", :4395) +
  `shape_valueSets.weight_const` (:2249) ⟹ `shape_valueSets.weight_pos`
  (:2248): one clause of field 2 is derivable from field 1 + field 2.

**D1 — vacuous upper-bound slot (pin mechanism degenerate at schema level):**
`instantiation` carries `IsProfileShapeEntry.target_eq` (:3050):
`D.cert.target q i = pinValue (D.cert.pin i) (fderiv ℝ (D.cert.profile q ·) ·)`
— literally the second operand of `ExtendedCertificateData.targetGap`
(`Breakdown/Cert/ExtendedStatement.lean:84–85`). Hence
`vecNorm (d.targetGap q) = 0` for all q, and the only clause anywhere that
bounds `cert.coercivePin` from above — `CertificateClauses.size` (:6137,
term `d.coercivePin * vecNorm (d.targetGap q)`) — is vacuous in that variable.
Consequence: `coercivePin_ge` pins only a LOWER bound 129.099… = √(1000/(3/50))
(:6233 with :4396–4397), and the certificate can always satisfy it by choosing
`cert.coercivePin := 130`: **no computed quantity is constrained by field 6**;
its downstream role (`coerciveClause_of_multiplierInequality`'s `hPin`,
`Breakdown/Cert/CoerciveStatement.lean:174`) transfers that free choice into
the estimate, where the pin term grows with it — the pin charge is controlled
only by the live `pinValue` norms, not by the schema's `size` clause.

**D2 — degeneracy guards are elsewhere:** if `D.cert.weight ≤ 0` or
`D.coercivity ≤ 0`, Lean total-arithmetic makes `certificate.small_first`
(:6138, reads `0 < 1`), `small_second/small_third`, `nontrivial` and both
coercive fields collapse to trivial truths; they are excluded only by `cell`
(pinned equalities 39/50, 3/50) and `shape_valueSets.weight_pos`. So
`certificate` alone does NOT certify nondegeneracy of its own denominators —
the schema must be read as a conjunction, a point worth stating publicly.

**Margin constants:** the CertCell system uses `400·(1+2⁻¹⁸)`
(`rowWeightMax_eq`, :4391), one-sided (:1516/:1541); the `501/500` family lives
only in the FracCell chain (`git grep -n 501 -- Breakdown/CertCell/
StatementDefs.lean` = 0 hits, rc 1). Patch-zero audit (|m|+½)² weight and the
zero-permitted `strainSlack`/`rowWeight` constants introduce no division by a
permitted-zero quantity.

**Not independently constraining on the witness:** `entry_conditions` (19
clauses, :5855–5889) mentions only Y.assembly/coupling/gauge objects —
independent of enclosure_numbers/potential_entries; `mu_ratio` (:2203) and
`ratio_nonneg` (:2206) are vacuous when mu-weights vanish; `defectSum` can go
negative because no clause bounds `coordBound i` off `adjointSet` while
`AdjointEntryLinks.fitted_empty` (:3218) makes the complement the whole set.

## Quantified feasibility chain (published pinned constants)

With weight = 39/50, coercivity = 3/50, pinWeight = 1000 fixed by `cell`
(:4395–4397) and `rowBound ≥ √(400(1+2⁻¹⁸)/(3/50)) ≈ 81.646` fixed by
`rowBound_ge` (:1543 with :4391; paper `c₀ > 81.64`, full.txt:6873), the
certificate cluster forces, in order (proved in-tree,
`Navier/Transfer/ABSchemaAnalysis.lean`):
`supBoundFactor(39/50) = 0.300173 > 3/10`; `coerciveL2 ≥ (50/3)·(1 + epsSup +
epsGradSup/√(39/50))` — structural floor 16.667 at eps = ratio = 0, eps
entering through the single collapsed scalar `u = 1 + epsSup +
1.13266·epsGradSup`; `small_first` ⟹ `supBound < (5/293)·(1−transferLoss)
≈ 0.017065·(1−tl)`; `small_second` (coefficient ≥ 50/39) ⟹ `sizeBound <
(1−tl)/130 ≈ 0.007692`; `size` ⟹ `defectBound(q) < 1/2000 = 5·10⁻⁴` for
every q ∈ params (q = 0 ∈ params: `radius_nonneg` + the params definition
`ExtendedStatement.lean:72–74`). The witness regime is therefore
**tight-residual**: certified NS-residual L² bounds must come in below
5·10⁻⁴ against unit-profile normalization, and eps/ratio margins enter only
through the rank-1 combination `u` and `R = ratio/cμ₀` — a 2-parameter (not
5-parameter) problem for this cluster, with floor elasticities 16.667 per unit
epsSup, 18.878 per unit epsGradSup, 0.5 per unit R.

## Remaining open question

**Compiled-environment test (definitive semantic minimality):** per-field
removal + rebuild of `CellLayerBreakdownCompose.lean` in a built environment
(`sorryAx`-stubbing one field's type and seeing whether the chain still
closes). Static text shows every field is projected, and leg B found the
implications R1/D1/D2, but only the compiled chain settles whether a given
projection carries proof weight or lands in a vacuous slot. Requires building
their 600k-line package — Studio queue, handoff candidate for CELLATTACK-1213.

## What this means for the frontier row

The published 15-field schema is *not* padded at the visible-chain level: a
stronger conditional theorem (fewer hypotheses) cannot be obtained by pruning
unused fields — only by proving implications among fields (leg B), or by the
`…Holds` reformulation: `of_parts` shows the *real* hypothesis is the
conjunction of the ten abstract bridge predicates
(InstantiationHolds ∧ OffsetClauseHolds ∧ GapTransferBridgeHolds ∧
FormShiftBridgeHolds ∧ FrozenFormBridgeHolds ∧ AdjointQuadraticBridgeHolds ∧
AdjointDefectBridgeHolds ∧ AdjointStructureHolds ∧ SmoothShiftPiecesHolds ∧
PotentialPieces) plus the record slots `IsExtendedCertificate` re-projects.
**Estate-position available today, independent of legs B/C:** any candidate
witness verification only needs to establish those ten predicates + the record
slots, not the 15-field bundle per se; the bundle is one proof route to them,
not the logical content of the theorem.
