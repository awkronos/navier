# Module import-closure census — 2026-12-08 (lane 0C-NAVIER-3-1209)

Re-run of the import-closure census on trunk
`dec08518ff89117120160b6a065e84f410c84dec` (origin/main at measurement time):

```
python3 tools/module-closure-check.py --verbose
```

Result: exit 0.

| leg | count |
|---|---|
| modules (`Navier/**/*.lean` + `Navier.lean` + `Main.lean`) | 1090 |
| reachable in-graph from `Navier.lean` | 1089 |
| reachable total (incl. external deps) | 1340 |
| intentional leaves (`Navier.AxiomAudit`, `Navier.ConditionalAudit`, `Main`) | 3 |
| orphans | 0 |
| dangling imports | 0 |

Machine-readable numbers: `census.json`.

The invariant stays pinned live by `tests/test_module_closure_gate.py`
(the repo gate must exit 0 and the eleven trunk orphans measured at
`ed32cd8` must stay reachable); this receipt is the dated snapshot of the
re-run, not a second pin. Prior wiring lane: 0C-NAVIER-1208
(`31fb060`, `ContinuousLeiLinSelfMapAudit`).
