# navier sorry census (source-level, lane RSI-PRESSURE-1207)

Date: 2026-12-07. Seat: `/Users/schizodactyl/seats/RSI-PRESSURE-1207/navier`
(branch `lane/RSI-PRESSURE-1207-NAVIER`, base `bc242e4` = `origin/main`).

## Method and result

- `git grep -c "sorry" -- '*.lean'` over the whole tracked library: **121 token
  hits**, all inside doc comments / prose (each carries `no sorry`, `certified`,
  or a historical note naming the closed placeholder).
- Real-proof patterns (`^  sorry$`, `by sorry`, `:= sorry`, `sorryAx` as a
  term): **zero hits**.
- `admit$` matches: prose lines only (`BKMLogBootstrap.lean:1046`, doc text).

So at source level the library has **no open sorry to close**.

## Final compiler verdict (measured, 2026-12-07)

- `lake build Navier` through `fleet-compile-gate.py --host mini` on a
  dedicated tree `/Users/timothyjacoby/warm/rsi-pressure-1207-navier`
  (canonical tree untouched; `.lake/packages` relinked to the shared
  56a0058 cache).
- At `bc242e4` the build material: every library module compiled (10133/10135
  jobs) but the target `Navier.AxiomAudit` FAILED with
  `error: Navier/AxiomAudit.lean:767:14: Unknown constant
  Navier.Analysis.VacuityAudit.not_logBKMControl_ballStep` — that declaration
  never existed; the live theorem is `logBKMControl_ballStep_false`
  (introduced at `33c9432`). The failed full log lives at
  `/Users/schizodactyl/.claude/cache/detached/fcg-RSI-PRESSURE-1207-NAVIER/log`.
- Repair `e594219` (this seat, `lane/RSI-PRESSURE-1207-NAVIER`): point the
  `#print axioms` line at `Navier.Analysis.VacuityAudit.logBKMControl_ballStep_false`
  and say so in prose. Rebuilt: `Build completed successfully (10135 jobs)`,
  `command_rc: 0`, fleet gate at `2026-12-07T22:54:47Z`. Zero `error:` lines,
  zero `declaration uses 'sorry'` warnings anywhere in the log.
- Raw receipt printed by the compiled AxiomAudit at line 768:
  `'Navier.Analysis.VacuityAudit.logBKMControl_ballStep_false' depends on axioms: [propext, Classical.choice, Quot.sound]`
  (cross-checked independently by a gated single-file probe on mini; strict set, no `sorryAx`).
- Successive log: `/Users/schizodactyl/.claude/cache/detached/fcg-RSI-PRESSURE-1207-NAVIER-fix/log`.

## Sorry before/after (navier)

- Before: 0 real sorries (121 prose token hits). After: 0, compiler-confirmed
  by a full-library `lake build` with zero sorry warnings.

## Stale-checkout deferral: cause and cure

The `/tmp/proof-report.json` navier row (`mode: stale-checkout-skipped`,
`reason: build_deferred:stale_checkout`) records, verbatim:

- `stale_checkout.reason: tracked_dirty_at_canonical`
- `checkout_head: d7fea57d52f62dc503de3cc89d2bae8487a98f40` (= `canonical_sha`,
  `head_at_canonical: true`)
- `dirty_sample: [Navier/Analysis/BKMLogBootstrap.lean,
  Navier/Analysis/SourceX1HeatKernelBound.lean, Navier/Analysis/VacuityAudit.lean]`
- `closing_move`: "the checkout is ALREADY at canonical … only the tracked dirt
  on disk is holding the row, and the producer will not reset, clean or stash it."

That dirt has since been committed on trunk: `eb6977b`
"NEON-1207-telemetry-dirt: preserve 5 unproven navier worktree files from
canonical checkout" (one of the three files shows a +62-line diff to
`bc242e4`; the others' dirt was absorbed in the same lanes). The canonical
checkout is now clean on `main` at `bc242e4 == origin/main`
(`git status --porcelain=v1` empty). **The deferral precondition is gone;
the row is stale because the producer sweep has not re-measured since the
cure landed.** The cure within this lane is the fresh measured build via
Studio offload (this directory), not a timeout change and not a hand edit
of the producer's row.
