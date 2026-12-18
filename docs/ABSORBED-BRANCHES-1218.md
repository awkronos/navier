# Branches absorbed by history-only merge, 2026-12-18

Each ref below was merged into the default branch of navier with `git merge -s ours`:
its commits are reachable from the default branch, but its tree changes were NOT applied
(conflict with the default branch, or not content-merged in this pass).
Mine the unapplied work with `git diff <tip>^..<tip>` or `git log <tip>`.

| Ref | Tip | Conflicting paths | Tip subject |
|---|---|---|---|
| `heads/rescue/fleet-sync-1209-navier` | `6e6d84ac270e` | docs/OPEN_FRONTIER_MAP.md Navier/Analysis/HorizonFreeBudgetRestart.lean Navier/Analysis/WienerH3PieceBalance.lean | rescue: fleet-sync-1209 MacBook navier NAVIER-ALT-C-1207 dirt at 19322f8 (9 paths) [no-closure-gate] |
| `heads/rescue-dup/navier-alt-b-1207` | `012e5d92e482` | docs/OPEN_FRONTIER_MAP.md | rescue dirty snapshot from /Users/schizodactyl/navier-alt-b-1207 before duplicate checkout deletion |
| `heads/lane/NEDO-FMM-NAVIER-1212` | `469ce626819c` | solver/src/fmm.rs solver/src/lib.rs | navier: FMM forcing consumer (NEDO-FMM-NAVIER-1212) |
| `remotes/origin/lane/FUSION-NAVIER-1212` | `3ed902b5d6f0` | solver/interval_cert/ns_interval_cert.e8 solver/interval_cert/test_ns_interval_cert.py | navier: fusion winner tables + f32 interval-cert walk + interval e8 fold |
| `remotes/origin/lane/Z8FLUID-NAVIER-1212` | `460eaf994d1a` | solver/interval_cert/ns_cert_backend.py solver/interval_cert/ns_interval_cert.e8 solver/interval_cert/README.md solver/interval_cert/test_ns_interval_cert.py | Z8FLUID-1212: E8 f64 interval-envelope kernels (bit-exact nextafter, 89x), certcheck pipeline + sciplane node  |
| `heads/lane/Z8FLUID-NAVIER-1212B` | `1985bc73e840` | Makefile solver/interval_cert/ns_cert_backend.py solver/interval_cert/README.md | Z8FLUID-1212: schedule solver/interval_cert in the unittest battery; ratchet prefix-matches roots and skips ne |
| `heads/lane/Z8FLUID-NAVIER-1212` | `bb7071055ec8` | solver/interval_cert/ns_cert_backend.py solver/interval_cert/README.md | Z8FLUID-1212: fix-forward main RED — schedule my battery via NON_UNITTEST_TESTS, not a new TEST_ROOTS |
| `heads/lane/AB-UNFORCED-VERIFY-1212` | `2f2a6b360824` | docs/FALSIFICATION_LEDGER.md docs/RESULT_MAP.md | AB-UNFORCED-VERIFY-1212: kernel recheck of the Alpöge–Buckmaster unforced package at ad53419 |
| `heads/lane/HODGETOOLS-1213-navier` | `eae4bc9a35e4` | solver/interval_cert/README.md | HODGETOOLS-1213: harmonic class witness generator — exact Pythagorean split + class defect floors on interval_ |
| `heads/lane/PROVSCIM-1213` | `ce09304e34d5` | .github/workflows/ci.yml | science(provscim): tag Appendix-A transcriptions; land the scheduled ab15 battery root |
| `heads/lane/CELLATTACK-1213` | `df73050b18ad` | .github/workflows/ci.yml docs/FALSIFICATION_LEDGER.md docs/RESULT_MAP.md Makefile solver/interval_cert/cell_system/__main__.py solver/interval_cert/cell_system/fields.py solver/interval_cert/cell_system/fixtures.py solver/interval_cert/cell_system/integrals.py solver/interval_cert/cell_system/README.md solver/interval_cert/cell_system/schema.py solver/interval_cert/cell_system/test_cell_system.py | CELLATTACK-1213: barrier survives the large-period localization limit |
| `heads/lane/NUMCLOSE-1213` | `7aae7bdb7d3a` | solver/interval_cert/ab15/tests/test_bundle_matrix.py | ab15: commit the wound-family sweep artifact (regenerable via -m ab15.ell_wall) |
| `heads/bank/GRWFULL-FOLD-62/6ba5bddcb749` | `6ba5bddcb749` | docs/FALSIFICATION_LEDGER.md Navier.lean Navier/Analysis/RestartDepthCalculus.lean | CROWNATTACK-1213: restart-depth persistence law (F-027) and full-class weak-strong envelope reduction (F-026) |
