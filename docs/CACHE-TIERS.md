# Cache tiers (M5 Max: 18c / 128GB, L1i 128K L1d 64K, L2 8M)

Measured host 2026-12-12: `Apple M5 Max`, `hw.ncpu=18`, `hw.l1icachesize=131072`,
`hw.l1dcachesize=65536`, `hw.l2cachesize=8388608`. Named consumer: kagami fleet
drains + the solver bench (`solver/examples/ns_kernels_bench.rs`).

## Build profile (experiment 2026-12-12, REVERTED — measure before re-litigating)

`solver/Cargo.toml [profile.release]` is `opt-level = "s"` (optimize for
size). It was flipped to `opt-level = 3` and `ns_kernels_bench` re-run:
min_ms under `opt="s"` (load ~80): core_step N=32 17.5, N=64 183.7,
fmm_tree 1371.9; under opt 3 (load ~116): 25.2, 491.0, 2276.1. The
after-run was SLOWER in absolute wall-clock, but the host load rose
80→116 between runs, so the comparison is not evidence either way —
absolute clocks on this host are load measurements (repo BENCHMARKS.md
discipline; a cross-process A/B without paired arms proves nothing).
The flip was reverted: (1) no proven win, (2) this crate ships wasm
(cdylib + wasm-bindgen) where the `opt="s"` choice is a deliberate
binary-size tradeoff by the crate authors, so swapping it needs a
paired in-process bake-off + a size delta measurement, not a profile
flip. Do it properly (two profile builds, same host, interleaved reps)
before touching the profile again.

## Vectorization / tiling by kernel

- `core_step` (spectral IFRK4, rustfft): N=32/64 grids are 1k-4k modes;
  datasets stream through L2 at ~8M. The 2/3 dealias mask (`mask.rs`) keeps
  the inner product cache-local (no gathers). NEON via rustfft internals;
  no hand-SIMD needed at this size.
- `fmm_tree` (quadtree P2M/M2L/L2P, 2048 sources -> 4096 targets): order=8,
  depth=6; near/far lists are the working set — keep order<=8 so the M2L
  stencil stays in L1d (64K). Raising order trades L2 residency for fewer
  cells; measure before changing.
- `fmm_direct` (512x512 pair-sum oracle, min 4.649ms): the residual oracle
  stays C-speed; not a hot path — profiled to prove it should stay simple.
- `mesh_forcing` via FMM costs ~2x direct (24.1 vs 12.2ms at N=32): at small
  N, prefer direct summation; FMM wins at large N by crossover. The solver
  default path is unchanged by the bench.

## Pools

Solver kernels are single-threaded per step (FFT + FMM serial); parallelism
lives in the harness/caller. Do not add rayon pools here without a named
consumer measuring the crossover (the FMM direct/FMM crossover above is the
pattern: small N must stay serial).
