# Navier Runtime Profiling & Optimization (Directives 54–56)

Reproducible BEFORE vs AFTER flame-chart profiles and kernel benchmarks captured on this host from identical real workloads.

## Artifacts

- Profiler driver: `docs/perf/profile_flame.py`
- Python flame charts & folded stacks:
  - BEFORE: `docs/perf/before_python.svg`, `docs/perf/before_python.folded`, `docs/perf/before_python_timings.json`
  - AFTER: `docs/perf/after_python.svg`, `docs/perf/after_python.folded`, `docs/perf/after_python_timings.json`
- Rust kernel benchmark (`cargo run --release --manifest-path solver/Cargo.toml --example ns_kernels_bench`):
  - BEFORE: `docs/perf/before_rust.jsonl`
  - AFTER: `docs/perf/after_rust.jsonl`

## Measured Speedup Table

### Rust / E8 Solver & FMM Kernels (`ns_kernels_bench --release`)

| Workload | BEFORE (median ms) | AFTER (median ms) | Speedup | Key Change |
| --- | ---: | ---: | ---: | --- |
| `fmm_tree` (2048 src -> 4096 tgt, p=8, d=6) | 1,341.123 | 17.291 | **77.56x** | Multilevel P2M/M2M/M2L/L2L/L2P quadtree + zero-alloc stack M2L + dense leaf grid + `0.5 * norm2.ln()` |
| `mesh_forcing` (`N=32`, `via_fmm=true`) | 25.851 | 1.052 | **24.57x** | Multilevel FMM + exact 2D->3D z-constant `k_z=0` FFT shortcut |
| `e8_step` (`N=32`, `backend="e8"`) | 2,348.853 | 215.870 | **10.88x** | Radix-2 Cooley-Tukey FFT in Dekker double-single (`solver/e8/spectral_step.e8`) + cached `E8Workspace` + `-O3` |
| `fmm_direct` (512 x 512 pair-sum) | 5.336 | 2.147 | **2.49x** | `r2 = dx*dx + dy*dy`, `0.5 * r2.ln()`, single `q / r2` divide (no `hypot`/`sqrt`) |
| `mesh_forcing` (`N=32`, `via_fmm=false`) | 12.087 | 5.960 | **2.03x** | Exact 2D->3D z-constant `k_z=0` FFT shortcut + `r2` direct kernel |
| `core_step` (`N=32`, `rust_f64_rustfft`) | 15.122 | 17.301 | 0.87x | Baseline reference (unchanged; min 13.725 ms vs 13.716 ms) |

### Python Hot Loops (`docs/perf/profile_flame.py`, under identical `cProfile` harness)

| Workload | BEFORE (ms) | AFTER (ms) | Speedup | Key Change |
| --- | ---: | ---: | ---: | --- |
| **Total Python profile wall** | **13,505.323** | **4,825.863** | **2.80x** | Combined Python + Z8 JIT optimizations |
| `spectral_feedback` (`n=36` + `n=48`) | 10,511.475 | 3,326.240 | **3.16x** (5.44x unprofiled) | Real half-spectrum `rfft2`/`irfft2`, batched 4-plane inverse FFT, exact Hermitian multiplicity weights, pre-allocated scratch |
| `curvature_fft` total | 2,810.408 | 667.618 | **4.21x** | Cached QFT bit-reversal + stage phases, `scipy.fft.fftn`, vectorized `solver_modes`, direct componentwise Leray/cross/dot |
| `curvature_fft::controls` | 1,235.285 | 299.081 | **4.13x** | Vectorized spectral assembly + cached QFT plans |
| `curvature_fft::support_controls` | 265.732 | 39.867 | **6.67x** | Direct `_momentum` + `_transfer_projection` |
| `curvature_fft::solver_modes` | 1,187.394 | 234.177 | **5.07x** | Vectorized band filter + sub-cube extraction |
| `z8_navier_bridge` total | 148.140 | 94.616 | **1.57x** | L1-tiled `ns_dewitt_betchov_reduce` + Dekker double-single `heat_trace_geom_ds` in `.e8` |
| `z8_navier_bridge::heat_trace_z8` (200x) | 58.884 | 25.970 | **2.27x** | `.e8` Dekker double-single geometric sum (also fixed `ks*ks` numpy trunk bug; f64 parity `< 1e-11`) |
| `z8_navier_bridge::dewitt_z8` (40x) | 60.882 | 39.043 | **1.56x** | L1-tiled summary reduction (`ns_dewitt_betchov_reduce`), zero grid-sized temp arrays |

## Legacy Code Removed & Unified Torus Integration

- Removed 8 dead duplicated spectral-step C functions from `scripts/navier_kernels.c` (verbatim copies of `~/reality/solvers/navier/navier_kernels.c` with zero consumers in `~/navier`); kept the active C kernels (`spectral_vorticity_and_strain`, `dewitt_betchov`, `lamb_vector`, `rotational_cross`) consumed by `scripts/z8_navier_bridge.py`.
- Added `torus_heat_kernel_damping` in `scripts/z8_navier_kernels.e8` and `torus_spectral_heat_step` in `scripts/z8_navier_bridge.py`: uncapped logical multi-spectral `{e, pi, odd_zeta, prime_log}` exponential heat-kernel damping `exp(-2t)` over the 16-slot resident anchor with Frey duplex slice `[12, 16)` energy and CBF barrier `h >= 0` readout.
- Preserved all Lean proofs, proof prose, and zero-ref mathematical proof witnesses untouched.
