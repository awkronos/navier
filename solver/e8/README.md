# E8 unified spectral kernel (NEDO-NAVIER-E8)

`spectral_step.e8` is the single verified implementation of one IFRK4
step for the Navier-Stokes spectral kernel, unifying the three divergent
implementations in this repo (CPU f64 in `src/core.rs`, WebGPU f32 in
`src/gpu.rs`, WASM exports re-exporting the CPU path).

## Convention

Stored Fourier coefficients follow the repo's stored convention
`U(k) = N^3 * u_hat(k)` (unnormalized forward DFT, rustfft-compatible).
One step is: dealiased rotational product `(curl v) x v` in physical
space, forward transform, fused Orszag 2/3 dealias + Leray projection,
integrating-factor RK4 with `e_full = exp(-nu |k|^2 dt)` and
`e_half = exp(-nu |k|^2 dt / 2)`, final Leray projection.

## Precision

E8 has no f64. Every complex value is held as a double-single pair of
f32 (`[hi, lo]`, Dekker/Knuth: `two_sum_e`, `two_prod_e` with the 4097
split, `ds_add`/`ds_mul` hi/lo). Transcendentals and divisions
(twiddles, `1/|k|^2`, `e_full`, `e_half`, `-dt`, `1/6`, `1/N^3`) are
computed in f64 on the host and handed in as double-single tables or
scalar pairs. Measured parity (E8 vs f64 reference, random Hermitian
N=16 field): max abs diff < 1e-12 (see `tests/e8_parity.rs`).

**Source-level hazard (measured, do not reintroduce):** never read a
buffer element after storing to it in the same expression sequence.
`store(buf, i, ds_add_hi(buf[i], ...)); store(buf, i+1,
ds_add_lo(buf[i], ...))` recomputes the DS lo residual against the NEW
hi (store-to-load forwarding), giving an ulp-scale error (~2^-30)
instead of ~2^-48 as double-single arithmetic provides. Every read of
a triad's values is hoisted into locals before any store.

## ABI

`spectral_step(inout,write,inout*7,read*4,inout,u64,u64,f32*6)->u64`

- 14 f32 views: `u` (inout state), `out` (write sink), `stage`, `ra`,
  `rbc`, `rcd`, `vel`, `curl`, `prod` (inout scratch), `twid`, `invk2`,
  `efull`, `ehalf` (read tables), `scr` (inout DFT scratch).
- `u64 m` = view length in f32 words, `u64 n` = grid order.
- Six f32 scalars: `-dt` (DS pair), `1/6` (DS pair), `1/N^3` (DS pair).
- Returns a u64 status (0 on success).

The Rust twin in `src/e8_kernel.rs` builds this source with
`~/zke8/.lake/build/bin/e8c` (`e8c compile` -> clang `-shared -O2
-fno-fast-math`) into a content-addressed cache under
`~/.cache/zke8/jit-images/navier-e8/` (override `E8_NAVIER_JIT_CACHE`)
and admits the compiled kernel only through an identity canary vs the
f64 reference (reactor_jit pattern). Cache entries are manifest-checked
(ABI + schema + library size + library sha256) before dlopen.

## Production routing (Z8FLUID-1212)

`SpectralSolver::step_e8` (native only) dispatches one step through the
admitted twin; it refuses with the typed bridge state when the twin is
not admitted and never falls back silently. `SpectralSolver::step`
(rustfft) stays the default: the E8 DFT here is a naive O(n^4) line
transform while rustfft is O(n^3 log n), so `step_e8` is opt-in for
consumers that name the E8 route (parity at `tests/e8_parity.rs`
`step_e8_matches_step`, max abs diff < 1e-9 at N=8). WebGPU keeps its
WGSL f32 kernels (no dlopen in the browser); convergence across
CPU/WebGPU/WASM is at the algorithm/convention level — this file is the
single definition. `step_with_forcing` stays on the rustfft path (the
E8 kernel carries no forcing term); FMM forcing evaluation itself is
plan-hoisted (`src/fmm.rs::fft_forward_plan`).

Typed refusal states (never prose): `absent:e8c:<path>`,
`compile_failed:<stage>:<detail>`, `abi_mismatch:<detail>`,
`identity_mismatch:canary_diff_<diff>`.
