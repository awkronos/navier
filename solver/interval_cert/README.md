# interval_cert — float64 rounding-envelope certificates

Lane NS5-SOLVER (2026-09-16). **OBSERVATION SURFACE, NOT PROOF**
(`docs/FALSIFICATION_LEDGER.md` F-012: numerics are observation-only; the
permitted successor is interval certificates, which this is).

| file | role |
| --- | --- |
| `float64_cert.py` | outward-rounded float64 interval arithmetic (1 ulp widening, `nextafter`-based) enclosing the periodic solver's energy-budget diagnostic score: defect `E + ∫D dt − E₀` and its relative form, with an optional caller-declared input radius for upstream (FFT/backend) uncertainty; mirrored bit-for-bit by `ns_interval_cert.e8` (E8 f64 kernel) |
| `test_float64_cert.py` | enclosure verified two ways: mpmath exact re-evaluation (50 dps) of the same expression on the same float64 operands, and the fixed-order float64 evaluation itself; adversarial cancellation, non-finite refusal (`finite_certification` requires finite endpoints), and a different-order (`np.trapezoid`) caveat test |
| `float32_cert.py` | f32 twin of `float64_cert.py`: outward-rounded float32 interval arithmetic (1 f32-ulp widening via `numpy.nextafter` at float32 precision, endpoints computed in float32) for the WebGPU f32 arm — the default verifier at each backend's precision |
| `test_float32_cert.py` | f32 enclosure battery: point evaluation inside the envelope over 200 random operand triples, exact one-ulp widening (incl. the 2^-149 subnormal step at zero), envelope width at f32-ulp scale |
| `energy_budget_demo.py` | live demo: Taylor–Green IFRK4 evolution through the `scripts/` unification shim into `~/reality/solvers/navier/navier_spectral_core.py` (canonical body), emitting a machine-readable certificate record |
| `conditioning_probe.py` | measured `exp` crossover thresholds for the mild multiplier `exp(ν‖ξ‖²t)` truncation — a falsifiable inequality proposed to the formal side |

Scope guard (module docstring): the envelope bounds round-off of the declared
expression in the fixed evaluation order; it does not enclose FFT internals
that produced the operands (declare an input radius for that), other summation
orders (needs a separate order-aware `gamma_n` bound — the test demonstrates
this distinction), or any continuum residual. The soundness argument is the
monotone-rounding induction in `float64_cert.py`.

Run: `python3 -m pytest solver/interval_cert/test_float64_cert.py -q` ·
`python3 solver/interval_cert/energy_budget_demo.py` ·
`python3 solver/interval_cert/conditioning_probe.py`

Note: placement is `navier/solver/` by dispatch fence; under the 2026-09-01
unification directive the natural long-term home is
`reality/solvers/navier/` with a shim — proposed in
`docs/NS5-SOLVER-FINDINGS.md`, not acted (single-writer/consolidation call
deferred to the root fold).

## Z8FLUID-1212: E8 envelope kernel + certcheck pipeline (2026-12-12)

| file | role |
| --- | --- |
| `ns_interval_cert.e8` | E8 f64 outward-rounded interval kernels: bit-exact `nextafter` rebuild from exact power-of-two arithmetic (no bit-cast needed), `i_add/i_sub/i_mul/i_div` pairs, and the two series walks (`energy_balance_series`, `cumulative_dissipation`). Soundness law: nearest- or inward-rounding is a violation, so parity is asserted on IEEE bit patterns |
| `ns_cert_backend.py` | backend bridge — `z8.load` first, `e8_jit.JitCache` image fallback when the host receipt gate is mid-rebuild; identical bit-identity canary (every binade power, boundaries, signed zero, 56k random doubles) gates admission; typed states (`admitted|absent|load_failed|canary_*|identity_mismatch`); route is always named (`z8_jit`/`python`); `NAVIER_NS_Z8=0` pins the Python oracle |
| `test_ns_interval_cert.py` | 68k-value bit-identity battery + per-op batteries + series parity vs `float64_cert.py` + planted inward negative controls (SYNTHETIC, test-local; the inward class must FAIL) |
| `z8_contract_evidence_1212.json` | live `z8/contract.check|sample` receipts: verdict law PROVED, admission law PROVED, inward-verdict negative control REFUTED with counterexample, sampled arm with two-sided rate bounds |
| `../../scripts/ns_certcheck.py` | JSON stdio certificate pipeline (schema `navier.ns-certcheck/v1`): cell-system parameter bytes in, interval-verified verdict + per-cell residual certificates + route disclosure out; served by sciplane node kind `fluid/ns-certcheck` |
| `cell_system/` | CELLATTACK-1213 (2026-12-13): the Alpöge–Buckmaster fifteen-field `CellSystemCondition` as an independent 128-bit Arb/FLINT verifier — schema re-derived from the published structure at `ad53419` (their repo: no license, zero code copied), PASS/FAIL/WIDE clause verdicts, 64–256-bit precision ladder, sha256 byte-binding, witness-attack scalar-coupling harness (`python3 -m cell_system.attack_scalar`), 17-test battery. One command verifies any released certificate: `python3 -m cell_system cert.json` |

Measured on M5 Max (load1m 85–139 during sibling builds, min of 5 fresh
repeats): energy-balance series 100k rows — Python 1255 ms vs z8 kernel
**14.1 ms (89×)**, bit-identical endpoints and accumulators; cumulative
dissipation 200k rates — 1264 ms vs **55.8 ms (22.7×)**. The kernel wins by
replacing per-`Interval`-object Python overhead with one FFI crossing; both
routes produce identical IEEE bits (canary + battery).

## HODGETOOLS-1213: harmonic class witness generator (2026-12-13)

| file | role |
| --- | --- |
| `harmonic_class.py` | harmonic (kernel-of-Laplacian) projection with the EXACT Pythagorean decomposition `E(u) = E(Hu) + E(u−Hu)` (zero-mode FFT leg and exact-Fraction pinned Dirichlet leg), cohomology-class defect-floor records (`class_records`: floor `sqrt(I)·(νλ + c/λ)` attained by the sigma-constant class representative — floor > budget ⇒ EVERY representative misses it), and `mint_projected_certificate` emitting `awkronos.cell-certificate/v1` `block()` grids (standalone wire reimplementation; does not import the unmerged `cell_system` package) for the CELLATTACK-1213 verifier lane |
| `test_harmonic_class.py` | 11 tests: bit-exact block() round-trip, float + exact-Fraction Pythagoras, pinned class minimality over random reps, floor attainment to 1e-9, band-limited shell purity, and the golden Beltrami reproduction (targets I=9.988e-3 / budget 2.648e-3: AM-GM λ* = √(c/ν), stated floor √(2νcI) = 0.099940 → wall 37.74, true floor 2√(νcI) = 0.141336 → wall 53.37; the docstring documents the √2 slack in the stated collapse) |

CELLATTACK-1213 plug-in: `from solver.interval_cert.harmonic_class import
harmonic_projection, class_records, mint_projected_certificate`; pass the
`build()` profile as a `(NS, NY, NY, NY, 3)` array with `axes=(1,2,3)`,
`sigma_axis=0`; merge `cert["grids"].update(mint_projected_certificate(W, ...))`
and read `class_misses_budget` per shell. SYNTHETIC convention: minted
grids are verifier-test data, not PDE solutions.

## HODGENS-1213: Lamb–Hodge class filter (2026-12-13)

| file | role |
| --- | --- |
| `lamb_class.py` | the Lamb-vector Hodge class filter on the estate lattice: exact per-mode `P_df` via the scalar-symbol Δ_k machinery (eigensolve-free; same symbol conventions as `laplacian_symbol`), the measured KEY IDENTITY `‖P_df((u·∇)u) + P_df(u×ω)‖ ≤ 1e-16` on every family, and the class sweep — single-mode shear m=1..4 (F≈0), true ABC Beltrami (F≈0), σ-modulated Beltrami (F=0.30–0.37), 2-D stream steady vs general (F≈0 vs 1.513 — the corrected classical slogan), Taylor–Green family (F=0.10–0.38, r=F/arm ≤ 0.265), self-similar ABC cascade (per-shell r decay 0.280→0.153, K41) — all EXCLUDED at the pinned chain targets (I_target=9.988e-3, budget=2.648e-3, exact Fractions); survival scale-window roots and defect-at-floor factors (103–233×) computed. `python3 solver/interval_cert/lamb_class.py --json out.json` |
| `test_lamb_class.py` | 8 tests: identity sign/norm on five families, machine-zero kernel classes, non-kernel sustained Lamb, every family below the survival ratio at N=32, exact-Fraction pin re-derivation (filter floor 48641/500000), 5-decimal sqrt floor tightness, exact Pythagorean split (1e-9), harmonic/zero-mode orthogonality |

Class map and verdicts: `docs/NS_REMAINING_CLASSES_1213.md`. Formal side:
`Navier/Transfer/LambHodgeClassFilter.lean` (kernel identity, wall
corollaries, lattice steady-NS triviality, cascade dominance skeleton). DEC
cross-check: sciplane reactor `topo/hodge`, full-closed torus 2-skeleton,
job `7ca6871729e04045` (β₁=3, curl-share exact on the kernel class).

## REGCOND-1213: regularity conductor probe (2026-12-13)

| file | role |
| --- | --- |
| `conductor_probe.py` | the conductor functional `C = S/(Z^{3/4} D^{3/4})` of `Navier/Analysis/RegularityConductor.lean`, computed per FAMILY per LEVEL on the unit-cell spectral lattice (m = 6n+1 cubic-dealiasing grid, exact integer symbols, Leray per mode, RK4 Galerkin step with an explicit `stable_dt` real-axis guard): datum ratio + trajectory-window sup + a float64-outward interval envelope (`float64_cert` algebra) around each sampled ratio, and a sampled (never-upper) lower bound for the level-k sphere sup via random restarts + ascent. Subcriticality flag on the exact gap `C^4 * Z0^2 < nu^4 * poi` (poi = 4*pi^2, zero-mode Poincare). |
| `../../tests/test_conductor_probe.py` (scheduled by `make test`) | 12 tests: structural zeros (shear / 2-D embedded / Beltrami-equal ABC), the POSITIVE CONTROL that a non-planar closed triad registers nonzero stretching (a blind contraction would silently make everything conductor-0), mode-counting zeros (heterogeneous ABC, standard Taylor-Green data), coefficient-vs-grid Parseval, envelope containment, typed degenerate state, flag arithmetic, viscosity-dominated enstrophy decay. |

Measured at nu=1, levels 1–3 (all rows margin = 1.00000, uniformly subcritical ON THIS WINDOW):
* conductor-0 classes (|C| <= 1e-19, structural): shear, 2-D embedded, equal-ABC (Beltrami);
* mode-counting zeros at the data (|C| <= 1e-19): heterogeneous ABC, standard Taylor-Green
  — the same families HODGENS-1213 excluded as witnesses are REGULAR-ON-WINDOW here;
* genuine stretching exists and is seen: non-planar closed triad |C| ~ 2e-3, and TG/twist
  families develop |C| ~ 1e-4 along the truncated trajectory (cascade grows the triad set);
* sphere-sup samples 3e-5..1.2e-3 — lower bounds only; NO family approached criticality
  at these resolutions (coarse levels are dissipation-dominated); the criticality-hunting
  rungs (higher levels, lower nu, better sup search) are the named next attack.

Dichotomy (with `lamb_class.py`, same Hodge quantity, both directions):
HODGENS = large ||P_df(u x w)|| NECESSARY to be a witness; this file + the Lean criterion =
small conductor SUFFICIENT for regularity. F != 0 does not imply C != 0 (the HODGENS
row "2-D embedded GENERAL: F = 1.513" is exactly the separation: nonzero Lamb signal,
yet enstrophy production ∫w.(w.grad)u = 0 pointwise on 2.5-D fields — conductor 0,
regular by certificate), and C = 0 certifies regularity WITHOUT any datum smallness
(`regularFamily_of_conductorZero`).
