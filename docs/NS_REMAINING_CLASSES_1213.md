# NS remaining classes — the Lamb–Hodge class filter (HODGENS-1213, 2026-12-13)

Lane HODGENS-1213. The estate's answer to: **where can the Alpöge–Buckmaster
(A/B) condition still be decided** after this session's exclusions. All
mathematics here is estate-side; zero vendoring from the unlicensed
`tristanbuckmaster/navier-stokes` repo (its structure is used only through the
transcription pins in `solver/interval_cert/cell_system/` and `ab15/`, field
names and published constants, no code, no data).

## 1. The tool

Apply the estate Hodge decomposition to the **Lamb vector itself**:
`L(u) = u x omega` (omega = curl u). On the divergence-free carrier
`(u·∇)u = ½∇|u|² − L`, and the self-interaction defect modulo pressure is
`P_df((u·∇)u)`.

**KEY IDENTITY** (Lean, `Navier/Transfer/LambHodgeClassFilter.lean`):
`P_df((u·∇)u) = −P_df(L(u))` (`lamb_hodge_key_identity`), hence the defect
vanishes modulo pressure **iff** `P_df(L(u)) = 0`
(`lamb_hodge_defect_iff`) — the generalized Beltrami fields (Lamb = gradient,
plus the harmonic zero mode kept by `pdfMode`) are EXACTLY the kernel. Every
family excluded this session is an instance:

| corollary (Lean FQN, namespace `Navier.Transfer.LambHodgeClassFilter.`) | class | mechanism |
|---|---|---|
| `unidirectional_shear_filterKernel` | shear | `(u·∇)u = 0` outright; `L = ∇(f²/2)` |
| `steady_euler_filterKernel` | steady Euler | stationarity `(u·∇)u = −∇p` |
| `beltrami_filterKernel` | Beltrami/ABC | `curl u = λu ⟹ L = 0` pointwise |
| `embedded_2d_steady_filterKernel` (needs `hInt`) | 2-D steady subclass | `L = −ω∇ψ` integrable iff ω = Ω(ψ) |
| `lattice_steady_ns_trivial` | **steady viscous, ν>0** | energy identity: all derivatives zero — the class is EMPTY |

Measured walls explained as instances (numbers from
`solver/interval_cert/cell_system/`, re-derived in Lean as
`beltrami_amgm_bound` + `beltrami_wall_ratio`, `shear_wall_factor`,
`kernel_class_dead`, `ab_witness_filter`):

* **shear 37.7× growing k²**: kernel ⟹ defect = full viscous arm
  `ν·k·√I`; at the chain floor `√I_target = 0.09994` vs budget `2.648e-3`.
* **Beltrami 141.6× scale-free**: kernel ⟹ the two linear legs remain;
  AM–GM gives `K² ≥ 2√(4π²+¼)+1 = 13.606…` over ALL κ (Lean
  `beltrami_amgm_bound`), closure ceiling `59/2000·√(39/50) = 0.026054`
  (Lean `closureCeiling_lt`) ⟹ ratio `> 141` (Lean `beltrami_wall_ratio`),
  independent of every scalar of the certificate.

The per-mode filter (`pdfMode`, scalar-symbol Δ_k, eigensolve-free) is an
exact L² contraction at every level (`modeHodge_norm_sq_le`) — mesh
refinement cannot evade the filter, only the profile can.

## 2. Calibration (exact pins, never invented)

| quantity | value | source |
|---|---|---|
| weight w* | 39/50 | `cell_system/fields.py` (CLC:5195-5202 transcription) |
| coercivity | 3/50 | same |
| coerciveL2 floor | 50/3 = 16.667 | `attack_scalar.chain` at zero eps |
| gap → transfer loss | 1/1000 → tl = 1/60 | `attack_scalar.chain` |
| I_target (nontriviality) | 9.988e-3 = 2497/250000 | `attack_beltrami.py`, `harmonic_class.py` |
| defect budget | 2.648e-3 = 331/125000 | same |
| closure ceiling K | 59/2000·√(39/50) = 0.026054 | `selfconsistent_barrier` |
| class-min K (AM–GM) | √(2√(4π²+¼)+1) = 3.6886 | Lean `beltrami_amgm_bound` |
| **filter floor (Lean `abFilterFloor`)** | **48641/500000 = 0.097282** | √I_target(5-dec floor) − budget |

## 3. The class map

Grid conventions: N=32 periodic spectral lattice, [0,2π)³, RMS norms
(`solver/interval_cert/lamb_class.py`, `sweep(32)`; alias-safe by
`band_check`; identity residual ≤ 1e-16 on every row; battery
`solver/interval_cert/test_lamb_class.py`, 8 passed 2026-12-13).

| family | ‖P_df L‖ (F) | arm = ‖νΔu‖ | r = F/arm | F/arm at chain floor | defect at floor / budget¹ | verdict |
|---|---|---|---|---|---|---|
| single-mode shear m=1..4 | 0 (≤1e-16) | 0.41…6.53 | 0 | 0 | 65.4× (m=1) → 130.7× (m=2), growing ∝ m in this convention; original `attack_scalar.py`: 37.7× at m=1 growing k² in the defect integral | **EXCLUDED** — `unidirectional_shear_filterKernel` + `kernel_class_dead` + measured wall |
| steady Euler / Beltrami ABC m=1,2 | 0 | 1.0, 4.0 | 0 | 0 | 65.4×, 130.7× here; `attack_beltrami.py` class sweep: 141× scale-free vs closure ceiling (all κ, all bound choices) | **EXCLUDED** — `beltrami_filterKernel`; AM–GM floor vs closure ceiling, Lean `beltrami_wall_ratio` |
| σ-modulated Beltrami m=1,2 | 0.298, 0.368 | 1.63, 3.89 | 0.182, 0.095 | — | 107×, 161× at floor | **EXCLUDED** — modulation leaves F≠0 but r ≪ 1; measured `attack_beltrami` chain FAIL m=1..3 (250–733×) confirmed as instance |
| 2-D embedded steady (ω∝ψ) | 0 | 0.82 | 0 | 0 | 92.4× at floor | **EXCLUDED** — `embedded_2d_steady_filterKernel`; also CITED global regularity (Ladyzhenskaya 1969) makes the class non-breaking anyway |
| 2-D embedded general | 1.513 | 13.56 | 0.112 | — | 233.4× at floor | **EXCLUDED on grid** — sustained Lamb but wrong phase; correction: NOT kernel (the classical slogan is false outside the steady subclass — `embedded_2d_lamb_eq_neg_vort_gradStream` states what IS true) |
| Taylor–Green standard / skew / helical | 0.100–0.384 | 1.02–3.00 | 0.098–0.144 | — | 113×, 113×, 160× at floor | **EXCLUDED on grid** — mode-disjointness: TG products land on even-sum modes, `νΔu` on odd-sum support ⟹ no per-mode cancellation (support argument, §5) |
| ABC two-scale hybrid (ψ₁ + ½ψ₂) | 0.592 | 2.24 | 0.265 | — | 103.4× at floor | **EXCLUDED on grid** — best observed r; still 4× short of the floor ratio |
| self-similar collapse cascade (ABC shells 2,4 / 2,4,8; eps = 2^(−1/3), 0.5, 0.2) | 0.47–1.88 | 5.1–13.3 | 0.092–0.141 | per-shell r: 0.28 → 0.153 (K41, N=32) | 207–232× at floor | **EXCLUDED on tested grids** — cascade ratio DECAYS with shell depth (§5); escape needs per-mode anti-alignment, measured absent |
| near-steady profiles at certified energy (F/arm ≈ 1) | — | — | ≈ 1 required (≥ 1 − B/arm ≈ 0.999) | **not in any estate generator** | — | **DATA-BOUND** — decided exactly by the 45 UNDECIDED ab15 leaves (§6); this is where A/B still lives |
| 45 unreleased-slot cases | — | — | — | — | — | **DATA-BOUND** — `ab15/RUN-2026-12-13.md` §5 names every slot (cells, tree, assembly, multiplier weights, far-field value sets behind hash `3f7a335b…22c5`); `python -m solver.interval_cert.ab15.run --bundle FILE.json` decides on release |

Surviving-region verdict (Deliverable 2a, stated exactly): on the estate's own
candidate generators, N ∈ {16, 32} spectral lattice and the N=6 DEC graph
lattice, the region {profile : defect ≤ 2.648e-3 AND energy ≥ 9.988e-3} is
**EMPTY**; the optimistic triangle-inequality scale window (roots s± ≈
10⁻³–3 vs 3.8–10.8) exists for every non-kernel family, but at the window
scale the measured residual is 100–230× the budget — the window is empty on
phase, not on magnitude. Every family either dies in the kernel (the two
measured walls) or dies on alignment (the Lamb vector does not live where the
viscous arm does).

## 4. DEC cross-check via sciplane `topo/hodge` (reactor DAG)

Full-closure torus 2-skeleton N=6 (216 vertices, 1296 edges incl. face
diagonals, 1296 triangles), job `7ca6871729e04045` (request
`hodgens1213-deccross-full-1`, engine `sciplane-topo-exact-v1`):

| profile | β₁ | ∂∂ exact | λ₁(L1) | DEC curl-share | spectral P_df share |
|---|---|---|---|---|---|
| shear m=1 | 3 | yes (max|B1B2| = 0.0) | 0.1464 | 9.4e-30 (=0) | 0 | 
| Taylor–Green | 3 | yes | 0.1464 | 0.256 | 0.087 |
| σ-Beltrami m=1 | 3 | yes | 0.1464 | 0.256 | 0.228 |

The graph Hodge (DEC, Laplacian-based) and the spectral Δ_k Hodge agree
exactly on the KERNEL verdicts (shear: zero co-exact content in both) and
differ by the expected discretization factor on magnitudes — Pythagorean
residual ≤ 1.4e-13, orthogonality `orthogonal_verified: true`, harmonic
energy ≤ 3e-26. β₁ = 3 confirms the torus complex closed correctly.
(Earlier rejected attempts `124c8a11b1e44288` / `unsupported_mode:simplices` —
the node wants `mode:"explicit"` or the mode key dropped; kept for the record.)

## 5. The cascade/regularity dual (Deliverable 2b)

Per-shell measurement (N=32, K41 amplitude decay 2^(−1/3), shells
m ∈ {2,4}): shell F = [1.12, 1.94], shell arm = [4.00, 12.70] →
r_shell = [0.280, 0.153] against required [0.9993, 0.9998]: the co-exact Lamb
supply falls geometrically BEHIND the arm as shells deepen (arm ratio 3.17 per
doubling = 4·eps; F ratio 1.73 = √3 < 3.17). Formal skeleton (Lean,
`cascade_dead_level`): a per-level requirement `A·αⁿ − budget`, α = 2√eps > 1,
is never met by per-level supply `S·ρⁿ`, ρ ≤ 1, when `S < A − budget`.
**A surviving cascade must have ρ > 1** — growing co-exact Lamb content per
shell — or α ≤ 1 (no cascade). Level-uniformity holds on the projection side
(`modeHodge_norm_sq_le`: contraction exactly 1 at every level); the conditioning
tower κ_N = d/sin²(π/N) bounds only the potential `‖φ̂‖ ≤ ‖L̂‖·|k|/Δ_k`.
Honest status of the tower: no in-tree `Resolution/Hierarchy/LatticeTransfer`
formalization of `3/sin²(π/N)` was found on trunk or open PR heads
(re-measured 2026-12-13: `gh pr list --repo awkronos/navier --state open` →
[]); the machinery reused here is `harmonic_class.laplacian_symbol` +
`ab15` conventions, and Section 4 of the Lean module gives the exact
symbol-level split (`modeHodge_pythagoras`, `pdfMode_kills_parallel`,
`pdfMode_eq_zero_iff_parallel`).

New class wall (band-limited bounded-rate cascades): EXCLUDED at the
formulated level cap; the escape is named, not open — an alignment-first
generator with per-shell growth (below).

## 6. Where A/B can still be decided (the surviving region, next attacks)

1. **Alignment-constrained generator** (the only SURVIVES shape): profiles
   built so that `P_df(L(u)) ≈ −νΔu` mode-by-mode — i.e. near-exact steady NS
   data at certified energy — §3's `lattice_steady_ns_trivial` forces any
   EXACT steady field off the torus with ν>0 (derivatives zero), so the
   profile must be the nonstationary similarity family `u(t,x) =
   (T−t)^{−1}U(x/√(T−t))` with the Leray-similarity residual
   `½U + ½(y·∇)U + (U·∇)U − ΔU` — CELLATTACK's next sweep should generate
   candidates by minimizing `‖s²P_df L₀ + sνΔu₀‖/√(s²I₀)` (alignment ratio)
   over mode-support sum-closed shapes (TG-type supports are sum-disjoint and
   provably dead — §3), then run the existing ab15 bundle format. The
   alignment objective is already computable in `lamb_class.py`.
2. **DATA-BOUND (45 leaves)**: whether the published route contains such a
   profile at all is decided by the 45 UNDECIDED slots of
   `ab15/RUN-2026-12-13.md` §5 (enclosure_numbers 14, certificate 8,
   offset_expansion 8, entry_conditions 6, cell 3, + adjoint_defect/
   adjoint_quadratic/frozen_form/potential_entries/shape_valueSets 1 each =
   45), all quantifying over cells/tree/assembly/multiplier data behind the
   unreleased hash `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5`.
   `python -m solver.interval_cert.ab15.run --bundle FILE.json` (or
   `cell_system path/to/cert.json`) decides in one command on release; the
   class filter above prunes any released profile candidate to its kernel
   status in O(1) FFT.
3. **Folded-in exclusion**: the estate's candidate-web r-values (≤ 0.265 at
   N=32, per-shell decay) are recorded in §3; if the released bundle names a
   profile outside the tested generator space, row 1's alignment objective is
   the pre-pruner (import: `Navier.Transfer.ABSchemaAnalysis.
   ab_witness_feasibility_filter` on lane AB-IMPROVE-1213 + this module's
   `ab_witness_filter_at_floor`).

## 7. Anchors, honestly marked (Deliverable 2c)

| anchor | status | note |
|---|---|---|
| Cole–Hopf / viscous-HJ linearization for 3-D potential flow | **REJECTED — 1-D ONLY** | the transform linearizes Burgers; in 3-D the pressure is Poisson-determined, no scalar θ makes the vector HJ linear; potential/gradient flow is nonetheless an INVARIANT class (ω = 0 preserved) but carries NO global-regularity conclusion — dropped from the class map, cited only (Ladyzhenskaya 1969 § for 1-D; no 3-D theorem exists as stated) |
| 2-D global regularity | **CITED** (not in-tree) | Ladyzhenskaya (1969), Fujita–Kato (1964): H¹ data, finite-time blow-up impossible in 2-D. In-tree we hold the CRITICALITY ladder only (`Navier.Analysis.UnifiedDimCriticalityBridge.ns_criticality_ladder`: d=2 is L²-critical) — no formalized 2-D global theorem in the repo |
| steady viscous triviality (torus, unforced, ν>0) | **FORMALIZED** (lattice form) | `lattice_steady_ns_trivial`; continuum torus version follows the same energy identity and is standard (no nonzero steady H¹ solution of unforced NS on the torus) |
| Beltrami ⟹ L = 0 | **FORMALIZED** | `beltrami_lamb_zero` |
| exact per-mode Pythagorean split | **FORMALIZED** (mode layer) + measured (Python) | `modeHodge_pythagoras` / `harmonic_class.py` (P) property, DEC cross-check §4 |
| Type-I self-similar blow-up non-existence (finite energy, forward/backward) | **CITED** (not in-tree) | Nečas–Růžička–Šverák (1996), Tsai (1998): nontrivial discretely/continuously self-similar finite-energy blow-up profiles are excluded — so the collapse-class survivors of §6 must be Type-II / locally-unbounded-in-L³ shapes; this is literature, not our proof |
| harmonic_class σ-constant class floor `√I(νλ + c/λ)` | **CARRIED** from HODGETOOLS-1213 | f12bf32, `test_harmonic_class.py` 11 passed |

## 8. Corrections made this lane (falsified-claim ledger rows)

1. **"Shear flows have L = 0 pointwise"** — FALSE as stated; unidirectional
   shear has `(u·∇)u = 0` (defect zero) and `L = ∇(f²/2) ≠ 0` (a gradient).
   The Lean corollary states the correct pair
   (`unidirectional_shear_advective_zero` + projector kills the gradient).
2. **"2-D embedded flows have L classically a gradient"** — FALSE for general
   2-D flows: `curl L = −(u·∇)ω ≠ 0` in general; true iff the vorticity is
   transported (`ω = Ω(ψ)`). Measurement: `embedded_2d_stream_general`
   F = 1.513 ≠ 0; steady subclass F = 0.
3. **topo/hodge wire format** — `mode:"simplices"` is rejected
   (`unsupported_mode:simplices`; explicit-complex spelling is
   `mode:"explicit"` or omit the key), and `edge_flow` must cover the FULL
   closed 2-skeleton edge set (bonds + face diagonals; 1296 at N=6), not the
   bond set. Two receipts: `124c8a11b1e44288` (rejected), `7ca6871729e04045`
   (ok).
