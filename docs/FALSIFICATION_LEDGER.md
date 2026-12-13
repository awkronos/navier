# Falsification ledger

Ledger initialized: **2026-07-14**
Research program baseline (initial contract commit):
**81448ed3e488b8b7d357ce430d52df4434f0c9cd**

This ledger records failed claim classes and boundary mistakes, not failed
people or papers. A published theorem remains valid in its stated scope even
when a stronger use of it is killed. Entries are never deleted; a repaired,
strictly narrower successor links back to the original ID.

Statuses:

- **RED:** the stated universal/inferential claim has a counterexample or
  direct logical/source contradiction.
- **DECOMPOSED:** the claimed route is only conditional; a named lower residual
  remains.
- **QUARANTINED:** the claim concerns a different model/domain/solution class
  and lacks a transfer theorem.

Table columns map one-to-one onto the six entry-protocol fields below:
quantified claim, route · dependency node, date · revision · witness,
witness class, smallest repaired statement (Consequence + Permitted
successor), and successor links. Witness classes:

- **M** — the witness refutes the mathematics (a counterexample to the stated
  universal claim);
- **I** — the witness refutes an inference, attribution, or misreading of
  scope; the underlying mathematics stands in its own scope;
- **T** — the witness shows only that a model transfer is absent; neither
  model is refuted.

## Initial ledger

Dates and revisions: every entry in this table was opened at ledger init
(2026-07-14, baseline `81448ed`) unless its witness cell names a different
revision; the witness cell then also names the primary source or command
that checks the claim.

| ID | Status | Claim tested (exact quantified form) | Route · dependency node | Falsifier or audit witness (date · revision) | Witness refutes | Consequence | Permitted successor | Supersessions / links |
|---|---|---|---|---|---|---|---|---|
| F-001 | RED | The smooth energy identity alone controls a scale-critical norm | universal scaling barrier · P3; test T-001 | Under \(u_\lambda=\lambda u(\lambda x,\lambda^2t)\), energy scales as \(\lambda^{-1/2}\) while a critical norm scales as \(\lambda^0\) | M | No scale-uniform critical inequality can be obtained from energy size alone | Add a named exact-structure or geometric estimate and retest | Formal side REALIZED (`c411f27`): `Navier.EnergyObstruction.energy_not_scale_coercive` certifies the obstruction kernel-clean |
| F-002 | RED | Energy cancellation plus generic harmonic-analysis estimates suffice for global regularity — i.e. every argument that uses only properties of the bilinear form preserved under Tao-admissible averaging settles global regularity | positive-route gate · P8; tests T-003/T-007 | [TAO2016]: the averaged bilinear equation preserves those coarse properties and admits finite-time blowup | M | Any decisive positive estimate must distinguish the exact Navier–Stokes bilinear symbol | State the discriminator and show failure under Tao averaging | Gate restated in `BARRIERS.md` §3 and `ATTACK.md` §3 |
| F-003 | RED | A continuation criterion is itself an unconditional route payload — "if \(N(u)<\infty\) then continue" supplies the bound | R1 endpoint · P6 | Logical normalization: "if \(N(u)<\infty\), then continue" does not prove \(N(u)<\infty\) | I | Serrin/ESS remain bridge results, not R1 closure | Prove the norm from strictly lower hypotheses | — |
| F-004 | DECOMPOSED | Banach contraction gives arbitrary-large-data global existence | R2 fixed point · P4 | [KATO1984], [KOCH_TATARU2001]: these mechanisms obtain local large-data or global small-data control | I | FixedPointBanach may close local wiring only | Produce an interval-independent large-data gain not based on assumed smallness | — |
| F-005 | RED | CKN partial regularity proves that every suitable solution is smooth | R9 weak-to-smooth · P7 | [CKN1982]: CKN controls the parabolic size of the singular set; it does not show the set is empty | I | Partial regularity cannot inhabit FeffermanA | Add a quantitative all-cylinder exclusion theorem | — |
| F-006 | RED | Leray weak existence proves Fefferman alternative A | R4/R9 · P5 | [LERAY1934]: A requires globally smooth velocity and pressure; Leray supplies a finite-energy weak solution | I | Weak existence is a lower producer only | Prove weak-to-strong regularity for every admissible smooth datum | — |
| F-007 | RED | Weak nonuniqueness proves Fefferman C or D | R11 exact breakdown · P0 | [BUCKMASTER_VICOL2019], [ALBRITTON_BRUE_COLOMBO2022]: nonuniqueness is not nonexistence of every global smooth physically reasonable solution; the solution/force classes also require an exact audit | I | These papers mark a weak-category boundary, not a problem-statement breakdown witness | Construct an exact C/D datum and force and prove the stated nonexistence | Forced C/D later inhabited independently (`ConstructedBreakdown.wholeSpaceBreakdown`); the ledger entry still bars citing the nonuniqueness papers as the witness |
| F-008 | QUARANTINED | A periodic global theorem automatically proves the whole-space theorem | transfer · P0 (domain clauses) | [FEFFERMAN2000] states B and A as distinct alternatives with different domains | T | No B-to-A coercion is admitted | Supply a theorem transporting all data, pressure, decay, and energy properties | Partial successor landed 2026-09-16: `Navier.Transfer.LatticeExtensionTransport` (`OPEN_FRONTIER_MAP.md` lattice→whole-space row); declared residual `MildSelfMapTransport` discharged 2026-10-20 (free-heat `X¹` feed; `Navier.Transfer.MildSelfMapTransport`, spine TR41 2026-10-21); remaining nonlinear-source per-time `X¹` budget-priced by `Navier.Transfer.MildSelfMapDefectBudget` — no full transport claim yet |
| F-009 | RED | Polya EnergyMethod is a formal PDE energy theorem — i.e. the catalogue entry can be consumed as an energy estimate | infrastructure mislabel · P5 | Its live theorem concerns finite additive energy and small difference sets | I | Name similarity cannot supply P5 | Formalize a new kinetic/local-energy theorem with the correct integral domain | — |
| F-010 | RED | Polya DyadicDecomposition supplies Littlewood–Paley theory — i.e. the catalogue entry provides frequency projections and Besov estimates | infrastructure mislabel · P3/R5 | Its live theorem is dyadic pigeonholing for a finite set of natural numbers | I | It cannot build R5 frequency projections or Besov estimates | Add genuine Fourier projection/paraproduct infrastructure | — |
| F-011 | DECOMPOSED | Instantaneous analyticity alone prevents finite-time singularity | R8 analyticity · P6 | [FOIAS_TEMAM1989]: known Gevrey estimates are conditional/local and their radius bounds can depend on quantities that may diverge | I | Analyticity is a diagnostic unless its radius inequality closes noncircularly | Prove a positive radius bound from lower exact-structure control | — |
| F-012 | RED | A large finite numerical survey proves a universal regularity or blowup statement | R10 certified computation · evidence tier; test T-006 | Finite samples do not cover arbitrary smooth data or unresolved arbitrarily small scales | I | Numerical results remain observation-only | Give interval certificates, a compact finite-cover theorem, and an analytic tail bound | Successor target recorded in `NS5-SOLVER-FINDINGS.md` §6 (`interval_cert`/rustfftw route) |
| F-013 | RED | Weak convergence of approximate solutions passes the quadratic term automatically | R4 compactness/rigidity · P7; test T-004 | The product \(u_n\otimes u_n\) needs strong convergence or explicit defect control; weak convergence alone is insufficient | M | R4/R9 compactness must expose pressure and nonlinear defects | Prove strong local compactness or carry and eliminate a defect measure | Partial successor landed 2026-09-16 (`e655a44`, W7O-NV2): `Analysis.GalerkinEnergyBudget` budgets the Riesz–Kolmogorov/Aubin–Lions input; named residual is the `hprojectedWeak` commutator carry (`OPEN_FRONTIER_MAP.md` Galerkin modal compactness row) |
| F-014 | DECOMPOSED | A vorticity-direction criterion shows the direction condition is dynamically automatic | R3 vorticity geometry · P8; test T-002 | [CONSTANTIN_FEFFERMAN1993] supplies a conditional geometric criterion, not a derivation of its hypothesis for every datum | I | R3's first residual is the dynamical coherence estimate (still open at current source: `ATTACK.md` R3 marks automatic coherence **open-residual**) | Derive coherence on the high-vorticity set from the exact evolution | — |
| F-015 | RED | Fefferman C/D are defined as zero-force blowup statements | R11 target statement · P0; test T-007 | [FEFFERMAN2000]: the official C/D statements quantify an admissible smooth force and conclude absence of a global physically reasonable solution | I | Do not replace the official target by a narrower paraphrase | Treat zero-force breakdown as a stronger optional subroute; retain force in the exact target | — |
| F-016 | RED | The official wording of C/D specifically requires a finite-time blowup profile | R11 target statement · P0; test T-007 | [FEFFERMAN2000]: the official conclusion is nonexistence of a global solution satisfying the listed clauses; it does not prescribe a profile/mechanism | I | A local-theory equivalence is not assumed without proof | Prove any equivalence as a separate bridge, or use the exact nonexistence conclusion | — |
| F-017 | QUARANTINED | Blowup for Tao's averaged equation is blowup for Navier–Stokes | transfer · P8; test T-007 | [TAO2016]: the averaged bilinear operator is different from the exact Leray-projected nonlinearity | T | Averaged blowup is an obstruction to generic positive arguments only | Prove an exact-symbol embedding before any C/D use | — |
| F-018 | RED | A compiling endpoint wrapper establishes scientific closure when its payload is assumed or axiomatized | evidence discipline · all routes | Dependency/axiom inspection distinguishes a checked implication from realization of its premise | I | Wrapper progress is wiring and keeps frontier status unchanged | Supply the lower payload and rerun raw axiom/dependency audits | — |
| F-019 | QUARANTINED | A two-dimensional, axisymmetric, bounded-domain, hyperdissipative, or Euler theorem can be reported as A | transfer · P0; test T-007 | At least one load-bearing dimension/domain/dissipation/nonlinearity field differs | T | Model results remain benchmarks | Prove a field-by-field transfer theorem to the exact whole-space equation | Upstream unforced Euler breakdown `Euler.euler_breakdown_R3` (`OPENAI2026_EULER`) re-verified 2026-09-13: settles the Euler model only; `BARRIERS.md` §5 quarantine stands |
| F-020 | RED | Source grep, status prose, or a registry boolean is sufficient proof evidence | evidence discipline · all routes | Such text can be stale or disconnected from theorem dependencies; only native compiler/axiom output checks the formal artifact | I | Status cannot mint closure | Bind fresh native output to the exact revision and declaration | — |

### Notes

- F-033 verifier half LANDED (2026-12-13, lane `CELLATTACK-1213`): the
  estate-side independent interval checker for the fifteen-field
  `CellSystemCondition` now exists as `solver/interval_cert/cell_system/`
  (128-bit Arb via python-flint, sound disjointness-based verdict law,
  precision ladder 64–256, exact-rational parsing, sha256 byte-binding,
  17-test battery incl. planted-violation negative controls). It verifies
  the certificate MATH, not their bytes (no license; zero code copied) —
  the F-033 successor gate's "independent interval re-verification" leg is
  buildable the day bytes appear. Witness attack outcome is the exact
  decidable residue: at the published pins the field web forces
  coerciveL2 ≥ 16.667, coercivePin ≥ 129.099, gapSize < 0.06,
  sizeBound ≤ 0.04413, supBound < 0.09994, profile energy I ≥ 9.99e-3
  with defectMax ≤ 2.65e-3 and targetGap ≤ 3.42e-4
  (`python3 -m cell_system.attack_scalar`, `chain.json` in
  `reports/receipts/2026-12-13-cellattack-1213/`). Single-mode shear on the
  periodic surrogate measures defect L2 ≥ 0.1 at that energy — a
  factor-38 wall growing k²: the class is excluded as a witness source;
  next armed attack is the Beltrami/Euler-stationary family
  (advection–Laplacian cancellation) swept against these exact targets via
  `physics/fluid` reactor nodes (route proven live at the pin: job
  `685351ab411843a2`). Native A/B statuses unchanged; no estate
  declaration may cite their head as witness (F-033 stands as written).

- F-033 Beltrami sweep LANDED (2026-12-13, same lane, follow-up): the
  armed next attack executed. `cell_system/attack_beltrami.py` proves the
  sigma-modulated Beltrami/ABC class (curl psi = kappa psi, P[(psi.grad)
  psi] = 0 exactly) CANNOT satisfy the certificate web at the published
  pins: the class's defect-per-energy factor K(kappa) =
  sqrt(Omega^2 + (nu kappa^2 + c)^2)/kappa has infimum 3.689 over ALL
  kappa > 0, while substituting the verifier's own chains (size >=
  L2*defect/(1-tl); nontrivial: I >= 4 size^2/w) gives a SCALE-FREE
  closure ceiling K <= sqrt(w)(1-tl)/(2*L2min) = 0.02605 — a factor-141
  wall at the favourable end c = 1/2 (their -zeta leg makes c >= 1; the
  wall grows a fortiori), and the wall survives the large-period
  localization limit (sigma-derivative leg -> 0 leaves K >= 2*sqrt(nu*c)
  = 1.414, still 54x the ceiling). Mints at lattice modes m=1,2,3 through the
  full verifier: FAIL with measured defect 0.65/1.27/1.90 vs the
  2.60e-3 budget (250x/490x/733x), the failing clause chain confirmed
  clause-by-clause (defect_l2 carries the wall; small_second/third,
  stiff_inclusion, adjoint_inclusion fire as the web's own couplings;
  nontrivial passes at the target energy — the wall is the defect, not
  the energy). Surrogate leg declared (unit-cell certificate domain;
  y.grad absorbed by the frame data; envelope band-limiting law in the
  module docstring; m>=2 aliases at 4-point grids — envelopes enlarged
  accordingly). Reactor route check: `physics/fluid` job
  `323695a95f1641f2` state ok (16x16 Beltrami-slice, steps 16; LBM
  energy ratio 4.04 — the 16-point Lattice-Boltzmann box is NOT the
  Beltrami continuum, kept only as route evidence). Terminal residue:
  the whole published web is unsatisfiable by ANY profile whose nonlinearity
  is killed by Beltrami cancellation; the remaining unfalsified structure
  is profiles with PARTIAL advection cancellation whose Laplacian arm is
  balanced by nonlinear self-interaction (Taylor-Green-class triads).

- F-033 triad sweep LANDED (2026-12-13, same lane, second follow-up):
  the armed Taylor-Green sweep EXECUTED and the answer is a LAW, not a
  margin: the Leray-projected advection is skew-adjoint
  (<W, P[(W.grad)W]> = 0 for EVERY divergence-free sigma-periodic L2
  profile, ANY mode content; measured pairing -4e-18 at grid 12), so
  retained nonlinear flux contributes EXACTLY ZERO to the
  defect/energy budget — it redistributes energy among modes but can
  never balance the Laplacian arm. Chaining the sigma-period energy
  identity (nu*||grad W||^2 +/- (1/4)||W||^2 <= ||W||*defect) with the
  web's own corner (L2 >= 50/3, rowBound >= 81.646 AB floor, weight
  39/50) bounds the class-wide defect-per-energy factor:
  inf over continuous kappa = 2*sqrt(nu*1/4) = sqrt(nu) = 1.0 = 38x the
  closure ceiling 0.02605; TG2D (kappa^2=2) 61x; Dorrejee-Soward helicity
  triad 72x; lattice 2pi floor 240x. Mints at m=1..3 for BOTH subfamilies
  through `python3 -m cell_system` (self-consistent tightest corner:
  size ~ 3.6e-4*50/3/(1-tl), periodMax S_bar 0.36, pin 130 per the
  AB-IMPROVE D1 law) FAIL on EXACTLY ONE CLAUSE - certificate:
  defect_l2 - at wall factors 61-201x against the ceiling, matching the
  closed forms to three digits (61.1 vs 61.07, 72.0 vs 72.02). The rank-1
  prepruner (gate i, defectBound < 1/2000) fires at 48x before minting,
  and the lattice confirms the law dynamically: TG2D reactor node
  (job `32e113971be645ce`, Mach 0.1, tau 0.9, 16 steps; two typed
  supersonic rejections first) dissipates to energy ratio 0.262 vs the
  pure-diffusion prediction 0.268 — 2%: the nonlinear flux moves energy
  between modes while contributing EXACTLY ZERO to the budget, dynamics
  matching the pairing identity.
  AB-IMPROVE handoff (docs/ab-search-space-1213.md, ef7cca5) folded in:
  (u,R) reduction, D1 pin law, S_bar period, corner ceilings.
  SURVIVING REGION ANSWER: none inside L2 x sigma-periodic at nu = 1
  (feasibility would need nu*s <= 1.7e-4); the ONLY unfalsified structure
  is the published (1+|y|)^{-1} tail class, where ||W||_L2 = infinity
  and the energy identity is inapplicable — that is the regime of the
  TEN BRIDGE PREDICATES (ABSchemaAnalysis/CellLayerBreakdownCompose
  slots), a Lean-side target, not a numeric-mint target: the numeric
  search space for an unforced witness on the published pins is now
  EXHAUSTED at the L2 level. Native A/B unchanged.

- F-001 formal side REALIZED (2026-07-14, `c411f27`):
  `Navier.EnergyObstruction.energy_not_scale_coercive` proves the obstruction
  kernel-clean — a rescaling whose `L²` energy is arbitrarily small while its
  scale-critical `L³` mass stays fixed and positive. The entry remains RED: it
  records that energy alone cannot control the critical quantity, which the
  theorem now certifies rather than refutes.

## Integration audit additions

| ID | Status | Claim tested (exact quantified form) | Route · dependency node | Falsifier or audit witness (date · revision) | Witness refutes | Consequence | Permitted successor | Supersessions / links |
|---|---|---|---|---|---|---|---|---|
| F-021 | RED | A periodic B/D contract may constrain velocity but omit pressure periodicity | B/D surfaces · P0; test T-007 | 2026-07-14 audit at formal-source revision `528ff6f4fa06d7ea4dcebbd308eaee2d5dfcb07f`; Fefferman's official erratum explicitly adds \(p(x+e_j,t)=p(x,t)\) | I | Any future B/D surface or validator must require periodicity of both fields | Add adversarial contract tests that reject a velocity-only periodic surface | `PeriodicClassicalUniqueness` consumes periodic velocity **and** periodic pressure (`RESULT_MAP.md`) |
| F-022 | RED | The datum-uniform restart engine `HorizonIndependentRestart N` (step `h = h(ν, M)` chosen before the datum) is a strictly weaker, classical continuation leaf of crown A for `N = bkmVorticityControl` or `N = preterminalEnergyControl`, the hard content residing in the a priori leaf | A consumer · `CriticalControlDecomposition` continuation leaf, `RestartPaste.HorizonIndependentRestart` | 2026-09-22 · branch `m/ns-0922` from `ed433e8` · `Analysis.ContinuationScaleSelfImprovement.normalizedContinuation_iff_arbitraryStep`: for every `ZoomMonotone N` the datum-uniform leaf is EQUIVALENT to continuation by every step length `L` (zoom in by `μ = L/δ + 1`, step `δ`, zoom out: extension by `μ²δ ≥ L`); `bkmVorticityControl_parabolicScaled` (exact zoom invariance) and `preterminalEnergyControl_parabolicScaled_le` (energy scales by `λ⁻¹`) instantiate it (`arbitraryStep_bkm_of_horizonIndependentRestart`, `arbitraryStep_energy_of_horizonIndependentRestart`); strict axioms | I | The two datum-uniform restart leaves each assert that every admissible solution with finite control extends to every longer horizon — not strictly weaker than the crown's continuation content (B9a(ii)); they cannot be discharged by a classical continuation criterion, whose restart length depends on a datum Sobolev budget | Datum-dependent order: `CriticalControlDecomposition.DatumContinuationFromCriticalControl` / `RestartPaste.DatumHorizonIndependentRestart` (step chosen after the datum; the zoom changes the datum, so the self-improvement does not apply), consumed by `wholeSpaceGlobalRegularity_of_local_datumContinuation_apriori` and `ContinuationScaleSelfImprovement.wholeSpaceGlobalRegularity_of_localAtOne_bkmAtOne_datumRestart` | The old datum-uniform consumers remain as corollaries (`datumContinuation_of_normalizedContinuation`, `datumRestart_of_horizonIndependentRestart`) |
| F-023 | ROUTE NOTE (static witness; not kernel-checked) | A restart engine for `RestartPaste.DatumHorizonIndependentRestart bkmVorticityControl` can be driven by the restart slice `u T₀` alone: a smooth divergence-free finite-energy slice with bounded vorticity has finite Wiener norm `‖𝓕(u T₀)‖_{L¹}`, so the Wiener local theorem (`WienerLocalClassical`, horizon `ν/(10⁶(‖a₀‖²+1))`) restarts it with a step fixed by `(ν, u₀, M)` | A continuation leaf · `RestartPaste.DatumHorizonIndependentRestart`, `WienerLocalClassical` | 2026-09-23 · branch `m/ns-0922` at `f258f5c` · static witness (paper): disjoint unit bumps at separated centres `x_k` carrying `k⁻¹ curl(φ(x-x_k) cos(k x₁) e₃)`: smooth, divergence free, `Σ k⁻² < ∞` energy, vorticity `O(1)`, Fourier `L¹` mass `≳ Σ k⁻¹ = ∞` | M (static carrier only) | A slice-only restart engine fails; the witness is a static field, not a solution slice reached from a Schwartz datum, so it does NOT refute the dynamical restart leaf | Restart must use the solution history: (U) uniqueness inside the `SolvesBefore` class, (P) a T-uniform subcritical bound `‖u t‖_{H^s}`, `s > 3/2`, from `(ν, u₀, M)`, (L) local existence from `H^s` data landing in `SolvesFrom`; or restate the continuation/a-priori leaves over a regular solution class (the crown itself is existential and unaffected) | F-022 |
| F-024 | FAITHFULNESS FINDING (decomposition, not crown) | The critical-control decomposition of crown A (`CriticalControlDecomposition.wholeSpaceGlobalRegularity_of_local_datumContinuation_apriori`, `ContinuationScaleSelfImprovement.wholeSpaceGlobalRegularity_of_localAtOne_bkmAtOne_datumRestart`) asks of its leaves only what the existential crown needs | A consumer · `APrioriCriticalControl`, `DatumContinuationFromCriticalControl`, `NSBKMUniformVorticityAprioriAtViscosityOne`, `RestartPaste.DatumHorizonIndependentRestart` | 2026-09-23 · `m/ns-0922` · audit: both leaves quantify over EVERY `SolvesBefore` solution from a Schwartz datum; that class (smooth, `L²` slices, energy ≤ initial, no dissipation integral, no decay of `∇u`/`p`) is `L∞_t L²_x`, supercritical at spatial infinity, and uniqueness in it is not known (the Fourier energy flux need not vanish at infinite frequency; weak–strong needs the dissipation integral). A pathological class member with infinite vorticity supremum would make the a priori leaf false while the existential crown `WholeSpaceGlobalRegularity` is untouched | I (quantifier audit; no witness constructed) | The universal leaves carry a hidden uniqueness burden (U) absent from the crown | Primary route restated over the regular class `ClassDecomposition.RegularOnCompacts`: `ClassDecomposition.wholeSpaceGlobalRegularity_of_local_datumContinuation_apriori_R`, local existence discharged (`WienerRegularity.localClassicalExistenceIn_R`), crown reduction `WienerRegularity.wholeSpaceGlobalRegularity_of_R_leaves`; `ClassDecomposition.aprioriR_of_apriori` (old a priori ⇒ R a priori). The R continuation leaf is NOT implied by the old one (it must return an R-solution): incomparable, weaker input and stronger output | Old consumers retained; F-023 |
| F-025 | ROUTE NOTE (static witness; paper-level, not kernel-checked) | Fourier-side (Wiener) log-Sobolev bound `∫|ξ||û(ξ)| dξ ≤ C y (1 + log(1 + Y/y) + log(1 + E/y))` with `y = ‖ω‖∞`, `Y = ‖Λ³u‖₂`, `E = ‖u‖₂²`, proposed as the rate bound feeding `DampedThresholdGronwall.threshold_gronwall_uniform` on the R-restart route | A continuation leaf · `RegularRestart.DatumHorizonIndependentRestartR bkmVorticityControl`, item 2 of the (P) plan | 2026-09-23 · branch `m/ns-0922` at `b112376` · static witness (paper): `N` well-separated translates of one divergence-free bump whose Fourier support lies in a fixed annulus, with phases chosen so that `∫|Σₖ e^{-2πiξ·xₖ}| |ξ||φ̂(ξ)| dξ ≳ √N`: `y ≍ 1`, `E ≍ N`, `Y ≍ √N`, so the right side is `O(log N)` and the left side `≳ √N` | M (static carrier only) | The Wiener-norm form of the log inequality is false: `‖ω‖∞` does not control Fourier `L¹` mass in a fixed frequency band. The witness is a static field, not a solution slice; it does NOT refute the physical-side bound on `‖∇u‖∞` | Use the physical-side inequality `‖∇u‖∞ ≤ C y (1 + log(1 + Y/y) + log(1 + E/y))` via Littlewood–Paley block kernels (the multiplier `ξξ/|ξ|²·ψ(ξ/2ʲ)` has a Schwartz kernel whose `L¹` norm does not depend on `j`), proved together with the damped `H³` inequality on the item-6 constructed solutions (every Sobolev order) and transferred to `u` by `RestartUniqueness.uniqueness_from` (orchestrator decision (b), 2026-09-23) | F-023 |
| F-026 | DECOMPOSED | The classical BKM continuation theorem [BKM1984] supplies `RestartPaste.DatumHorizonIndependentRestart bkmVorticityControl` on the full `SolvesBefore` class (joint smoothness, finite-energy slices, datum-level energy inequality) | A consumer · third input of `ContinuationScaleSelfImprovement.wholeSpaceGlobalRegularity_of_localAtOne_bkmAtOne_datumRestart` | 2026-09-22 · branch `f/ns-restart-0922` from `d9086f9` · scope audit: the classical theorem is stated on a class carrying a Sobolev budget and time continuity in it, and its restart agreement clause is Kato uniqueness in that class; `SolvesBefore` carries neither (a jointly smooth evolution with finite-energy slices need not be `L²`-continuous in time: a bump translated to infinity as `t ↓ 0`, extended by zero), so the full-class restart contains `Analysis.ClassRestartDecomposition.FullClassRestartUniqueness` (`restartUniquenessIn_trivial_iff`), a weak–strong uniqueness statement in the finite-energy smooth class that no cited theorem supplies | I | The inference "[BKM1984] ⟹ restart on `SolvesBefore`" has an unfilled uniqueness/budget gap; the leaf itself is not refuted (no smooth finite-energy non-unique solution is exhibited) | Class-threaded leaves: `Analysis.ClassRestartDecomposition.wholeSpaceGlobalRegularity_of_classBudgetRestart` consumes `LocalExistenceIn C`, `APrioriCriticalControlIn C bkmVorticityControl`, `BudgetLocalExistenceIn C B`, `BudgetPropagationIn C B bkmVorticityControl`, `RestartUniquenessIn C` for a `SolutionClass C` of the prover's choosing (intended `C([a,b); H^s)`, `B = ‖·‖_{H^s}`); pressure agreement on the open overlap is derived (`pressure_eq_of_velocity_eq_interior`); at `trivialClass` the threaded leaves are the existing ones (`localExistenceIn_trivial_iff`, `aPrioriCriticalControlIn_trivial_iff`, `datumContinuationIn_trivial_iff`); strict axioms | Refines F-022's datum-dependent order; the full-class endpoint remains as the `trivialClass` instance (`wholeSpaceGlobalRegularity_of_local_datumContinuation_apriori_viaClass`) |
| F-027 | RED | Schwartz class persists for smooth finite-energy whole-space Navier–Stokes solutions, so `BKMLogBootstrap.SchwartzSlicedSolution` ("slices are Schwartz fields") is the regularity frame of the `H³` energy method (its docstring: persistence "is standard") | carrier · brick (g) `H³` budget; class instantiation of `ClassRestartDecomposition` | 2026-09-22 · branch `f/ns-restart-0922` · primary sources: Dobrokhotov–Shafarevich 1994 (Math. Notes 55): if `u(t)` decays faster than `|x|^{-4}` then `∫ uᵢuⱼ dx = c(t) δᵢⱼ`; Brandolese 2004 (Math. Ann. 329, arXiv 2003-04-28): the `|x|^{-4}` rate is attained at positive times for generic data — Schwartz decay is lost instantly unless the momentum-flux matrix stays isotropic | M | The Schwartz-sliced class is generically empty at positive times, so `LocalExistenceIn (sliceClass (∃ s : SchwartzVelocity, ⇑s = ·))` is false for generic data; the repository `H³` carriers `sobolevH3NormSq`, `biotSavartLogInequality`, `exists_fderivSupBound_of_sobolevH3` are Schwartz-only static inequalities (valid as stated) and cannot instantiate the class leaves slice-wise | An `H³` budget on general smooth fields (`∑_{n<4} ∫ ‖Dⁿv‖²` with integrability in the class, time continuity in the class law) and the same inequalities re-carried there; `SchwartzSlicedSolution` retained only for the isotropic-momentum subclass | Blocks the `C = C([a,a+L); H^s)` instantiation of F-026 until the general-field carrier exists |
| F-028 | RED | The classical BKM continuation criterion [BKM1984] supplies a restart step uniform in the horizon (`∃ δ ∀ T`, the order of `DatumContinuationFromCriticalControl` / `RestartPaste.DatumHorizonIndependentRestart` / `ClassRestartDecomposition.DatumRestartIn`) | A consumer · continuation leaf quantifier order | 2026-09-22 · branch `f/ns-restart-0922` · the BKM Grönwall bound `‖u(t)‖_{H^s} ≤ ‖u₀‖ exp(C∫₀ᵗ(1 + ‖ω‖_{L²} + ‖ω‖_∞(1 + log⁺‖u‖_{H^s})))` has a constant growing with `t` through `1 + ‖ω‖_{L²}` even under `∫‖ω‖_∞ ≤ M`; the classical order is `∀ T̄ ∃ δ ∀ T ≤ T̄` | I | A horizon-uniform step is a non-classical strengthening of the continuation input; asking it of a prover asks more than BKM proves | `Analysis.ClassRestartLocallyUniform`: `LocallyUniformContinuationIn`, `LocallyUniformRestartIn`, `BudgetPropagationLocallyUniformIn` (`K = K(ν,u₀,M,T̄)`); the composition `wholeSpaceGlobalRegularity_of_localIn_locallyUniform_aprioriIn` uses one chain with steps `δ ⌈T⌉₊` (unbounded since a bounded chain has steps ≥ the minimum of finitely many positive `δ k`; chain assembly in `wholeSpaceGlobalRegularity_of_chain_aux`); horizon-uniform leaves imply the locally uniform ones; strict axioms | Refines F-022/F-026; endpoint `wholeSpaceGlobalRegularity_of_classBudgetRestart_locallyUniform` |
| F-029 | RED | Some `GalerkinBasisFamily` satisfies the curl-projection commutation `∀ m u, curl (P_m u) = P_m (curl u)` — the satisfiability the docstring conjecture at `curl_proj_sq_le_of_commutes` / `curl_proj_converges_of_commutes` denied in prose only (registry NAVIER-01, "argued 2026-09-02, lane NAVIER2; not yet mechanized") | route kill · R9 Galerkin structure via curl eigenfields; P5 Fourier symbol (test class near T-003: exact-symbol input, not a packet family) | 2026-09-29 · branch `lane/W30-NGB1-0929` (base a6ae589) · kernel-checked: `not_forall_curl_commutes` | I (the quantified claim itself is false; the witness is a theorem, not a sample) | Commutation at `m = 1` plus `proj_basis` forces the first mode to be a `curl` eigenfield (`curl w₀ = λ • w₀`); divergence-freeness turns two curls into `Δ w₀ = −λ² w₀` (`curlCurlSchwartz_eq_neg_laplacian`); on the complexified Euclidean model the Schwartz Fourier symbol `∂_m ↦ 2πi·⟪ξ, m⟫` gives `(λ² − 4π²‖ξ‖²) • 𝓕(euclModel w₀) ξ = 0` pointwise; the vanishing set is the complement of the sphere `‖ξ‖ = |λ|/(2π)` (radius 0 when λ = 0 — the harmonic case is covered by the same argument), whose closure is everything (`mem_closure_norm_ne`); continuity of `𝓕(euclModel w₀)` plus `closure_minimal` forces it identically zero; `FourierPair.fourierInv_fourier_eq` and injectivity of `euclModel` give `w₀ = 0`, contradicting `⟪w₀, w₀⟫ = 1` | `Analysis.GB_CurlEigenfieldObstruction`: `eq_zero_of_modelLaplacian_eq_neg_smul`, `eq_zero_of_curl_eq_smul`, `first_mode_not_curl_eigenfield`, `not_forall_curl_commutes` (strict axioms `[propext, Classical.choice, Quot.sound]`); repairs the two `GalerkinBasis.lean` docstrings; the live route for `curl_proj_converges` stays the structural `GraphDense ∧ CurlStable` ordering (stability, not commutation); conditional statements keeping the commutation hypothesis (`curl_proj_sq_le_of_commutes`) retain their kernel status — their antecedent is now provably false for every family |

<!-- W19 fold 2026-09-24: rows authored 2026-09-22 on branch f/ns-restart-0922 as F-023/F-024/F-025 collided with the published m/ns-0922 rows already on main at those IDs; landed as F-026/F-027/F-028 with cross-references renumbered accordingly. -->
| F-030 | RED | The restart-interface source premise \(H : \forall x : \text{ActualLinkedBox}\;\nu\;T\;(2\,\text{restartRadius}\;u_0)\,(2\,\text{restartRadius}\;u_0),\ \text{SourceL1X1}\;T\,(\text{everywhereRawRepresentative}\;\nu\;T\;x.1)\) follows from membership in the general completed \(L^\infty_tX^{-1}\cap L^1_tX^1\) box | whole-space restart mild interface · premise \(H\) of `WholeSpaceRestartMildInterface` (and `ContinuousLeiLinMildAssemblyLeaves` sites) | `Navier/Analysis/SourceL1X1ShellFalsification.lean` constructs the shell cascade `uu a`; `Navier/Analysis/SourceL1X1BoxFalsification.lean` proves its time-section measurability and summable \(X^1\) budget, lifts it with `actualLinkedOfRaw`, proves the raw/canonical representative equality through `everywhereXm1TimeSlot_eq` and `nested_ae_eq_of_toXm1TimeSlot_eq`, and concludes `not_forall_actualLinkedBox_sourceL1X1 : ∀ ρ>0, ¬ ∀ x : ActualLinkedBox 1 1 ρ ρ, SourceL1X1 1 (everywhereRawRepresentative 1 1 x.1)`; candidate carries an explicit `#print axioms` receipt target; canonical Studio gate remains required | M | The exact universal premise is false at \((\nu,T)=(1,1)\) for every positive radius. The witness is a completed general-box trajectory, not a Navier–Stokes solution, so this does not refute actual dynamics or crown A. Constant-Fourier suppliers remain valid for their scoped fields | Use the proved scoped replacement `LinkedBoxX2Carrier.boxX2_sourceL1X1_of_hv`: `ActualLinkedBoxX2` carries the integrated \(X^2\) budget and the theorem retains continuity of its gated representative as an explicit hypothesis. `ActualLinkedBoxX2ContRep` packages a continuous pinned representative, and `ContRepPinProdAe` closes its zero/constant product-a.e. pins, but source-bound transport to that representative remains an honest residual. Keep the original general-box theorem conditional | — |

| F-031 | RED (necrotic-prune receipt; the falsification itself is logged at `OPEN_FRONTIER_MAP.md` row 39) | The downstream Madelung-route surface family — scalar complex phase, spinor decoder, residual primitives, unit-vortex zero-set lift, topology-change, acoustic splats — still carries live obligations for the lift route | Madelung route · decoder-level lift of the ε = ν₀/16 small-data class onto `Navier.Problem`'s carrier | 2026-10-05 · branch `rv7/navier-hygiene-1005` · retained kernel witness: `Navier.Analysis.MadelungDecoderCurlObstruction.no_scalar_madelung_initial_lift_of_rotational_data` (falsified 2026-09-11, `OPEN_FRONTIER_MAP.md:39`) | M — the quantified route claim is false; the decoders' local mathematics stands in its own scope, so the certificates are kept | Six umbrella-only files pruned as necrotic: `Analysis/ComplexPhaseMadelung.lean`, `Analysis/MadelungResidualPrimitives.lean`, `Analysis/MadelungSpinorDecoder.lean`, `Analysis/QuantumVortexTopologyChange.lean`, `Analysis/UnitVortexZeroSetLift.lean`, `Analysis/AcousticSplats.lean` (zero non-umbrella consumers at prune time; no audit or `#print axioms` row cited their declarations; the `docs/QUANTIZATION_REGULARITY_WICK.md` fold-catastrophe section was rewritten to cite this receipt) | The transport obligations `{PDE, forcing, energy class}` live on in the whole-space `ScaledCutoff` family per row 39; the falsifier, `MadelungDegeneracySharpness`, `MadelungTransportIdentity`, and the `QuantumVortexRegularity`/`QuantumVortexWinding` pair remain — falsity certificates and dichotomy sharpness, not route machinery | — |

| F-032 | RED (derivation) | The `L²` right-continuity at the initial time that `F-026`'s BKM/Kato energy step needs, and that `F-027`'s general-field class law is told to carry, follows from the clauses the carriers record: `SmoothVelocityBefore`, `SmoothVelocityOnOpen`, `IncompressibleBefore`, `Incompressible`, both `Integrable` energy forms, a uniform energy bound, `RightContinuousAtStart` | P1/P6 restart glue · `Analysis.RestartAgreementOpen` item-6 trio (`H3SliceLocalExistence`, `RestartAgreement`, `H3SliceControl`); mechanizes the parenthetical witness "a bump translated to infinity as \(t\downarrow 0\), extended by zero" cited in prose only at `Analysis.ClassRestartDecomposition` bullet 2, `Analysis.RestartAgreementOpen` "why the cheap routes fail (measured, not assumed)" bullet 2 and `Analysis.EnvelopePropagation` §3 rung P1 | 2026-11-23 · seat `lane/ORC4-EMBER-NAVIER-OPENMATH-1123` (base navier origin/main `b80eff4`) · kernel-checked: `Navier.Analysis.CarrierTimeContinuityObstruction.not_carrier_clauses_give_L2_time_continuity` | I — the *derivation* is false; nothing here says the conclusion fails for a genuine Navier–Stokes evolution (no pressure makes the witness satisfy the momentum equation) | `Analysis.CarrierTimeContinuityObstruction` (37 declarations, raw `#print axioms` rows in-module, strict axioms `[propext, Classical.choice, Quot.sound]`, `Navier.lean` import leg added): the witness `escapingCarrier t x = if t = 0 then 0 else phifun (x - t⁻¹ • e₀)` is jointly `C^∞` on all of \(\mathbb{R}\times\mathbb{R}^3\) (`contDiff_escapingCarrier`), divergence-free in every form (`escapingCarrier_incompressible`, `escapingCarrier_incompressibleBefore`), finitely energetic per slice in both carrier forms, uniformly bounded (`escapingCarrier_energy_bdd`), pointwise right-continuous at the start (`escapingCarrier_rightContinuousAtStart`), yet `kineticEnergy = if t = 0 then 0 else bumpEnergy` with `bumpEnergy > 0` (`kineticEnergy_escapingCarrier`, `bumpEnergy_pos`, via the shift-invariance `integral_phifun_shift`), so `¬ Tendsto (L2GapSq escapingCarrier) (𝓝[>] 0) (𝓝 0)` (`not_tendsto_L2Gap_atStart`) | the missing input is named and its price proved: `tendsto_kineticEnergy_atStart_of_dominated` (pointwise start continuity + ONE integrable spatial envelope ⇒ energy right-continuity, by dominated convergence) and `not_exists_integrable_envelope_escapingCarrier` (the witness admits no such envelope — at `n` well-separated escape times the shifted bumps have pairwise disjoint supports, so an envelope would carry integral \(\ge n\cdot\)`bumpEnergy` for every `n`); the two steps that carry that argument are stated once with their own hypotheses instead of locked inside the counterexample — `escapingCarrier_density_disjoint_of_separated` (separation beyond \(2 R_0\) gives pairwise disjoint slice densities, by the triangle inequality together with the certified vanishing radius of `phifun`) and `card_bumpEnergy_le_integral_of_disjoint_envelope` (an integrable nonnegative envelope dominating the densities at `n` pairwise-disjoint times carries integral \(\ge n\cdot\) their common energy); the class-law continuity clause is therefore extra content, not a restatement of regularity + incompressibility + energy bounds. The prose at the three sites stands (its claim was "measured, not assumed" and remains true); mechanization now backs it | — |
| F-033 | DECOMPOSED | "The Alpöge–Buckmaster release of 20 November 2026 disproves Fefferman A and B" — the unconditional form in which the announcement and the paper abstract ("We prove that there exist … data … blow up in finite time") were released | External frontier · A/B crowns · `RESULT_MAP.md` §External frontier · `POSITION.md` §measured audit | 2026-12-13 · pinned `ad53419de079eb8f95f60313473374624a348546` (their only head; no commit since 2026-11-20) · kernel receipts, estate Studio gate route: full patched package rebuilt **clean** (`Build completed successfully (10987 jobs)`, rc 0, Lean v4.33.1, upstream Mathlib pin `0df444a360ea…`) — the authors' stated "not rebuilt at assembly" gap is closed and the build is green; `scripts/PrintAxioms.lean`: **27/27 prints exactly `[propext, Classical.choice, Quot.sound]`**, incl. the three `CellLayerSystem.breakdownOn*_of_cell_system_condition` theorems; compiler sorry scan = exactly the 24 designed statement-file holes, zero in the 2,271-file library and zero in `Solution.lean`; census: **all 25** endpoint-reaching `BreakdownOnSpace`/`BreakdownOnTorus` declarations are implications (`PeriodicSimilarityProfileExists` / weak profile / `TorusBlowup` / fifteen-field `CellSystemCondition` over seven data families), none instantiated with data; the certificate bytes behind the paper's hash `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5` and the 128-bit Arb/FLINT interval verifier are **not in the repository and unreleased as of 2026-12-13**; the repository carries **no license** — vendoring barred; reference-by-hash is the estate posture | I — the published head proves the implication chain machine-clean but not the refutation; the abstract's unconditional form has no published witness; their theorems stand in their own scope; the missing link is data availability, not a logical defect — the fifteen conditions are finite, explicit, and checkable in principle | Permitted successor: certificate bytes published matching the hash + independent interval re-verification of the Appendix B inequalities (estate landing surface: `solver/interval_cert/`, Z8FLUID-1212) + the three named consumption bridges (compact-support datum → `SchwartzVelocity`; native `IsClassicalSolution ν zeroForce` → their `IsSmoothSolution` + uniform-energy class; B class-inclusion for the pressure erratum — their torus nonexistence allows arbitrary pressure, a superset) — then A and B become FALSE at the native carriers and C/D follow at zero force; until then native A/B remain OPEN here and no estate declaration may cite their head as the witness | Implements the 2026-11-22 RESULT_MAP promotion criteria in kernel form; supersedes nothing; consistent with F-019 (model quarantine — now applied to their package as context, not closure) and F-020 (text-as-proof — the announcement prose was re-checked by build, not by grep); note their own route is ℝ³-anchored and derives the torus case by large-period localization (`u_per(t,x)=L·u(L²t,Lx)`), so it supplies no lattice→whole-space transfer and does not touch F-008 |

## Route test queue

These are not yet falsifications; they are the first adversarial probes to run
when a concrete inequality is proposed. A §6 row of `BARRIERS.md` with no F-id
here is a kill **class** that has not been executed, not a kill.

| Test ID | Route | Input family | Failure signal |
|---|---|---|---|
| T-001 | R1 | rescaled compactly supported divergence-free packets | a "uniform" constant changes with \(\lambda\) |
| T-002 | R3 | high-vorticity packets with rapidly rotating direction | coherence estimate lacks an equation-derived exclusion |
| T-003 | R5/R7 | exact divergence-free Fourier triads across adjacent and separated shells | claimed sign/gain fails on one admissible triad |
| T-004 | R4/R9 | concentrating suitable approximants with pressure tracked | limit loses nontriviality or retains nonlinear defect |
| T-005 | R8 | Gevrey radius inequality under critical-norm growth | coefficient is equivalent to Serrin/strain continuation input |
| T-006 | R10 | adversarial data outside a proposed finite cover plus high-frequency tail | certificate has uncovered configurations or circular tail hypotheses |
| T-007 | R11 | clause-by-clause Fefferman audit of datum, force, domain, and solution class | any field belongs to an averaged/model/weak problem rather than C/D |

## Entry protocol

Every new entry must record:

1. the exact quantified claim, not a slogan;
2. route and dependency node;
3. date, source revision, and command or primary-source witness;
4. whether the witness refutes the mathematics, the inference, or only a model
   transfer;
5. the smallest repaired statement that excludes the witness for a proved
   reason; and
6. links to superseding ledger IDs without erasing the original.

A route is killed only at the granularity of the tested claim. A counterexample
to a proposed sign estimate kills that estimate, not all exact-structure
approaches; it forces the next proposal to be narrower and to explain the
witness.

Re-runnable status-prose check over the docs (vocabulary sweep required by
`research-mathematics.md` §2): `python3 scripts/status_vocab_sweep.py` from the
repository root lists every residual/modulo/remains/ceiling/impossible hit with
its file and line; each hit must be checked against the elaborated signature or
current file state it names before being inherited or repeated.
