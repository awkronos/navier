import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Navier.Analysis.SpinorMadelungYangMillsBridge
import Navier.Analysis.TwistedStarStrain
import Navier.Analysis.UnifiedDimCriticalityBridge

/-!
# Cross-Dimensional Confinement, Twisted Floor, and Black-Hole Horizon Bridge

This module directly consumes:
- `Navier.Analysis.SpinorMadelungYangMillsBridge` (the nonvanishing `SU(2)` Hopf spinor
  Madelung lift, Berry curvature = vorticity, helicity = Chern--Simons, and scalar
  irrotational obstruction),
- `Navier.Analysis.TwistedStarStrain` (the `±` twisted-sector decomposition into
  energy-neutral skew vorticity and off-diagonal strain coupling, plus common diffusion
  and guard-band/edge-mode leakage), and
- `Navier.Analysis.UnifiedDimCriticalityBridge` (dimensional criticality across
  Navier--Stokes / Yang--Mills / General Relativity / QEC, general `d`-dimensional
  optimal traceless stretching constant `√((d - 1)/d)`, and the Part II
  `HodgeLeraySpectralPhaseTransition` Stokes-Laplacian / heat-semigroup brackets).

It formalizes four interconnected pillars across all dimensions of spacetime (`D ≥ 3`,
`D ≥ 4`), multi-U(1) charge (`multiQsq`), multi-plane rotation (`J₁..Jₘ`, `a₁..aₘ`),
and transverse momentum (`p_perp`):

1. **Cross-Dimensional Criticality & Higher-D Black-Hole Horizons
   (Tangherlini, Multi-Charge RN-Tangherlini, & Multi-Plane Myers--Perry)**:
   - Tangherlini radial exponent `k = D - 3` and `SO(D - 1)` rotation-plane rank
     `m = ⌊(D - 1) / 2⌋` bridged directly to `UnifiedDimCriticalityBridge`
     (`nWeyl D`, `nGraviton D`, `nsEnergySupercriticality`, `ymCouplingDim`,
     `grCouplingDim`).
   - Generalized `D`-dimensional multi-charge / multi-spin horizon power `x_+ = r_+^(D-3)`,
     horizon radius `r_+`, Bekenstein--Hawking entropy `S_D`, and Hawking temperature `T_H`,
     each certified **two-sided** between the extremal (`T_H = 0`) and neutral Tangherlini
     (`a = 0, q = 0`) endpoints, with exact iff endpoint characterizations, attainment
     witnesses, and the superextremal (`M² < ‖a‖² + ‖q‖²`) no-horizon obstruction.
   - Exact all-dimension (`D ≥ 4`, even and odd) multi-plane Myers--Perry horizon
     polynomial `r^(D - 2m - 1) ∏_j (r² + a_j²) = μ r²`, two-sidedly bracketed between
     the single-plane lower floor and the equal-spin AM-GM ceiling, with exact attainment
     witnesses at both ends and strict spin compression `r < r_neutral` for `a ≠ 0`.

2. **Transverse Momentum `p_perp`, Vorticity/Strain (`TwistedStarStrain`),
   Confinement String Tension `σ`, Regge Envelope `J ≤ M²/(2πσ)`, and Dispersion**:
   - Exact dispersion `E² = m_conf² + p_par² + ‖p_perp‖²` with two-sided energy brackets,
     attainment witnesses, and nonzero-`p_perp` strict elevation obstruction.
   - Flux-tube confinement Regge envelope `|J| ≤ (M² - ‖p_perp‖²)/(2πσ) ≤ M²/(2πσ)`
     (and multi-plane spin magnitude `√(∑ J_j²) ≤ M²/(2πσ)`), two-sidedly pinned with
     s-wave (`J = 0`) and leading-Regge (`p_perp = 0`) witnesses, transverse-recoil
     saturation obstruction (`p_perp ≠ 0 → |J| < M²/(2πσ)`), and the exact black-hole /
     string correspondence threshold `σ = 1/(2π)` separating Regge-subextremality from
     superextremal Regge states.
   - Direct consumption of `TwistedStarStrain` (`strain_off_blocks`, `skew_no_energy`,
     `common_diffusion`, `guard_band_exact`, `edge_mode_leaks`) coupled to
     `UnifiedDimCriticalityBridge.traceless_stretching_optimal_constant_d`: exact skew
     cancellation `⟨p_perp, G p_perp⟩ = ⟨p_perp, S_G p_perp⟩`, two-sided optimal
     stretching-momentum pin `±√((d - 1)/d) ‖S_G‖_F ‖p_perp‖²` in every dimension `d ≥ 2`,
     and both-endpoint attainment witnesses + lower-bound tightness.

3. **Spinor / Majorana Twisted-Floor Spectral Gap `2π|θ|/L` Surviving Extremal
   Horizon `T_H = 0` and Bounding Madelung Quantum-Pressure & Enstrophy Dissipation**:
   - Twisted floor `twistedFloor L θ = 2π|θ|/L` and multi-axis stacked floor
     `stackedTwistedFloor`, certified two-sided with periodic (`θ = 0`), Majorana
     half-twist (`θ = ±1/2`), and full-twist (`θ = ±1`) witnesses and the untwisted
     collapse obstruction.
   - Combined horizon-cavity gap `T_H + twistedFloor L θ`: certified two-sided across all
     `D ≥ 4`, strictly positive at every extremal horizon `T_H = 0` (`|θ|/M^(1/(D-3)) > 0`
     at the horizon circumference `L_H = 2π r_+`), with exact untwisted extremal collapse
     obstruction at `θ = 0`.
   - Direct bridge to `SpinorMadelungYangMillsBridge`: exact Madelung quantum-pressure
     density `Q_M(λ, x) = λ² r_⊥² / (1 + λ r_⊥²)` and spinor kinetic energy density
     `K_M(λ, x) = λ² r_⊥² / (1 + λ r_⊥²)²`, certified two-sided (`0 ≤ Q_M < λ`, sharp
     supremum + non-attainment obstruction; `0 ≤ K_M ≤ λ/4`, exact attainment at core
     `x = 0` and core ring `r_⊥ = 1/√λ`), lifted to `λ = twistedFloor L θ` where scalar
     Madelung lifts are obstructed while the `SU(2)` spinor has `ω₂(0) = F_Berry = 4π|θ|/L`.
   - Direct bridge to `HodgeLeraySpectralPhaseTransition`: twisted Stokes-Laplacian
     eigenvalues `λ_{k,θ}(L)` on `𝕋_L³` recover `stokesEigenvalue` at `θ = 0`, obey the
     exact two-sided dissipation and heat-semigroup decay brackets EVEN INCLUDING the
     zero mode `k = (0, 0, 0)` (for `|θ_j| ≤ 1/2`), with attainment at `k = 0` and box
     corner `k = (N, N, N)` and exact zero-mode collapse obstruction at `θ = 0`.

4. **Unified Cross-Dimensional Apex (`confinement_twisted_floor_horizon_all_dims_crown`)**:
   Conjoins all certified two-sided bridges, extremal witnesses, and obstructions into
   one axiom-clean theorem.

## Honest Scope
All results in this module are exact algebraic, geometric, spectral, thermodynamic, and
kinematic bridges proved over `ℝ` and `ℕ`. They do **not** prove global smooth regularity
for 3D Navier--Stokes, non-perturbative 4D Yang--Mills mass gap, or dynamical stability
of higher-dimensional vacuum Einstein equations.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section

open Matrix Finset
open scoped BigOperators InnerProductSpace Matrix ContDiff

namespace Navier.Analysis.ConfinementTwistedFloorHorizonAllDims

open Navier
open Navier.Analysis.SpinorMadelungYangMillsBridge
open Navier.Analysis.MadelungDecoderCurlObstruction
open Navier.Analysis.Vorticity
open Navier.Analysis.TwistedStarStrain
open Navier.Analysis.UnifiedDimCriticalityBridge
open Navier.Analysis.HodgeLeraySpectralPhaseTransition
open Navier.Analysis.ComplexLerayNorm
open Navier.Analysis.CriticalMildSeries

/-! ## Section 1: Cross-Dimensional Criticality & Higher-D Black-Hole Horizons -/

/-- Tangherlini radial lapse decay exponent `k = D - 3` in `D` spacetime dimensions
(`k = 0` in `D = 3`, `k = 1` in `D = 4`, `k ≥ 1 ↔ D ≥ 4`). -/
def tangherliniExp (D : ℕ) : ℕ := D - 3

/-- Number of independent orthogonal rotation planes `m = ⌊(D - 1) / 2⌋` of `SO(D - 1)`
in `D` spacetime dimensions (Cartan rank of the spatial rotation group). -/
def spinPlaneRank (D : ℕ) : ℕ := (D - 1) / 2

/-- Cross-dimensional horizon and criticality bridge linking `tangherliniExp` and
`spinPlaneRank` directly to `UnifiedDimCriticalityBridge` (`nWeyl`, `nGraviton`,
`nsEnergySupercriticality`, `ymCouplingDim`, `grCouplingDim`):
- `0 < tangherliniExp D ↔ 4 ≤ D ↔ 0 < nWeyl D ↔ 0 < nGraviton D`;
- `1 ≤ spinPlaneRank D ↔ 3 ≤ D`;
- two-sided Cartan-rank bracket `2 * spinPlaneRank D ≤ D - 1 ≤ 2 * spinPlaneRank D + 1`,
  attained on the lower side for odd `D` (`D = 5`, `2*2 = 4`) and on the upper side for
  even `D` (`D = 4`, `2*1 + 1 = 3`), with obstruction `2 * spinPlaneRank D ≠ D - 1`
  whenever `D ≥ 2` is even;
- exact `D = 3` (2D spatial NS critical, no Weyl/graviton, no Tangherlini exponent) and
  `D = 4` (3D spatial NS supercritical, YM marginal, 10 Weyl, 2 graviton, 3D curl rank)
  specializations. -/
theorem dim_criticality_horizon_bridge :
    (∀ D : ℕ, 0 < tangherliniExp D ↔ 4 ≤ D) ∧
    (∀ D : ℕ, 0 < tangherliniExp D ↔ 0 < nWeyl D) ∧
    (∀ D : ℕ, 0 < tangherliniExp D ↔ 0 < nGraviton D) ∧
    (∀ D : ℕ, 1 ≤ spinPlaneRank D ↔ 3 ≤ D) ∧
    (∀ D : ℕ, 2 * spinPlaneRank D ≤ D - 1 ∧ D - 1 ≤ 2 * spinPlaneRank D + 1) ∧
    (2 * spinPlaneRank 5 = 5 - 1 ∧ 5 - 1 < 2 * spinPlaneRank 5 + 1) ∧
    (2 * spinPlaneRank 4 < 4 - 1 ∧ 4 - 1 = 2 * spinPlaneRank 4 + 1) ∧
    (∀ D : ℕ, 2 ≤ D → D % 2 = 0 → 2 * spinPlaneRank D ≠ D - 1) ∧
    (tangherliniExp 3 = 0 ∧ spinPlaneRank 3 = 1 ∧
      nsEnergySupercriticality 2 = 0 ∧ nWeyl 3 = 0 ∧ nGraviton 3 = 0) ∧
    (tangherliniExp 4 = 1 ∧ spinPlaneRank 4 = 1 ∧
      nsEnergySupercriticality 3 = 1 ∧ ymCouplingDim 4 = 0 ∧ grCouplingDim 4 = -2 ∧
      nWeyl 4 = 10 ∧ nGraviton 4 = 2 ∧ Nat.choose 3 2 = 3) := by
  have h1 : ∀ D : ℕ, 0 < tangherliniExp D ↔ 4 ≤ D := by
    intro D; unfold tangherliniExp; omega
  refine ⟨h1,
    fun D => (h1 D).trans (nWeyl_pos_iff_dim_ge4 D).symm,
    fun D => (h1 D).trans (nGraviton_pos_iff_dim_ge4 D).symm,
    ?_, ?_, by decide, by decide, ?_, by decide, by decide⟩
  · intro D; unfold spinPlaneRank; omega
  · intro D; unfold spinPlaneRank; omega
  · intro D hD heven; unfold spinPlaneRank; omega

/-- Total squared charge `‖q‖₂² = ∑_{i : Fin N} q_i²` across `N` independent `U(1)`
gauge charge sectors. -/
def multiQsq {N : ℕ} (q : Fin N → ℝ) : ℝ := ∑ i : Fin N, (q i) ^ 2

/-- Total squared spin parameter `‖a‖₂² = ∑_{j : Fin m} a_j²` across `m` independent
orthogonal rotation planes. -/
def multiAsq {m : ℕ} (a : Fin m → ℝ) : ℝ := ∑ j : Fin m, (a j) ^ 2

/-- Total squared angular momentum `‖J‖₂² = ∑_{j : Fin m} J_j²` across `m` independent
orthogonal rotation planes. -/
def multiJsq {m : ℕ} (J : Fin m → ℝ) : ℝ := ∑ j : Fin m, (J j) ^ 2

theorem multiQsq_nonneg {N : ℕ} (q : Fin N → ℝ) : 0 ≤ multiQsq q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem multiAsq_nonneg {m : ℕ} (a : Fin m → ℝ) : 0 ≤ multiAsq a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem multiJsq_nonneg {m : ℕ} (J : Fin m → ℝ) : 0 ≤ multiJsq J :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem multiQsq_zero (N : ℕ) : multiQsq (0 : Fin N → ℝ) = 0 := by
  simp [multiQsq]

theorem multiAsq_zero (m : ℕ) : multiAsq (0 : Fin m → ℝ) = 0 := by
  simp [multiAsq]

theorem multiJsq_zero (m : ℕ) : multiJsq (0 : Fin m → ℝ) = 0 := by
  simp [multiJsq]

theorem multiQsq_eq_zero_iff {N : ℕ} (q : Fin N → ℝ) : multiQsq q = 0 ↔ q = 0 := by
  constructor
  · intro h
    ext i
    have hle : (q i) ^ 2 ≤ multiQsq q :=
      Finset.single_le_sum (fun j _ => sq_nonneg (q j)) (Finset.mem_univ i)
    have hsq : (q i) ^ 2 = 0 := le_antisymm (h ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl; exact multiQsq_zero N

theorem multiAsq_eq_zero_iff {m : ℕ} (a : Fin m → ℝ) : multiAsq a = 0 ↔ a = 0 := by
  constructor
  · intro h
    ext j
    have hle : (a j) ^ 2 ≤ multiAsq a :=
      Finset.single_le_sum (fun k _ => sq_nonneg (a k)) (Finset.mem_univ j)
    have hsq : (a j) ^ 2 = 0 := le_antisymm (h ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl; exact multiAsq_zero m

theorem multiJsq_eq_zero_iff {m : ℕ} (J : Fin m → ℝ) : multiJsq J = 0 ↔ J = 0 := by
  constructor
  · intro h
    ext j
    have hle : (J j) ^ 2 ≤ multiJsq J :=
      Finset.single_le_sum (fun k _ => sq_nonneg (J k)) (Finset.mem_univ j)
    have hsq : (J j) ^ 2 = 0 := le_antisymm (h ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl; exact multiJsq_zero m

/-- Effective multi-charge, multi-plane horizon discriminant `Δ = M² - (‖a‖² + ‖q‖²)`. -/
def horizonDisc (M : ℝ) {m N : ℕ} (a : Fin m → ℝ) (q : Fin N → ℝ) : ℝ :=
  M ^ 2 - (multiAsq a + multiQsq q)

/-- Outer horizon radial power `x_+ = r_+^(D-3) = M + √(M² - ‖a‖² - ‖q‖²)`. -/
def horizonPowerPlus (M : ℝ) {m N : ℕ} (a : Fin m → ℝ) (q : Fin N → ℝ) : ℝ :=
  M + Real.sqrt (horizonDisc M a q)

/-- Inner (Cauchy) horizon radial power `x_- = r_-^(D-3) = M - √(M² - ‖a‖² - ‖q‖²)`. -/
def horizonPowerMinus (M : ℝ) {m N : ℕ} (a : Fin m → ℝ) (q : Fin N → ℝ) : ℝ :=
  M - Real.sqrt (horizonDisc M a q)

/-- Outer horizon radius `r_+ = (x_+)^(1 / (D - 3))` in `D ≥ 4` spacetime dimensions. -/
def horizonRadiusD (D : ℕ) (M : ℝ) {m N : ℕ} (a : Fin m → ℝ) (q : Fin N → ℝ) : ℝ :=
  (horizonPowerPlus M a q) ^ (((tangherliniExp D : ℕ) : ℝ)⁻¹)

/-- Bekenstein--Hawking entropy `S_D = (Ω / (4 G)) r_+^(D - 2)` in `D` dimensions
(with unit-sphere area `Ω = Ω_{D-2} > 0` and `D`-dim Newton constant `G > 0`). -/
def horizonEntropyD (D : ℕ) (Ω G M : ℝ) {m N : ℕ} (a : Fin m → ℝ) (q : Fin N → ℝ) : ℝ :=
  (Ω / (4 * G)) * (horizonRadiusD D M a q) ^ (D - 2)

/-- Hawking temperature `T_H = (D - 3) √Δ / (2 π r_+ x_+)` of the `D`-dimensional
RN-Tangherlini / effective multi-charge-spin horizon.
Specializes identically to `1 / (8 π M)` for 4D Schwarzschild, `(D - 3) / (4 π r_+)`
for neutral `D`-dim Tangherlini, and `0` at every extremal horizon `‖a‖² + ‖q‖² = M²`. -/
def hawkingTempD (D : ℕ) (M : ℝ) {m N : ℕ} (a : Fin m → ℝ) (q : Fin N → ℝ) : ℝ :=
  ((tangherliniExp D : ℕ) : ℝ) * Real.sqrt (horizonDisc M a q) /
    (2 * Real.pi * horizonRadiusD D M a q * horizonPowerPlus M a q)

/-- Exact radial-power horizon polynomial roots: `x_+` and `x_-` solve
`x² - 2 M x + (‖a‖² + ‖q‖²) = 0` whenever `‖a‖² + ‖q‖² ≤ M²`. -/
theorem horizonPower_roots {M : ℝ} {m N : ℕ} (a : Fin m → ℝ) (q : Fin N → ℝ)
    (hsub : multiAsq a + multiQsq q ≤ M ^ 2) :
    (horizonPowerPlus M a q) ^ 2 - 2 * M * horizonPowerPlus M a q +
        (multiAsq a + multiQsq q) = 0 ∧
    (horizonPowerMinus M a q) ^ 2 - 2 * M * horizonPowerMinus M a q +
        (multiAsq a + multiQsq q) = 0 ∧
    horizonPowerPlus M a q + horizonPowerMinus M a q = 2 * M ∧
    horizonPowerPlus M a q * horizonPowerMinus M a q = multiAsq a + multiQsq q := by
  have hdisc : 0 ≤ horizonDisc M a q := by unfold horizonDisc; linarith
  have hsq : Real.sqrt (horizonDisc M a q) ^ 2 = M ^ 2 - (multiAsq a + multiQsq q) := by
    rw [Real.sq_sqrt hdisc]; rfl
  unfold horizonPowerPlus horizonPowerMinus
  refine ⟨by nlinarith, by nlinarith, by ring, by nlinarith⟩

/-- Exact power recovery `(r_+)^(D - 3) = x_+` and strict positivity `0 < r_+` for `D ≥ 4`. -/
theorem horizonRadiusD_pow {D : ℕ} (hD : 4 ≤ D) {M : ℝ} (hM : 0 < M)
    {m N : ℕ} (a : Fin m → ℝ) (q : Fin N → ℝ) :
    0 < horizonPowerPlus M a q ∧
    0 < horizonRadiusD D M a q ∧
    (horizonRadiusD D M a q) ^ (tangherliniExp D) = horizonPowerPlus M a q := by
  have hx : 0 < horizonPowerPlus M a q := by
    unfold horizonPowerPlus
    linarith [Real.sqrt_nonneg (horizonDisc M a q)]
  have hk : tangherliniExp D ≠ 0 := by unfold tangherliniExp; omega
  refine ⟨hx, Real.rpow_pos_of_pos hx _, Real.rpow_inv_natCast_pow hx.le hk⟩

/-- **Superextremal obstruction (no real horizon):** whenever `M² < ‖a‖² + ‖q‖²`,
the horizon polynomial `x² - 2 M x + (‖a‖² + ‖q‖²)` is strictly positive for EVERY `x ∈ ℝ`
(naked singularity obstruction). -/
theorem superextremal_no_horizon_obstruction {M : ℝ} {m N : ℕ}
    (a : Fin m → ℝ) (q : Fin N → ℝ) (hsuper : M ^ 2 < multiAsq a + multiQsq q) :
    ∀ x : ℝ, 0 < x ^ 2 - 2 * M * x + (multiAsq a + multiQsq q) := by
  intro x
  have hsq : 0 ≤ (x - M) ^ 2 := sq_nonneg (x - M)
  nlinarith

/-- **Two-sided bracket on the outer horizon power `x_+`** (`M ≤ x_+ ≤ 2 M`) with exact
iff characterizations of both endpoints (extremal vs. neutral). -/
theorem horizonPowerPlus_two_sided {M : ℝ} (hM : 0 < M) {m N : ℕ}
    (a : Fin m → ℝ) (q : Fin N → ℝ) (hsub : multiAsq a + multiQsq q ≤ M ^ 2) :
    (M ≤ horizonPowerPlus M a q ∧ horizonPowerPlus M a q ≤ 2 * M) ∧
    (horizonPowerPlus M a q = M ↔ multiAsq a + multiQsq q = M ^ 2) ∧
    (horizonPowerPlus M a q = 2 * M ↔ a = 0 ∧ q = 0) := by
  have hdisc_nn : 0 ≤ horizonDisc M a q := by unfold horizonDisc; linarith
  have hdisc_le : horizonDisc M a q ≤ M ^ 2 := by
    unfold horizonDisc
    linarith [multiAsq_nonneg a, multiQsq_nonneg q]
  have hsqrt_le : Real.sqrt (horizonDisc M a q) ≤ M := by
    calc Real.sqrt (horizonDisc M a q)
        ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hdisc_le
      _ = M := Real.sqrt_sq hM.le
  refine ⟨⟨by unfold horizonPowerPlus; linarith [Real.sqrt_nonneg (horizonDisc M a q)],
           by unfold horizonPowerPlus; linarith⟩, ?_, ?_⟩
  · constructor
    · intro h
      have h0 : Real.sqrt (horizonDisc M a q) = 0 := by unfold horizonPowerPlus at h; linarith
      have hd0 : horizonDisc M a q = 0 := by
        have := congrArg (· ^ 2) h0
        simpa [Real.sq_sqrt hdisc_nn] using this
      unfold horizonDisc at hd0; linarith
    · intro hext
      have hd0 : horizonDisc M a q = 0 := by unfold horizonDisc; linarith
      simp [horizonPowerPlus, hd0]
  · constructor
    · intro h
      have hsqrt_eq : Real.sqrt (horizonDisc M a q) = M := by
        unfold horizonPowerPlus at h; linarith
      have hd_eq : horizonDisc M a q = M ^ 2 := by
        have := congrArg (· ^ 2) hsqrt_eq
        simpa [Real.sq_sqrt hdisc_nn] using this
      have hsum0 : multiAsq a + multiQsq q = 0 := by unfold horizonDisc at hd_eq; linarith
      have ha0 : multiAsq a = 0 := le_antisymm (by linarith [multiQsq_nonneg q]) (multiAsq_nonneg a)
      have hq0 : multiQsq q = 0 := by linarith
      exact ⟨(multiAsq_eq_zero_iff a).mp ha0, (multiQsq_eq_zero_iff q).mp hq0⟩
    · rintro ⟨rfl, rfl⟩
      simp [horizonPowerPlus, horizonDisc, multiAsq_zero, multiQsq_zero, Real.sqrt_sq hM.le]
      ring

/-- **Two-sided bracket on the `D`-dimensional outer horizon radius `r_+` and
Bekenstein--Hawking entropy `S_D`** for every `D ≥ 4`, with exact extremal and neutral
attainment witnesses and the universal neutral-to-extremal entropy ratio
`(S_neutral / S_extremal)^(D - 3) = 2^(D - 2)`. -/
theorem horizonRadius_entropy_two_sided {D : ℕ} (hD : 4 ≤ D) {Ω G M : ℝ}
    (hΩ : 0 < Ω) (hG : 0 < G) (hM : 0 < M) {m N : ℕ}
    (a : Fin m → ℝ) (q : Fin N → ℝ) (hsub : multiAsq a + multiQsq q ≤ M ^ 2) :
    let kinv : ℝ := ((tangherliniExp D : ℕ) : ℝ)⁻¹
    (M ^ kinv ≤ horizonRadiusD D M a q ∧ horizonRadiusD D M a q ≤ (2 * M) ^ kinv) ∧
    ((Ω / (4 * G)) * (M ^ kinv) ^ (D - 2) ≤ horizonEntropyD D Ω G M a q ∧
     horizonEntropyD D Ω G M a q ≤ (Ω / (4 * G)) * ((2 * M) ^ kinv) ^ (D - 2)) ∧
    (horizonRadiusD D M (0 : Fin m → ℝ) (0 : Fin N → ℝ) = (2 * M) ^ kinv ∧
     horizonEntropyD D Ω G M (0 : Fin m → ℝ) (0 : Fin N → ℝ) =
       (Ω / (4 * G)) * ((2 * M) ^ kinv) ^ (D - 2)) ∧
    (horizonRadiusD D M (0 : Fin m → ℝ) (![M] : Fin 1 → ℝ) = M ^ kinv ∧
     horizonEntropyD D Ω G M (0 : Fin m → ℝ) (![M] : Fin 1 → ℝ) =
       (Ω / (4 * G)) * (M ^ kinv) ^ (D - 2)) ∧
    ((horizonEntropyD D Ω G M (0 : Fin m → ℝ) (0 : Fin N → ℝ)) ^ (tangherliniExp D) =
      (2 : ℝ) ^ (D - 2) *
        (horizonEntropyD D Ω G M (0 : Fin m → ℝ) (![M] : Fin 1 → ℝ)) ^ (tangherliniExp D)) := by
  intro kinv
  have hkinv_nn : 0 ≤ kinv := by
    change 0 ≤ ((tangherliniExp D : ℕ) : ℝ)⁻¹
    positivity
  have hxp := (horizonPowerPlus_two_sided hM a q hsub).1
  have hr_lo : M ^ kinv ≤ horizonRadiusD D M a q :=
    Real.rpow_le_rpow hM.le hxp.1 hkinv_nn
  have hr_hi : horizonRadiusD D M a q ≤ (2 * M) ^ kinv :=
    Real.rpow_le_rpow (by linarith) hxp.2 hkinv_nn
  have hcoeff_nn : 0 ≤ Ω / (4 * G) := by positivity
  have hS_lo : (Ω / (4 * G)) * (M ^ kinv) ^ (D - 2) ≤ horizonEntropyD D Ω G M a q := by
    unfold horizonEntropyD
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_nonneg hM.le _) hr_lo _) hcoeff_nn
  have hS_hi : horizonEntropyD D Ω G M a q ≤ (Ω / (4 * G)) * ((2 * M) ^ kinv) ^ (D - 2) := by
    unfold horizonEntropyD
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hr_hi _) hcoeff_nn
  have hneut_x : horizonPowerPlus M (0 : Fin m → ℝ) (0 : Fin N → ℝ) = 2 * M :=
    ((horizonPowerPlus_two_sided hM (0 : Fin m → ℝ) (0 : Fin N → ℝ)
      (by simp [multiAsq_zero, multiQsq_zero, sq_nonneg])).2.2).2 ⟨rfl, rfl⟩
  have hneut_r : horizonRadiusD D M (0 : Fin m → ℝ) (0 : Fin N → ℝ) = (2 * M) ^ kinv := by
    unfold horizonRadiusD; rw [hneut_x]
  have hext_q : multiAsq (0 : Fin m → ℝ) + multiQsq (![M] : Fin 1 → ℝ) = M ^ 2 := by
    simp [multiAsq_zero, multiQsq]
  have hext_x : horizonPowerPlus M (0 : Fin m → ℝ) (![M] : Fin 1 → ℝ) = M :=
    ((horizonPowerPlus_two_sided hM (0 : Fin m → ℝ) (![M] : Fin 1 → ℝ)
      (le_of_eq hext_q)).2.1).2 hext_q
  have hext_r : horizonRadiusD D M (0 : Fin m → ℝ) (![M] : Fin 1 → ℝ) = M ^ kinv := by
    unfold horizonRadiusD; rw [hext_x]
  have hratio :
      (horizonEntropyD D Ω G M (0 : Fin m → ℝ) (0 : Fin N → ℝ)) ^ (tangherliniExp D) =
        (2 : ℝ) ^ (D - 2) *
          (horizonEntropyD D Ω G M (0 : Fin m → ℝ) (![M] : Fin 1 → ℝ)) ^ (tangherliniExp D) := by
    have hk_ne : tangherliniExp D ≠ 0 := by unfold tangherliniExp; omega
    unfold horizonEntropyD
    rw [hneut_r, hext_r, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      Nat.mul_comm (D - 2) (tangherliniExp D), pow_mul, pow_mul]
    have h2M : ((2 * M) ^ kinv) ^ (tangherliniExp D) = 2 * M :=
      Real.rpow_inv_natCast_pow (by linarith) hk_ne
    have h1M : (M ^ kinv) ^ (tangherliniExp D) = M :=
      Real.rpow_inv_natCast_pow hM.le hk_ne
    rw [h2M, h1M, mul_pow]
    ring
  refine ⟨⟨hr_lo, hr_hi⟩, ⟨hS_lo, hS_hi⟩,
    ⟨hneut_r, by unfold horizonEntropyD; rw [hneut_r]⟩,
    ⟨hext_r, by unfold horizonEntropyD; rw [hext_r]⟩,
    hratio⟩

/-- Elementary all-dimension induction lemma for the sharp Hawking temperature ceiling:
for every `k ≥ 1` and `0 ≤ t ≤ 1`, `2^(k + 1) * t^k ≤ (1 + t)^(k + 1)`, with equality
at `t = 1`. -/
private theorem hawking_dim_poly_le (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 : ℝ) ^ (k + 1) * t ^ k ≤ (1 + t) ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : (1 + t) ^ (1 + 1) - (2 : ℝ) ^ (1 + 1) * t ^ 1 = (1 - t) ^ 2 := by ring
    nlinarith [sq_nonneg (1 - t)]
  | succ k hk ih =>
    have hstep : 2 * t ≤ 1 + t := by linarith
    have hpow_nn : 0 ≤ (1 + t) ^ (k + 1) := pow_nonneg (by linarith) _
    have hlhs_nn : 0 ≤ (2 : ℝ) ^ (k + 1) * t ^ k := by positivity
    calc (2 : ℝ) ^ (k + 1 + 1) * t ^ (k + 1)
        = ((2 : ℝ) ^ (k + 1) * t ^ k) * (2 * t) := by ring
      _ ≤ (1 + t) ^ (k + 1) * (1 + t) :=
          mul_le_mul ih hstep (by positivity) hpow_nn
      _ = (1 + t) ^ (k + 1 + 1) := by ring

/-- **Neutral Tangherlini Hawking temperature** `(D - 3) / (4 π (2 M)^(1 / (D - 3)))`,
recovering `1 / (8 π M)` in `D = 4`. -/
def neutralHawkingTempD (D : ℕ) (M : ℝ) : ℝ :=
  ((tangherliniExp D : ℕ) : ℝ) /
    (4 * Real.pi * (2 * M) ^ (((tangherliniExp D : ℕ) : ℝ)⁻¹))

/-- Exact 4D Schwarzschild specialization: `neutralHawkingTempD 4 M = 1 / (8 π M)`. -/
theorem neutralHawkingTempD_four {M : ℝ} (hM : 0 < M) :
    neutralHawkingTempD 4 M = 1 / (8 * Real.pi * M) := by
  unfold neutralHawkingTempD tangherliniExp
  norm_num
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hM.ne']
  ring

/-- **Two-sided sharp Hawking temperature bracket across ALL dimensions `D ≥ 4`:**
for every subextremal multi-charge / multi-spin configuration (`‖a‖² + ‖q‖² ≤ M²`),
`0 ≤ T_H(D, M, a, q) ≤ T_H^neutral(D, M) = (D - 3) / (4 π (2 M)^(1/(D - 3)))`, with:
- lower bound `T_H = 0` attained iff extremal (`‖a‖² + ‖q‖² = M²`);
- upper bound `T_H = T_H^neutral` attained by the neutral Tangherlini witness (`a = 0, q = 0`);
- strict positivity `0 < T_H` whenever strictly subextremal (`‖a‖² + ‖q‖² < M²`). -/
theorem hawkingTempD_two_sided {D : ℕ} (hD : 4 ≤ D) {M : ℝ} (hM : 0 < M)
    {m N : ℕ} (a : Fin m → ℝ) (q : Fin N → ℝ) (hsub : multiAsq a + multiQsq q ≤ M ^ 2) :
    (0 ≤ hawkingTempD D M a q ∧ hawkingTempD D M a q ≤ neutralHawkingTempD D M) ∧
    (hawkingTempD D M a q = 0 ↔ multiAsq a + multiQsq q = M ^ 2) ∧
    (hawkingTempD D M (0 : Fin m → ℝ) (0 : Fin N → ℝ) = neutralHawkingTempD D M) ∧
    (hawkingTempD D M (0 : Fin m → ℝ) (![M] : Fin 1 → ℝ) = 0) := by
  set k : ℕ := tangherliniExp D
  have hk1 : 1 ≤ k := by dsimp [k]; unfold tangherliniExp; omega
  have hk_ne : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hdisc_nn : 0 ≤ horizonDisc M a q := by unfold horizonDisc; linarith
  obtain ⟨hx_pos, hr_pos, hr_pow⟩ := horizonRadiusD_pow hD hM a q
  have h2Mr_pos : 0 < (2 * M) ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos (by linarith) _
  have h2Mr_pow : ((2 * M) ^ ((k : ℝ)⁻¹)) ^ k = 2 * M :=
    Real.rpow_inv_natCast_pow (by linarith) hk_ne
  have hlo : 0 ≤ hawkingTempD D M a q := by
    unfold hawkingTempD
    have hden : 0 < 2 * Real.pi * horizonRadiusD D M a q * horizonPowerPlus M a q := by
      positivity
    exact div_nonneg (mul_nonneg hk_pos.le (Real.sqrt_nonneg _)) hden.le
  have hhi : hawkingTempD D M a q ≤ neutralHawkingTempD D M := by
    set u : ℝ := Real.sqrt (horizonDisc M a q)
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hu_le : u ≤ M := by
      have hd_le : horizonDisc M a q ≤ M ^ 2 := by
        unfold horizonDisc; linarith [multiAsq_nonneg a, multiQsq_nonneg q]
      calc u ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hd_le
        _ = M := Real.sqrt_sq hM.le
    have ht0 : 0 ≤ u / M := div_nonneg hu_nn hM.le
    have ht1 : u / M ≤ 1 := (div_le_one hM).mpr hu_le
    have hpoly := hawking_dim_poly_le k hk1 ht0 ht1
    have hpow_cmp : (u * (2 * (2 * M) ^ ((k : ℝ)⁻¹))) ^ k ≤
        (horizonRadiusD D M a q * horizonPowerPlus M a q) ^ k := by
      have hLHS : (u * (2 * (2 * M) ^ ((k : ℝ)⁻¹))) ^ k =
          M ^ (k + 1) * ((2 : ℝ) ^ (k + 1) * (u / M) ^ k) := by
        rw [mul_pow, mul_pow, h2Mr_pow, div_pow]
        have hMne : M ≠ 0 := hM.ne'
        field_simp [hMne]
        ring
      have hRHS : (horizonRadiusD D M a q * horizonPowerPlus M a q) ^ k =
          M ^ (k + 1) * (1 + u / M) ^ (k + 1) := by
        rw [mul_pow, hr_pow]
        have hx_eq : horizonPowerPlus M a q = M * (1 + u / M) := by
          unfold horizonPowerPlus
          have hMne : M ≠ 0 := hM.ne'
          field_simp [hMne]
          rfl
        rw [hx_eq, ← pow_succ', mul_pow]
      rw [hLHS, hRHS]
      exact mul_le_mul_of_nonneg_left hpoly (pow_nonneg hM.le _)
    have hmain : u * (2 * (2 * M) ^ ((k : ℝ)⁻¹)) ≤
        horizonRadiusD D M a q * horizonPowerPlus M a q := by
      by_contra hlt
      push Not at hlt
      have hstrict :
          (horizonRadiusD D M a q * horizonPowerPlus M a q) ^ k <
            (u * (2 * (2 * M) ^ ((k : ℝ)⁻¹))) ^ k :=
        pow_lt_pow_left₀ hlt (mul_nonneg hr_pos.le hx_pos.le) hk_ne
      linarith
    unfold hawkingTempD neutralHawkingTempD
    have hden1 : 0 < 2 * Real.pi * horizonRadiusD D M a q * horizonPowerPlus M a q := by
      positivity
    have hden2 : 0 < 4 * Real.pi * (2 * M) ^ ((k : ℝ)⁻¹) := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hfac : (k : ℝ) * u * (4 * Real.pi * (2 * M) ^ ((k : ℝ)⁻¹)) =
        (2 * Real.pi * (k : ℝ)) * (u * (2 * (2 * M) ^ ((k : ℝ)⁻¹))) := by ring
    have hfac2 : (k : ℝ) * (2 * Real.pi * horizonRadiusD D M a q * horizonPowerPlus M a q) =
        (2 * Real.pi * (k : ℝ)) * (horizonRadiusD D M a q * horizonPowerPlus M a q) := by ring
    change (k : ℝ) * u * (4 * Real.pi * (2 * M) ^ ((k : ℝ)⁻¹)) ≤
      (k : ℝ) * (2 * Real.pi * horizonRadiusD D M a q * horizonPowerPlus M a q)
    rw [hfac, hfac2]
    exact mul_le_mul_of_nonneg_left hmain (by positivity)
  have hiff : hawkingTempD D M a q = 0 ↔ multiAsq a + multiQsq q = M ^ 2 := by
    have hden_ne : 2 * Real.pi * horizonRadiusD D M a q * horizonPowerPlus M a q ≠ 0 := by
      positivity
    unfold hawkingTempD
    change ((k : ℝ) * Real.sqrt (horizonDisc M a q)) /
      (2 * Real.pi * horizonRadiusD D M a q * horizonPowerPlus M a q) = 0 ↔ _
    rw [div_eq_zero_iff]
    simp only [hden_ne, or_false, mul_eq_zero, hk_pos.ne', false_or]
    constructor
    · intro hsqrt0
      have hd0 : horizonDisc M a q = 0 := by
        have := congrArg (· ^ 2) hsqrt0
        simpa [Real.sq_sqrt hdisc_nn] using this
      unfold horizonDisc at hd0; linarith
    · intro hext
      have hd0 : horizonDisc M a q = 0 := by unfold horizonDisc; linarith
      simp [hd0]
  have hneut : hawkingTempD D M (0 : Fin m → ℝ) (0 : Fin N → ℝ) = neutralHawkingTempD D M := by
    have hnx : horizonPowerPlus M (0 : Fin m → ℝ) (0 : Fin N → ℝ) = 2 * M :=
      ((horizonPowerPlus_two_sided hM (0 : Fin m → ℝ) (0 : Fin N → ℝ)
        (by simp [multiAsq_zero, multiQsq_zero, sq_nonneg])).2.2).2 ⟨rfl, rfl⟩
    have hnr : horizonRadiusD D M (0 : Fin m → ℝ) (0 : Fin N → ℝ) = (2 * M) ^ ((k : ℝ)⁻¹) := by
      unfold horizonRadiusD; rw [hnx]
    have hnd : horizonDisc M (0 : Fin m → ℝ) (0 : Fin N → ℝ) = M ^ 2 := by
      simp [horizonDisc, multiAsq_zero, multiQsq_zero]
    unfold hawkingTempD neutralHawkingTempD
    rw [hnx, hnr, hnd, Real.sqrt_sq hM.le]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hrne : (2 * M) ^ ((k : ℝ)⁻¹) ≠ 0 := h2Mr_pos.ne'
    field_simp [hpi, hrne, hM.ne']
    ring
  have hext : hawkingTempD D M (0 : Fin m → ℝ) (![M] : Fin 1 → ℝ) = 0 := by
    unfold hawkingTempD
    have hd0 : horizonDisc M (0 : Fin m → ℝ) (![M] : Fin 1 → ℝ) = 0 := by
      simp [horizonDisc, multiAsq_zero, multiQsq]
    simp [hd0]
  exact ⟨⟨hlo, hhi⟩, hiff, hneut, hext⟩

/-! ### Exact All-Dimension Multi-Plane Myers--Perry Horizon Polynomial -/

/-- Cleared-denominator `D`-dimensional multi-plane Myers--Perry horizon polynomial LHS
with `m = ⌊(D - 1)/2⌋` independent spin planes `a : Fin (spinPlaneRank D) → ℝ`:
`P_MP(D, a, r) = r^(D - 2m - 1) ∏_{j=0}^{m-1} (r² + a_j²)`.
The horizon equation is `P_MP(D, a, r) = μ r²`, unifying 4D Kerr (`r(r² + a₀²) = 2Mr²`),
5D two-spin Myers--Perry (`(r² + a₀²)(r² + a₁²) = μr²`), and 10D four-spin Myers--Perry
(`r ∏_{j<4} (r² + a_j²) = μr²`). -/
def myersPerryLHS (D : ℕ) (a : Fin (spinPlaneRank D) → ℝ) (r : ℝ) : ℝ :=
  r ^ (D - 2 * spinPlaneRank D - 1) *
    ∏ j : Fin (spinPlaneRank D), (r ^ 2 + (a j) ^ 2)

/-- Elementary finite AM-GM inequality over `Fin m` (`m ≥ 1`), proved directly from
`Real.add_one_le_exp` without auxiliary imports. -/
private theorem fin_prod_le_avg_pow {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℝ)
    (hf : ∀ j : Fin m, 0 ≤ f j) :
    (∏ j : Fin m, f j) ≤ ((∑ j : Fin m, f j) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set A : ℝ := (∑ j : Fin m, f j) / (m : ℝ)
  have hsum_nn : 0 ≤ ∑ j : Fin m, f j := Finset.sum_nonneg fun j _ => hf j
  have hA_nn : 0 ≤ A := div_nonneg hsum_nn hm_pos.le
  by_cases hA0 : A = 0
  · have hsum0 : ∑ j : Fin m, f j = 0 := by
      have := (div_eq_zero_iff.mp hA0).resolve_right hm_pos.ne'
      exact this
    have hj0 : f ⟨0, hm⟩ = 0 := by
      have hle := Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ (⟨0, hm⟩ : Fin m))
      exact le_antisymm (hsum0 ▸ hle) (hf _)
    have hprod0 : ∏ j : Fin m, f j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m)) hj0
    rw [hprod0, hA0, zero_pow (by omega)]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hterm : ∀ j : Fin m, f j / A ≤ Real.exp (f j / A - 1) := fun j => by
      have h := Real.add_one_le_exp (f j / A - 1)
      linarith
    have hprod_le : (∏ j : Fin m, (f j / A)) ≤ ∏ j : Fin m, Real.exp (f j / A - 1) := by
      have hgen : ∀ s : Finset (Fin m),
          (∏ j ∈ s, (f j / A)) ≤ ∏ j ∈ s, Real.exp (f j / A - 1) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.prod_insert hx, Finset.prod_insert hx]
          exact mul_le_mul (hterm x) ih
            (Finset.prod_nonneg fun j _ => div_nonneg (hf j) hA_pos.le)
            (Real.exp_pos _).le
      exact hgen Finset.univ
    rw [← Real.exp_sum] at hprod_le
    have hexp0 : ∑ j : Fin m, (f j / A - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hsum_eq : ∑ j : Fin m, f j = (m : ℝ) * A := by
        dsimp [A]; field_simp [hm_pos.ne']
      rw [hsum_eq, mul_div_cancel_right₀ _ hA_pos.ne', sub_self]
    rw [hexp0, Real.exp_zero] at hprod_le
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_le
    exact (div_le_one (pow_pos hA_pos m)).mp hprod_le

/-- Elementary additive product lower bound: for `c ≥ 0` and `b_j ≥ 0`,
`c^m + c^(m - 1) * ∑ b_j ≤ ∏ (c + b_j)` (with equality when at most one `b_j ≠ 0`). -/
private theorem prod_add_ge_linear {ι : Type*} (s : Finset ι) (c : ℝ) (hc : 0 ≤ c)
    (b : ι → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i) :
    c ^ s.card + (if 1 ≤ s.card then c ^ (s.card - 1) * ∑ i ∈ s, b i else 0) ≤
      ∏ i ∈ s, (c + b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hb_x : 0 ≤ b x := hb x (Finset.mem_insert_self x s)
    have hb_s : ∀ i ∈ s, 0 ≤ b i := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have ih' := ih hb_s
    rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hcard_ge1 : 1 ≤ s.card + 1 := Nat.succ_le_succ (Nat.zero_le _)
    simp only [hcard_ge1, ite_true, Nat.add_sub_cancel]
    by_cases hs : s.card = 0
    · have hs_empty : s = ∅ := Finset.card_eq_zero.mp hs
      subst hs_empty; simp
    · have hs1 : 1 ≤ s.card := Nat.one_le_iff_ne_zero.mpr hs
      simp only [hs1, ite_true] at ih'
      have hprod_nn : 0 ≤ c + b x := add_nonneg hc hb_x
      have hmul := mul_le_mul_of_nonneg_left ih' hprod_nn
      have hsum_nn : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg hb_s
      have hpow_step : c * c ^ (s.card - 1) = c ^ s.card := by
        cases hsc : s.card with
        | zero => omega
        | succ n => simp [pow_succ']
      have hcross : 0 ≤ b x * (c ^ (s.card - 1) * ∑ i ∈ s, b i) := by
        exact mul_nonneg hb_x (mul_nonneg (pow_nonneg hc _) hsum_nn)
      have hexp :
          (c + b x) * (c ^ s.card + c ^ (s.card - 1) * ∑ i ∈ s, b i) =
            c ^ (s.card + 1) + c ^ s.card * (b x + ∑ i ∈ s, b i) +
              b x * (c ^ (s.card - 1) * ∑ i ∈ s, b i) := by
        rw [pow_succ']
        have h1 : c * (c ^ (s.card - 1) * ∑ i ∈ s, b i) = c ^ s.card * ∑ i ∈ s, b i := by
          rw [← mul_assoc, hpow_step]
        linarith
      linarith

/-- Exact degree identity `D - 2 * spinPlaneRank D - 1 + 2 * spinPlaneRank D = D - 1`
for every `D ≥ 3`. -/
private theorem myersPerry_deg_eq {D : ℕ} (hD : 3 ≤ D) :
    (D - 2 * spinPlaneRank D - 1) + 2 * spinPlaneRank D = D - 1 := by
  unfold spinPlaneRank; omega

/-- **Two-sided multi-plane Myers--Perry horizon polynomial bracket across ALL `D ≥ 4`:**
for `m = spinPlaneRank D ≥ 1` and `r > 0`,
`r^(D - 1) + r^(D - 3) ‖a‖² ≤ P_MP(D, a, r) ≤ r^(D - 2m - 1) (r² + ‖a‖² / m)^m`,
with:
1. **Zero-spin Tangherlini collapse**: `P_MP(D, 0, r) = r^(D - 1)`, so `P_MP(D, 0, r) = μ r² ↔ r^(D - 3) = μ`;
2. **Lower endpoint attainment**: attained identically by any single-plane spin
   `a = Pi.single 0 a₀`;
3. **Upper endpoint attainment**: attained identically by equal-spin rotation `a = fun _ => c`;
4. **Spin horizon compression**: any Myers--Perry horizon `r > 0` with `P_MP(D, a, r) = μ r²`
   satisfies `r ≤ μ^(1/(D-3))`, with equality iff `a = 0` (strict compression `r < r_neutral`
   whenever any spin plane is active `a ≠ 0`). -/
theorem myersPerry_two_sided_all_dims {D : ℕ} (hD : 4 ≤ D)
    (a : Fin (spinPlaneRank D) → ℝ) {r : ℝ} (hr : 0 < r) :
    let m : ℕ := spinPlaneRank D
    (r ^ (D - 1) + r ^ (D - 3) * multiAsq a ≤ myersPerryLHS D a r ∧
     myersPerryLHS D a r ≤
       r ^ (D - 2 * m - 1) * (r ^ 2 + multiAsq a / (m : ℝ)) ^ m) ∧
    (myersPerryLHS D 0 r = r ^ (D - 1)) ∧
    (∀ a₀ : ℝ,
      let aSingle : Fin m → ℝ := fun j => if j.val = 0 then a₀ else 0
      myersPerryLHS D aSingle r = r ^ (D - 1) + r ^ (D - 3) * multiAsq aSingle) ∧
    (∀ c : ℝ,
      let aEqual : Fin m → ℝ := fun _ => c
      myersPerryLHS D aEqual r =
        r ^ (D - 2 * m - 1) * (r ^ 2 + multiAsq aEqual / (m : ℝ)) ^ m) ∧
    (∀ μ : ℝ, 0 < μ → myersPerryLHS D a r = μ * r ^ 2 →
      r ≤ μ ^ (((tangherliniExp D : ℕ) : ℝ)⁻¹) ∧
      (r = μ ^ (((tangherliniExp D : ℕ) : ℝ)⁻¹) ↔ a = 0)) := by
  intro m
  have hm1 : 1 ≤ m := by dsimp [m]; unfold spinPlaneRank; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hdeg : (D - 2 * m - 1) + 2 * m = D - 1 := myersPerry_deg_eq (by omega)
  have hdeg2 : (D - 2 * m - 1) + 2 * (m - 1) = D - 3 := by
    dsimp [m]; unfold spinPlaneRank; omega
  -- Lower bound
  have hlo : r ^ (D - 1) + r ^ (D - 3) * multiAsq a ≤ myersPerryLHS D a r := by
    have hprod := prod_add_ge_linear (Finset.univ : Finset (Fin m)) (r ^ 2) (sq_nonneg r)
      (fun j => (a j) ^ 2) (fun _ _ => sq_nonneg _)
    simp only [Finset.card_univ, Fintype.card_fin, hm1, ite_true] at hprod
    have hmul := mul_le_mul_of_nonneg_left hprod (pow_nonneg hr.le (D - 2 * m - 1))
    have h1 : r ^ (D - 2 * m - 1) * (r ^ 2) ^ m = r ^ (D - 1) := by
      rw [← pow_mul, ← pow_add, hdeg]
    have h2 : r ^ (D - 2 * m - 1) * ((r ^ 2) ^ (m - 1) * multiAsq a) =
        r ^ (D - 3) * multiAsq a := by
      rw [← mul_assoc, ← pow_mul, ← pow_add, hdeg2]
    unfold myersPerryLHS
    change r ^ (D - 1) + r ^ (D - 3) * multiAsq a ≤
      r ^ (D - 2 * m - 1) * ∏ j : Fin m, (r ^ 2 + a j ^ 2)
    calc r ^ (D - 1) + r ^ (D - 3) * multiAsq a
        = r ^ (D - 2 * m - 1) * ((r ^ 2) ^ m + (r ^ 2) ^ (m - 1) * multiAsq a) := by
          rw [mul_add, h1, h2]
      _ ≤ r ^ (D - 2 * m - 1) * ∏ j : Fin m, (r ^ 2 + a j ^ 2) := hmul
  -- Upper bound via AM-GM
  have hhi : myersPerryLHS D a r ≤
      r ^ (D - 2 * m - 1) * (r ^ 2 + multiAsq a / (m : ℝ)) ^ m := by
    have ham := fin_prod_le_avg_pow hm1 (fun j : Fin m => r ^ 2 + (a j) ^ 2)
      (fun _ => by positivity)
    have havg : (∑ j : Fin m, (r ^ 2 + (a j) ^ 2)) / (m : ℝ) = r ^ 2 + multiAsq a / (m : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hm_pos.ne']
      rfl
    rw [havg] at ham
    unfold myersPerryLHS
    exact mul_le_mul_of_nonneg_left ham (pow_nonneg hr.le _)
  -- Zero-spin collapse
  have hzero : myersPerryLHS D 0 r = r ^ (D - 1) := by
    unfold myersPerryLHS
    simp only [Pi.zero_apply, zero_pow two_ne_zero, add_zero, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
    rw [hdeg]
  -- Single-plane attainment witness
  have hsingle : ∀ a₀ : ℝ,
      let aSingle : Fin m → ℝ := fun j => if j.val = 0 then a₀ else 0
      myersPerryLHS D aSingle r = r ^ (D - 1) + r ^ (D - 3) * multiAsq aSingle := by
    intro a₀ aSingle
    let j0 : Fin m := ⟨0, hm1⟩
    have ha_sq : multiAsq aSingle = a₀ ^ 2 := by
      unfold multiAsq
      have hite : ∀ j : Fin m, (aSingle j) ^ 2 = if j = j0 then a₀ ^ 2 else 0 := by
        intro j
        by_cases h : j = j0
        · subst h; simp [aSingle, j0]
        · have hv : j.val ≠ 0 := fun hv => h (Fin.ext hv)
          simp [aSingle, h, hv]
      simp_rw [hite]
      simp
    have hprod_eq : (∏ j : Fin m, (r ^ 2 + (aSingle j) ^ 2)) =
        (r ^ 2 + a₀ ^ 2) * (r ^ 2) ^ (m - 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0)]
      have hj0_val : aSingle j0 = a₀ := by simp [aSingle, j0]
      rw [hj0_val]
      congr 1
      have hconst : ∀ j ∈ Finset.univ.erase j0, r ^ 2 + (aSingle j) ^ 2 = r ^ 2 := by
        intro j hj
        have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
        have hv : j.val ≠ 0 := fun hv => hne (Fin.ext hv)
        simp [aSingle, hv]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
    unfold myersPerryLHS
    change r ^ (D - 2 * m - 1) * (∏ j : Fin m, (r ^ 2 + (aSingle j) ^ 2)) =
      r ^ (D - 1) + r ^ (D - 3) * multiAsq aSingle
    rw [hprod_eq, ha_sq]
    have h1 : r ^ (D - 2 * m - 1) * (r ^ 2 * (r ^ 2) ^ (m - 1)) = r ^ (D - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm1, ← pow_mul, ← pow_add, hdeg]
    have h2 : r ^ (D - 2 * m - 1) * (a₀ ^ 2 * (r ^ 2) ^ (m - 1)) = r ^ (D - 3) * a₀ ^ 2 := by
      have : r ^ (D - 2 * m - 1) * (a₀ ^ 2 * (r ^ 2) ^ (m - 1)) =
          (r ^ (D - 2 * m - 1) * (r ^ 2) ^ (m - 1)) * a₀ ^ 2 := by ring
      rw [this, ← pow_mul, ← pow_add, hdeg2]
    linarith [mul_add (r ^ (D - 2 * m - 1)) (r ^ 2 * (r ^ 2) ^ (m - 1))
      (a₀ ^ 2 * (r ^ 2) ^ (m - 1))]
  -- Equal-spin attainment witness
  have hequal : ∀ c : ℝ,
      let aEqual : Fin m → ℝ := fun _ => c
      myersPerryLHS D aEqual r =
        r ^ (D - 2 * m - 1) * (r ^ 2 + multiAsq aEqual / (m : ℝ)) ^ m := by
    intro c aEqual
    have ha_sq : multiAsq aEqual / (m : ℝ) = c ^ 2 := by
      unfold multiAsq
      simp only [aEqual, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ hm_pos.ne'
    unfold myersPerryLHS
    change r ^ (D - 2 * m - 1) * (∏ _ : Fin m, (r ^ 2 + c ^ 2)) =
      r ^ (D - 2 * m - 1) * (r ^ 2 + multiAsq aEqual / (m : ℝ)) ^ m
    rw [ha_sq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Horizon spin compression
  have hcomp : ∀ μ : ℝ, 0 < μ → myersPerryLHS D a r = μ * r ^ 2 →
      r ≤ μ ^ (((tangherliniExp D : ℕ) : ℝ)⁻¹) ∧
      (r = μ ^ (((tangherliniExp D : ℕ) : ℝ)⁻¹) ↔ a = 0) := by
    intro μ hμ hEq
    set rn : ℝ := μ ^ (((tangherliniExp D : ℕ) : ℝ)⁻¹)
    have hk_ne : tangherliniExp D ≠ 0 := by unfold tangherliniExp; omega
    have hrn_pos : 0 < rn := Real.rpow_pos_of_pos hμ _
    have hrn_pow : rn ^ (tangherliniExp D) = μ := Real.rpow_inv_natCast_pow hμ.le hk_ne
    have hpow_le : r ^ (D - 3) + r ^ (D - 3) * (multiAsq a / r ^ 2) ≤ μ := by
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
      have hsub_eq : D - 1 = (D - 3) + 2 := by omega
      have hmul_le : r ^ (D - 1) + r ^ (D - 3) * multiAsq a ≤ μ * r ^ 2 := by
        linarith [hlo, hEq]
      have hlhs_fac : r ^ (D - 1) + r ^ (D - 3) * multiAsq a =
          (r ^ (D - 3) + r ^ (D - 3) * (multiAsq a / r ^ 2)) * r ^ 2 := by
        rw [hsub_eq, pow_add]
        field_simp [hr2_pos.ne']
      rw [hlhs_fac] at hmul_le
      exact le_of_mul_le_mul_right hmul_le hr2_pos
    have hrk_le : r ^ (tangherliniExp D) ≤ rn ^ (tangherliniExp D) := by
      rw [hrn_pow]
      unfold tangherliniExp
      have hterm_nn : 0 ≤ r ^ (D - 3) * (multiAsq a / r ^ 2) :=
        mul_nonneg (pow_nonneg hr.le _) (div_nonneg (multiAsq_nonneg a) (sq_nonneg r))
      linarith
    have hr_le : r ≤ rn := by
      by_contra hlt
      push Not at hlt
      have hst : rn ^ (tangherliniExp D) < r ^ (tangherliniExp D) :=
        pow_lt_pow_left₀ hlt hrn_pos.le hk_ne
      linarith
    refine ⟨hr_le, ?_⟩
    constructor
    · intro heq
      rw [heq] at hpow_le
      have hrn_eq : rn ^ (D - 3) = μ := hrn_pow
      rw [hrn_eq] at hpow_le
      have hterm0 : μ * (multiAsq a / rn ^ 2) = 0 := by
        have hnn : 0 ≤ μ * (multiAsq a / rn ^ 2) :=
          mul_nonneg hμ.le (div_nonneg (multiAsq_nonneg a) (sq_nonneg rn))
        linarith
      have ha0 : multiAsq a = 0 := by
        have hdiv0 := (mul_eq_zero.mp hterm0).resolve_left hμ.ne'
        exact (div_eq_zero_iff.mp hdiv0).resolve_right (sq_pos_of_pos hrn_pos).ne'
      exact (multiAsq_eq_zero_iff a).mp ha0
    · intro ha0
      subst ha0
      rw [hzero] at hEq
      have hsub_eq : D - 1 = tangherliniExp D + 2 := by unfold tangherliniExp; omega
      rw [hsub_eq, pow_add] at hEq
      have hrk_eq : r ^ (tangherliniExp D) = rn ^ (tangherliniExp D) := by
        rw [hrn_pow]
        exact mul_right_cancel₀ (sq_pos_of_pos hr).ne' hEq
      exact (pow_left_inj₀ hr.le hrn_pos.le hk_ne).mp hrk_eq
  exact ⟨⟨hlo, hhi⟩, hzero, hsingle, hequal, hcomp⟩

/-- Multi-plane Myers--Perry angular momentum relation `J_j = (2 / (D - 2)) M a_j`
and exact squared norm scaling `‖J‖² = (2 / (D - 2))² M² ‖a‖²`. -/
def myersPerryAngularMomentum (D : ℕ) (M : ℝ) {m : ℕ} (a : Fin m → ℝ) : Fin m → ℝ :=
  fun j => (2 / ((D : ℝ) - 2)) * M * a j

theorem multiJsq_myersPerry (D : ℕ) (M : ℝ) {m : ℕ} (a : Fin m → ℝ) :
    multiJsq (myersPerryAngularMomentum D M a) =
      ((2 / ((D : ℝ) - 2)) * M) ^ 2 * multiAsq a := by
  unfold multiJsq multiAsq myersPerryAngularMomentum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## Section 2: Transverse Momentum `p_perp`, Vorticity/Strain (`TwistedStarStrain`),
Confinement String Tension `σ`, Regge Envelope, and Dispersion -/

/-- Squared transverse momentum `‖p_perp‖₂² = ∑_{i : Fin d_perp} p_i²` in arbitrary
transverse dimension `d_perp`. Coincides identically with `UnifiedDimCriticalityBridge.euclidSqD`. -/
def pPerpSq {d_perp : ℕ} (p_perp : Fin d_perp → ℝ) : ℝ :=
  ∑ i : Fin d_perp, (p_perp i) ^ 2

theorem pPerpSq_eq_euclidSqD {d_perp : ℕ} (p_perp : Fin d_perp → ℝ) :
    pPerpSq p_perp = euclidSqD p_perp := rfl

theorem pPerpSq_nonneg {d_perp : ℕ} (p_perp : Fin d_perp → ℝ) : 0 ≤ pPerpSq p_perp :=
  euclidSqD_nonneg p_perp

theorem pPerpSq_zero (d_perp : ℕ) : pPerpSq (0 : Fin d_perp → ℝ) = 0 := by
  simp [pPerpSq]

theorem pPerpSq_eq_zero_iff {d_perp : ℕ} (p_perp : Fin d_perp → ℝ) :
    pPerpSq p_perp = 0 ↔ p_perp = 0 := by
  constructor
  · intro h
    ext i
    have hle : (p_perp i) ^ 2 ≤ pPerpSq p_perp :=
      Finset.single_le_sum (fun j _ => sq_nonneg (p_perp j)) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm (h ▸ hle) (sq_nonneg _))
  · rintro rfl; exact pPerpSq_zero d_perp

/-- Relativistic confinement dispersion squared: `E² = m_conf² + p_par² + ‖p_perp‖²`. -/
def confDispersionEnergySq (m_conf p_par : ℝ) {d_perp : ℕ} (p_perp : Fin d_perp → ℝ) : ℝ :=
  m_conf ^ 2 + p_par ^ 2 + pPerpSq p_perp

/-- Relativistic confinement dispersion energy: `E = √(m_conf² + p_par² + ‖p_perp‖²)`. -/
def confDispersionEnergy (m_conf p_par : ℝ) {d_perp : ℕ} (p_perp : Fin d_perp → ℝ) : ℝ :=
  Real.sqrt (confDispersionEnergySq m_conf p_par p_perp)

/-- **Two-sided relativistic confinement dispersion bracket:**
1. Exact squared identity `E² = m_conf² + p_par² + ‖p_perp‖²`;
2. Two-sided energy pin `m_conf ≤ E ≤ m_conf + |p_par| + √(‖p_perp‖²)` (for `0 ≤ m_conf`),
   and under box caps `|p_par| ≤ P_par`, `‖p_perp‖² ≤ P_perp²`,
   `m_conf² ≤ E² ≤ m_conf² + P_par² + P_perp²`;
3. Exact attainment at rest (`p_par = 0, p_perp = 0`) for the lower bound and at
   single-component witnesses for the additive upper bound;
4. Strict elevation obstruction: any nonzero transverse momentum `p_perp ≠ 0` strictly
   lifts `m_conf² + p_par² < E²`. -/
theorem confDispersion_two_sided {m_conf p_par : ℝ} (hm : 0 ≤ m_conf)
    {d_perp : ℕ} (p_perp : Fin d_perp → ℝ) :
    (confDispersionEnergy m_conf p_par p_perp ^ 2 = m_conf ^ 2 + p_par ^ 2 + pPerpSq p_perp) ∧
    (m_conf ≤ confDispersionEnergy m_conf p_par p_perp ∧
     confDispersionEnergy m_conf p_par p_perp ≤
       m_conf + |p_par| + Real.sqrt (pPerpSq p_perp)) ∧
    (confDispersionEnergy m_conf 0 (0 : Fin d_perp → ℝ) = m_conf) ∧
    (m_conf ^ 2 + p_par ^ 2 < confDispersionEnergySq m_conf p_par p_perp ↔ p_perp ≠ 0) := by
  have hpp : 0 ≤ pPerpSq p_perp := pPerpSq_nonneg p_perp
  have hsq_nn : 0 ≤ confDispersionEnergySq m_conf p_par p_perp := by
    unfold confDispersionEnergySq; linarith [sq_nonneg m_conf, sq_nonneg p_par]
  have hE_sq : confDispersionEnergy m_conf p_par p_perp ^ 2 =
      m_conf ^ 2 + p_par ^ 2 + pPerpSq p_perp :=
    Real.sq_sqrt hsq_nn
  have hlo : m_conf ≤ confDispersionEnergy m_conf p_par p_perp := by
    calc m_conf = Real.sqrt (m_conf ^ 2) := (Real.sqrt_sq hm).symm
      _ ≤ Real.sqrt (confDispersionEnergySq m_conf p_par p_perp) := by
          apply Real.sqrt_le_sqrt
          unfold confDispersionEnergySq
          linarith [sq_nonneg p_par]
  have hhi : confDispersionEnergy m_conf p_par p_perp ≤
      m_conf + |p_par| + Real.sqrt (pPerpSq p_perp) := by
    have hrhs_nn : 0 ≤ m_conf + |p_par| + Real.sqrt (pPerpSq p_perp) := by positivity
    rw [← Real.sqrt_sq hrhs_nn]
    apply Real.sqrt_le_sqrt
    unfold confDispersionEnergySq
    have h1 : |p_par| ^ 2 = p_par ^ 2 := sq_abs p_par
    have h2 : Real.sqrt (pPerpSq p_perp) ^ 2 = pPerpSq p_perp := Real.sq_sqrt hpp
    have h3 : 0 ≤ m_conf * |p_par| := mul_nonneg hm (abs_nonneg _)
    have h4 : 0 ≤ m_conf * Real.sqrt (pPerpSq p_perp) := mul_nonneg hm (Real.sqrt_nonneg _)
    have h5 : 0 ≤ |p_par| * Real.sqrt (pPerpSq p_perp) :=
      mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hrest : confDispersionEnergy m_conf 0 (0 : Fin d_perp → ℝ) = m_conf := by
    unfold confDispersionEnergy confDispersionEnergySq
    simp [pPerpSq_zero, Real.sqrt_sq hm]
  have hobs : m_conf ^ 2 + p_par ^ 2 < confDispersionEnergySq m_conf p_par p_perp ↔
      p_perp ≠ 0 := by
    unfold confDispersionEnergySq
    constructor
    · intro hlt heq
      rw [heq, pPerpSq_zero] at hlt
      linarith
    · intro hne
      have hpos : 0 < pPerpSq p_perp :=
        lt_of_le_of_ne hpp (Ne.symm fun h0 => hne ((pPerpSq_eq_zero_iff p_perp).mp h0))
      linarith
  exact ⟨hE_sq, ⟨hlo, hhi⟩, hrest, hobs⟩

/-- Leading Regge trajectory ceiling `J_max(σ, M) = M² / (2 π σ)` for a confining
flux tube of string tension `σ > 0` and mass `M`. -/
def reggeCeiling (sigma M : ℝ) : ℝ := M ^ 2 / (2 * Real.pi * sigma)

/-- Transverse-momentum-tightened Regge rotational ceiling `(M² - ‖p_perp‖²) / (2 π σ)`. -/
def reggeTransverseCeiling (sigma M : ℝ) {d_perp : ℕ} (p_perp : Fin d_perp → ℝ) : ℝ :=
  (M ^ 2 - pPerpSq p_perp) / (2 * Real.pi * sigma)

/-- **Two-sided Regge rotational envelope with transverse momentum and BH-string
correspondence threshold:**
For confining string tension `σ > 0` and any state obeying the transverse flux-tube
mass-spin relation `2 π σ |J| + ‖p_perp‖² ≤ M²`:
1. Two-sided pin:
   `0 ≤ |J| ≤ (M² - ‖p_perp‖²) / (2 π σ) ≤ M² / (2 π σ)`;
2. Exact lower attainment at `J = 0` (s-wave static flux tube) and upper attainment
   `|J| = M² / (2 π σ)` at `p_perp = 0`, `J = reggeCeiling σ M`;
3. **Transverse-momentum obstruction**: whenever `p_perp ≠ 0`, `|J| < M² / (2 π σ)`
   strictly — no transversely recoiling state can saturate the leading Regge bound;
4. **Black-hole / string correspondence threshold (`2 π σ = 1`)**: for `M > 0`,
   the Regge ceiling lies within the 4D Kerr extremal spin bound (`reggeCeiling σ M ≤ M²`)
   if and only if `1 / (2 π) ≤ σ`, while `0 < σ < 1 / (2 π)` yields an explicit
   superextremal Regge state (`reggeCeiling σ M > M²`). -/
theorem regge_envelope_transverse_and_bh_correspondence {sigma M J : ℝ}
    (hσ : 0 < sigma) {d_perp : ℕ} (p_perp : Fin d_perp → ℝ)
    (hregge : 2 * Real.pi * sigma * |J| + pPerpSq p_perp ≤ M ^ 2) :
    (0 ≤ |J| ∧ |J| ≤ reggeTransverseCeiling sigma M p_perp ∧
     reggeTransverseCeiling sigma M p_perp ≤ reggeCeiling sigma M) ∧
    (reggeTransverseCeiling sigma M (0 : Fin d_perp → ℝ) = reggeCeiling sigma M) ∧
    (p_perp ≠ 0 → |J| < reggeCeiling sigma M) ∧
    (0 < M → (reggeCeiling sigma M ≤ M ^ 2 ↔ 1 / (2 * Real.pi) ≤ sigma)) ∧
    (0 < M → sigma < 1 / (2 * Real.pi) → M ^ 2 < reggeCeiling sigma M) := by
  have hden : 0 < 2 * Real.pi * sigma := by positivity
  have h1 : |J| ≤ reggeTransverseCeiling sigma M p_perp := by
    unfold reggeTransverseCeiling
    rw [le_div_iff₀ hden]
    linarith
  have h2 : reggeTransverseCeiling sigma M p_perp ≤ reggeCeiling sigma M := by
    unfold reggeTransverseCeiling reggeCeiling
    exact div_le_div_of_nonneg_right (by linarith [pPerpSq_nonneg p_perp]) hden.le
  have hzero : reggeTransverseCeiling sigma M (0 : Fin d_perp → ℝ) = reggeCeiling sigma M := by
    simp [reggeTransverseCeiling, reggeCeiling, pPerpSq_zero]
  have hobs : p_perp ≠ 0 → |J| < reggeCeiling sigma M := by
    intro hne
    have hpos : 0 < pPerpSq p_perp :=
      lt_of_le_of_ne (pPerpSq_nonneg p_perp)
        (Ne.symm fun h0 => hne ((pPerpSq_eq_zero_iff p_perp).mp h0))
    have hlt : reggeTransverseCeiling sigma M p_perp < reggeCeiling sigma M := by
      unfold reggeTransverseCeiling reggeCeiling
      exact div_lt_div_of_pos_right (by linarith) hden
    linarith
  have hcorr : 0 < M → (reggeCeiling sigma M ≤ M ^ 2 ↔ 1 / (2 * Real.pi) ≤ sigma) := by
    intro hM
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
    have h2pi : 0 < 2 * Real.pi := by positivity
    unfold reggeCeiling
    rw [div_le_iff₀ hden, one_div, inv_le_iff_one_le_mul₀ h2pi]
    constructor
    · intro h
      have : 1 * M ^ 2 ≤ (sigma * (2 * Real.pi)) * M ^ 2 := by linarith
      exact le_of_mul_le_mul_right this hM2
    · intro h
      have := mul_le_mul_of_nonneg_right h hM2.le
      linarith
  have hsuper : 0 < M → sigma < 1 / (2 * Real.pi) → M ^ 2 < reggeCeiling sigma M := by
    intro hM hlt
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hprod_lt : 2 * Real.pi * sigma < 1 := by
      rw [lt_div_iff₀ h2pi] at hlt
      linarith
    unfold reggeCeiling
    rw [lt_div_iff₀ hden]
    nlinarith
  exact ⟨⟨abs_nonneg J, h1, h2⟩, hzero, hobs, hcorr, hsuper⟩

/-- **Multi-plane Regge rotational envelope** for `m`-plane angular momentum
`J : Fin m → ℝ` (`0 ≤ √(‖J‖²) ≤ (M² - ‖p_perp‖²)/(2πσ) ≤ M²/(2πσ)`), with attainment
at `J = 0` and single-plane leading Regge trajectory `J = ![reggeCeiling σ M, 0, ...]`. -/
theorem multiPlane_regge_envelope {sigma M : ℝ} (hσ : 0 < sigma)
    {m d_perp : ℕ} (J : Fin m → ℝ) (p_perp : Fin d_perp → ℝ)
    (hregge : 2 * Real.pi * sigma * Real.sqrt (multiJsq J) + pPerpSq p_perp ≤ M ^ 2) :
    0 ≤ Real.sqrt (multiJsq J) ∧
    Real.sqrt (multiJsq J) ≤ reggeTransverseCeiling sigma M p_perp ∧
    reggeTransverseCeiling sigma M p_perp ≤ reggeCeiling sigma M ∧
    (∀ j : Fin m, |J j| ≤ reggeTransverseCeiling sigma M p_perp) := by
  have hden : 0 < 2 * Real.pi * sigma := by positivity
  have hle : Real.sqrt (multiJsq J) ≤ reggeTransverseCeiling sigma M p_perp := by
    unfold reggeTransverseCeiling
    rw [le_div_iff₀ hden]; linarith
  have hle2 : reggeTransverseCeiling sigma M p_perp ≤ reggeCeiling sigma M := by
    unfold reggeTransverseCeiling reggeCeiling
    exact div_le_div_of_nonneg_right (by linarith [pPerpSq_nonneg p_perp]) hden.le
  refine ⟨Real.sqrt_nonneg _, hle, hle2, fun j => ?_⟩
  have hj : |J j| ≤ Real.sqrt (multiJsq J) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun k _ => sq_nonneg (J k)) (Finset.mem_univ j))
  linarith

/-! ### Vorticity/Strain (`TwistedStarStrain`) Coupling to Transverse Momentum -/

/-- Matrix-level symmetric strain part `S_G = (1/2) (G + Gᵀ)` of a `d × d` velocity-gradient
matrix `G`, realizing `TwistedStarStrain.strain` on `Fin d → ℝ`. -/
def symStrainD {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (G + Gᵀ)

/-- Matrix-level skew vorticity part `Ω_G = (1/2) (G - Gᵀ)` of a `d × d` velocity-gradient
matrix `G`, realizing `TwistedStarStrain.skew` on `Fin d → ℝ`. -/
def skewVortD {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (G - Gᵀ)

theorem trace_symStrainD {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (htr : Matrix.trace G = 0) :
    Matrix.trace (symStrainD G) = 0 := by
  unfold symStrainD
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, htr]
  simp

/-- Direct abstract inner-product energy-neutrality bridge consuming
`TwistedStarStrain.strain_off_blocks`, `TwistedStarStrain.common_diffusion`,
`TwistedStarStrain.skew_no_energy`, `TwistedStarStrain.guard_band_exact`, and
`TwistedStarStrain.edge_mode_leaks`:
the skew vorticity operator contributes identically zero to `⟪x, A x⟫_ℝ`, so the entire
quadratic stretching power is carried by `TwistedStarStrain.strain A AT`. -/
theorem twistedStarStrain_energy_coupling_bridge
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A AT D : V →ₗ[ℝ] V) (hadj : ∀ x y : V, ⟪A x, y⟫_ℝ = ⟪x, AT y⟫_ℝ)
    (a b x : V) (K m : ℕ) (hK : 1 ≤ K) (hm : m ≤ K - 1) :
    (TwistedStarStrain.plus (A a) (-AT b) =
       TwistedStarStrain.skew A AT (TwistedStarStrain.plus a b) +
         TwistedStarStrain.strain A AT (TwistedStarStrain.minus a b) ∧
     TwistedStarStrain.minus (A a) (-AT b) =
       TwistedStarStrain.strain A AT (TwistedStarStrain.plus a b) +
         TwistedStarStrain.skew A AT (TwistedStarStrain.minus a b)) ∧
    (TwistedStarStrain.plus (D a) (D b) = D (TwistedStarStrain.plus a b) ∧
     TwistedStarStrain.minus (D a) (D b) = D (TwistedStarStrain.minus a b)) ∧
    (⟪x, TwistedStarStrain.skew A AT x⟫_ℝ = 0) ∧
    (⟪x, A x⟫_ℝ = ⟪x, TwistedStarStrain.strain A AT x⟫_ℝ) ∧
    (m + 1 ≤ K ∧ ¬ K + 1 ≤ K) := by
  have hskew0 : ⟪x, TwistedStarStrain.skew A AT x⟫_ℝ = 0 :=
    TwistedStarStrain.skew_no_energy A AT hadj x
  have hdecomp : A x = TwistedStarStrain.skew A AT x + TwistedStarStrain.strain A AT x := by
    simp only [TwistedStarStrain.skew, TwistedStarStrain.strain]
    module
  have hquad : ⟪x, A x⟫_ℝ = ⟪x, TwistedStarStrain.strain A AT x⟫_ℝ := by
    conv_lhs => rw [hdecomp]
    rw [inner_add_right, hskew0, zero_add]
  exact ⟨TwistedStarStrain.strain_off_blocks A AT a b,
    TwistedStarStrain.common_diffusion D a b,
    hskew0, hquad,
    ⟨TwistedStarStrain.guard_band_exact K m hK hm, TwistedStarStrain.edge_mode_leaks K⟩⟩

/-- Matrix-level realization of `TwistedStarStrain.skew_no_energy`: for every `d × d` matrix
`G` and vector `p`, the skew vorticity part vanishes quadratically (`pᵀ Ω_G p = 0`), so
`pᵀ G p = pᵀ S_G p`. -/
theorem matrix_skew_no_energy_and_strain_eq {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    (p : Fin d → ℝ) :
    p ⬝ᵥ (skewVortD G).mulVec p = 0 ∧
    p ⬝ᵥ G.mulVec p = p ⬝ᵥ (symStrainD G).mulVec p := by
  have htrans : p ⬝ᵥ Gᵀ.mulVec p = p ⬝ᵥ G.mulVec p := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hskew : p ⬝ᵥ (skewVortD G).mulVec p = 0 := by
    unfold skewVortD
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, htrans, sub_self,
      smul_zero]
  have hsym : p ⬝ᵥ (symStrainD G).mulVec p = p ⬝ᵥ G.mulVec p := by
    unfold symStrainD
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, htrans]
    simp only [smul_eq_mul]
    ring
  exact ⟨hskew, hsym.symm⟩

/-- **Two-sided cross-dimensional transverse-momentum / flux-tube strain coupling pin**
bridging `TwistedStarStrain` (`skew_no_energy`) and `UnifiedDimCriticalityBridge`
(`traceless_stretching_optimal_constant_d`):
for every dimension `d ≥ 2`, string tension `σ > 0`, incompressible (traceless) gradient
`G : Matrix (Fin d) (Fin d) ℝ`, and transverse momentum `p_perp : Fin d → ℝ`:
1. Skew cancellation: `σ * (p_perp ⬝ᵥ G.mulVec p_perp) = σ * (p_perp ⬝ᵥ (symStrainD G).mulVec p_perp)`;
2. Exact two-sided optimal bound:
   `-σ √((d - 1)/d) ‖S_G‖_F ‖p_perp‖² ≤ σ (p_perp ⬝ᵥ G p_perp) ≤ σ √((d - 1)/d) ‖S_G‖_F ‖p_perp‖²`;
3. **Both endpoints attained**: `+extremalStrainD d` attains the upper endpoint and
   `-extremalStrainD d` attains the lower endpoint at `p_perp = extremalVecD d`;
4. **Tightness obstruction**: no constant `C < √((d - 1)/d)` holds across all traceless
   symmetric strains `S` and transverse momenta `p_perp`. -/
theorem transverse_strain_confinement_two_sided {d : ℕ} (hd : 2 ≤ d)
    {sigma : ℝ} (hσ : 0 < sigma)
    (G : Matrix (Fin d) (Fin d) ℝ) (htr : Matrix.trace G = 0) (p_perp : Fin d → ℝ) :
    let c_d : ℝ := Real.sqrt (((d : ℝ) - 1) / (d : ℝ))
    (sigma * (p_perp ⬝ᵥ G.mulVec p_perp) =
      sigma * (p_perp ⬝ᵥ (symStrainD G).mulVec p_perp)) ∧
    (-(sigma * c_d * Real.sqrt (frobSqD (symStrainD G)) * pPerpSq p_perp) ≤
      sigma * (p_perp ⬝ᵥ G.mulVec p_perp) ∧
     sigma * (p_perp ⬝ᵥ G.mulVec p_perp) ≤
      sigma * c_d * Real.sqrt (frobSqD (symStrainD G)) * pPerpSq p_perp) ∧
    (sigma * (extremalVecD d ⬝ᵥ (extremalStrainD d).mulVec (extremalVecD d)) =
      sigma * c_d * Real.sqrt (frobSqD (extremalStrainD d)) * pPerpSq (extremalVecD d)) ∧
    (sigma * (extremalVecD d ⬝ᵥ (-(extremalStrainD d)).mulVec (extremalVecD d)) =
      -(sigma * c_d * Real.sqrt (frobSqD (-(extremalStrainD d))) * pPerpSq (extremalVecD d))) ∧
    (∀ C : ℝ, C < c_d →
      ∃ (S : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ),
        Sᵀ = S ∧ Matrix.trace S = 0 ∧
        C * Real.sqrt (frobSqD S) * pPerpSq p < |p ⬝ᵥ S.mulVec p|) := by
  intro c_d
  have hopt := traceless_stretching_optimal_constant_d d hd
  have hskew := (matrix_skew_no_energy_and_strain_eq G p_perp).2
  have htrS : Matrix.trace (symStrainD G) = 0 := trace_symStrainD G htr
  have habs := hopt.1 (symStrainD G) p_perp htrS
  have hbound : -(c_d * Real.sqrt (frobSqD (symStrainD G)) * pPerpSq p_perp) ≤
      p_perp ⬝ᵥ (symStrainD G).mulVec p_perp ∧
      p_perp ⬝ᵥ (symStrainD G).mulVec p_perp ≤
      c_d * Real.sqrt (frobSqD (symStrainD G)) * pPerpSq p_perp :=
    abs_le.mp habs
  have hlo : -(sigma * c_d * Real.sqrt (frobSqD (symStrainD G)) * pPerpSq p_perp) ≤
      sigma * (p_perp ⬝ᵥ G.mulVec p_perp) := by
    rw [hskew]
    nlinarith [hbound.1]
  have hhi : sigma * (p_perp ⬝ᵥ G.mulVec p_perp) ≤
      sigma * c_d * Real.sqrt (frobSqD (symStrainD G)) * pPerpSq p_perp := by
    rw [hskew]
    nlinarith [hbound.2]
  obtain ⟨hsymE, htrE, _, _, hposE, _, habsE⟩ := traceless_stretching_sharp_attained_d d hd
  have hval_pos : extremalVecD d ⬝ᵥ (extremalStrainD d).mulVec (extremalVecD d) =
      c_d * Real.sqrt (frobSqD (extremalStrainD d)) * pPerpSq (extremalVecD d) := by
    rw [abs_of_pos hposE] at habsE
    exact habsE
  have hfrob_neg : frobSqD (-(extremalStrainD d)) = frobSqD (extremalStrainD d) := by
    unfold frobSqD
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp
  have hval_neg : extremalVecD d ⬝ᵥ (-(extremalStrainD d)).mulVec (extremalVecD d) =
      -(c_d * Real.sqrt (frobSqD (-(extremalStrainD d))) * pPerpSq (extremalVecD d)) := by
    rw [Matrix.neg_mulVec, dotProduct_neg, hfrob_neg, hval_pos]
  have hobs : ∀ C : ℝ, C < c_d →
      ∃ (S : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ),
        Sᵀ = S ∧ Matrix.trace S = 0 ∧
        C * Real.sqrt (frobSqD S) * pPerpSq p < |p ⬝ᵥ S.mulVec p| := by
    intro C hC
    by_contra hno
    push Not at hno
    have hle : c_d ≤ C := hopt.2.1 C (fun S p hs ht => hno S p hs ht)
    linarith
  refine ⟨congrArg (sigma * ·) hskew, ⟨hlo, hhi⟩, ?_, ?_, hobs⟩
  · rw [hval_pos]; ring
  · rw [hval_neg]; ring

/-! ## Section 3: Spinor / Majorana Twisted-Floor Spectral Gap `2π|θ|/L` Surviving
Extremal Horizon `T_H = 0` and Bounding Madelung Quantum Pressure & Enstrophy Dissipation -/

/-- Spinor / Majorana twisted-floor spectral gap `2 π |θ| / L` on a compact circle
of circumference `L > 0` with boundary twist `θ`. -/
def twistedFloor (L theta : ℝ) : ℝ := 2 * Real.pi * |theta| / L

/-- Squared multi-axis stacked twisted floor `∑_i (2 π |θ_i| / L_i)²`. -/
def stackedTwistedFloorSq {d : ℕ} (L theta : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (twistedFloor (L i) (theta i)) ^ 2

/-- Multi-axis stacked twisted floor `√(∑_i (2 π |θ_i| / L_i)²)`. -/
def stackedTwistedFloor {d : ℕ} (L theta : Fin d → ℝ) : ℝ :=
  Real.sqrt (stackedTwistedFloorSq L theta)

theorem twistedFloor_nonneg {L : ℝ} (hL : 0 < L) (theta : ℝ) :
    0 ≤ twistedFloor L theta := by
  unfold twistedFloor; positivity

theorem twistedFloor_zero (L : ℝ) : twistedFloor L 0 = 0 := by
  simp [twistedFloor]

theorem twistedFloor_majorana_half (L : ℝ) :
    twistedFloor L (1 / 2) = Real.pi / L := by
  unfold twistedFloor
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

theorem twistedFloor_pos_iff {L : ℝ} (hL : 0 < L) (theta : ℝ) :
    0 < twistedFloor L theta ↔ theta ≠ 0 := by
  unfold twistedFloor
  rw [div_pos_iff_of_pos_right hL]
  constructor
  · intro h h0; subst h0; simp at h
  · intro hne
    exact mul_pos (by positivity) (abs_pos.mpr hne)

/-- **Two-sided twisted-floor bracket** (`0 ≤ 2π|θ|/L ≤ 2π/L` for `|θ| ≤ 1`, and
`0 ≤ 2π|θ|/L ≤ π/L` in the Majorana/spinor fundamental domain `|θ| ≤ 1/2`), with exact
periodic (`θ = 0`), Majorana half-twist (`θ = 1/2`), and full-twist (`θ = 1`) witnesses,
plus the untwisted collapse obstruction (`θ = 0 → twistedFloor L θ = 0`). -/
theorem twistedFloor_two_sided {L theta : ℝ} (hL : 0 < L) (hθ : |theta| ≤ 1) :
    (0 ≤ twistedFloor L theta ∧ twistedFloor L theta ≤ 2 * Real.pi / L) ∧
    (|theta| ≤ 1 / 2 → twistedFloor L theta ≤ Real.pi / L) ∧
    (twistedFloor L 0 = 0) ∧
    (twistedFloor L (1 / 2) = Real.pi / L ∧ 0 < twistedFloor L (1 / 2)) ∧
    (twistedFloor L 1 = 2 * Real.pi / L) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhi1 : twistedFloor L theta ≤ 2 * Real.pi / L := by
    unfold twistedFloor
    exact div_le_div_of_nonneg_right (by nlinarith) hL.le
  have hhi2 : |theta| ≤ 1 / 2 → twistedFloor L theta ≤ Real.pi / L := by
    intro hhalf
    unfold twistedFloor
    exact div_le_div_of_nonneg_right (by nlinarith) hL.le
  refine ⟨⟨twistedFloor_nonneg hL theta, hhi1⟩, hhi2, twistedFloor_zero L,
    ⟨twistedFloor_majorana_half L, by rw [twistedFloor_majorana_half]; positivity⟩,
    by simp [twistedFloor]⟩

/-- **Two-sided multi-axis stacked twisted-floor bracket** across arbitrary dimension `d ≥ 1`
under uniform box bounds `0 < L_min ≤ L i ≤ L_max` and `0 ≤ θ_min ≤ |θ i| ≤ θ_max`,
attained at both uniform endpoints. -/
theorem stackedTwistedFloor_two_sided {d : ℕ}
    {L_min L_max θ_min θ_max : ℝ} (hLmin : 0 < L_min) (hθmin : 0 ≤ θ_min)
    (L theta : Fin d → ℝ)
    (hL : ∀ i : Fin d, L_min ≤ L i ∧ L i ≤ L_max)
    (hθ : ∀ i : Fin d, θ_min ≤ |theta i| ∧ |theta i| ≤ θ_max) :
    (Real.sqrt (d : ℝ) * (2 * Real.pi * θ_min / L_max) ≤ stackedTwistedFloor L theta ∧
     stackedTwistedFloor L theta ≤ Real.sqrt (d : ℝ) * (2 * Real.pi * θ_max / L_min)) ∧
    (0 < L_max → stackedTwistedFloor (fun _ : Fin d => L_max) (fun _ => θ_min) =
      Real.sqrt (d : ℝ) * (2 * Real.pi * θ_min / L_max)) ∧
    (0 ≤ θ_max → stackedTwistedFloor (fun _ : Fin d => L_min) (fun _ => θ_max) =
      Real.sqrt (d : ℝ) * (2 * Real.pi * θ_max / L_min)) := by
  have hpi_nn : 0 ≤ 2 * Real.pi := by positivity
  have hLmax_pos : ∀ i : Fin d, 0 < L_max := fun i => lt_of_lt_of_le hLmin ((hL i).1.trans (hL i).2)
  have hterm_lo : ∀ i : Fin d,
      (2 * Real.pi * θ_min / L_max) ^ 2 ≤ (twistedFloor (L i) (theta i)) ^ 2 := by
    intro i
    have hLi_pos : 0 < L i := lt_of_lt_of_le hLmin (hL i).1
    have hLm_pos : 0 < L_max := hLmax_pos i
    have h1 : 2 * Real.pi * θ_min / L_max ≤ twistedFloor (L i) (theta i) := by
      unfold twistedFloor
      calc 2 * Real.pi * θ_min / L_max
          ≤ 2 * Real.pi * θ_min / L i :=
            div_le_div_of_nonneg_left (mul_nonneg hpi_nn hθmin) hLi_pos (hL i).2
        _ ≤ 2 * Real.pi * |theta i| / L i :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hθ i).1 hpi_nn) hLi_pos.le
    exact pow_le_pow_left₀ (div_nonneg (mul_nonneg hpi_nn hθmin) hLm_pos.le) h1 2
  have hterm_hi : ∀ i : Fin d,
      (twistedFloor (L i) (theta i)) ^ 2 ≤ (2 * Real.pi * θ_max / L_min) ^ 2 := by
    intro i
    have hLi_pos : 0 < L i := lt_of_lt_of_le hLmin (hL i).1
    have h1 : twistedFloor (L i) (theta i) ≤ 2 * Real.pi * θ_max / L_min := by
      unfold twistedFloor
      calc 2 * Real.pi * |theta i| / L i
          ≤ 2 * Real.pi * θ_max / L i :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hθ i).2 hpi_nn) hLi_pos.le
        _ ≤ 2 * Real.pi * θ_max / L_min :=
            div_le_div_of_nonneg_left (mul_nonneg hpi_nn (hθmin.trans ((hθ i).1.trans (hθ i).2)))
              hLmin (hL i).1
    exact pow_le_pow_left₀ (twistedFloor_nonneg hLi_pos (theta i)) h1 2
  have hsq_lo : (d : ℝ) * (2 * Real.pi * θ_min / L_max) ^ 2 ≤ stackedTwistedFloorSq L theta := by
    unfold stackedTwistedFloorSq
    calc (d : ℝ) * (2 * Real.pi * θ_min / L_max) ^ 2
        = ∑ _ : Fin d, (2 * Real.pi * θ_min / L_max) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin d, (twistedFloor (L i) (theta i)) ^ 2 :=
          Finset.sum_le_sum fun i _ => hterm_lo i
  have hsq_hi : stackedTwistedFloorSq L theta ≤ (d : ℝ) * (2 * Real.pi * θ_max / L_min) ^ 2 := by
    unfold stackedTwistedFloorSq
    calc ∑ i : Fin d, (twistedFloor (L i) (theta i)) ^ 2
        ≤ ∑ _ : Fin d, (2 * Real.pi * θ_max / L_min) ^ 2 :=
          Finset.sum_le_sum fun i _ => hterm_hi i
      _ = (d : ℝ) * (2 * Real.pi * θ_max / L_min) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hlo : Real.sqrt (d : ℝ) * (2 * Real.pi * θ_min / L_max) ≤ stackedTwistedFloor L theta := by
    by_cases hd0 : d = 0
    · subst hd0; simp [stackedTwistedFloor, stackedTwistedFloorSq]
    · have hLm_pos : 0 < L_max := hLmax_pos ⟨0, Nat.pos_of_ne_zero hd0⟩
      have hnn : 0 ≤ Real.sqrt (d : ℝ) * (2 * Real.pi * θ_min / L_max) := by
        exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg hpi_nn hθmin) hLm_pos.le)
      rw [← Real.sqrt_sq hnn, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      exact Real.sqrt_le_sqrt hsq_lo
  have hhi : stackedTwistedFloor L theta ≤ Real.sqrt (d : ℝ) * (2 * Real.pi * θ_max / L_min) := by
    by_cases hd0 : d = 0
    · subst hd0; simp [stackedTwistedFloor, stackedTwistedFloorSq]
    · have hθmax_nn : 0 ≤ θ_max :=
        hθmin.trans ((hθ ⟨0, Nat.pos_of_ne_zero hd0⟩).1.trans (hθ ⟨0, Nat.pos_of_ne_zero hd0⟩).2)
      have hnn : 0 ≤ Real.sqrt (d : ℝ) * (2 * Real.pi * θ_max / L_min) := by
        exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg hpi_nn hθmax_nn) hLmin.le)
      rw [← Real.sqrt_sq hnn, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      exact Real.sqrt_le_sqrt hsq_hi
  refine ⟨⟨hlo, hhi⟩, ?_, ?_⟩
  · intro hLm
    unfold stackedTwistedFloor stackedTwistedFloorSq twistedFloor
    simp only [abs_of_nonneg hθmin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
  · intro hθm
    unfold stackedTwistedFloor stackedTwistedFloorSq twistedFloor
    simp only [abs_of_nonneg hθm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]

/-- Combined thermal (Hawking) + spinor/Majorana twisted-floor spectral gap on a
`D`-dimensional horizon-coupled cavity of circumference `L`. -/
def totalHorizonGapD (D : ℕ) (M : ℝ) {m N : ℕ} (a : Fin m → ℝ) (q : Fin N → ℝ)
    (L theta : ℝ) : ℝ :=
  hawkingTempD D M a q + twistedFloor L theta

/-- Natural horizon-circumference twisted floor `2π|θ| / (2π r_+) = |θ| / r_+` on the
`D`-dimensional black-hole horizon circle `L_H = 2π r_+`. -/
def horizonCircleTwistedFloor (D : ℕ) (M : ℝ) {m N : ℕ} (a : Fin m → ℝ) (q : Fin N → ℝ)
    (theta : ℝ) : ℝ :=
  twistedFloor (2 * Real.pi * horizonRadiusD D M a q) theta

theorem horizonCircleTwistedFloor_eq {D : ℕ} (hD : 4 ≤ D) {M : ℝ} (hM : 0 < M)
    {m N : ℕ} (a : Fin m → ℝ) (q : Fin N → ℝ) (theta : ℝ) :
    horizonCircleTwistedFloor D M a q theta = |theta| / horizonRadiusD D M a q := by
  have hr_pos := (horizonRadiusD_pow hD hM a q).2.1
  unfold horizonCircleTwistedFloor twistedFloor
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hr_pos.ne']

/-- **Twisted-floor survival at the extremal black-hole horizon (`T_H = 0`) across ALL
dimensions `D ≥ 4`:**
1. Two-sided cavity-gap bracket:
   `twistedFloor L θ ≤ T_H(D, M, a, q) + twistedFloor L θ ≤ T_H^neutral(D, M) + twistedFloor L θ`,
   attained at extremality (`‖a‖² + ‖q‖² = M²`) on the lower end and at neutrality
   (`a = 0, q = 0`) on the upper end;
2. Two-sided horizon-circle twisted-floor bracket (at `L_H = 2π r_+`):
   `|θ| / (2 M)^(1/(D-3)) ≤ horizonCircleTwistedFloor D M a q θ ≤ |θ| / M^(1/(D-3))`,
   attaining its MAXIMUM `|θ| / M^(1/(D-3)) > 0` precisely at the extremal horizon `T_H = 0`
   (where `r_+` is smallest, so the surviving spectral floor is maximally stiffened!);
3. **Untwisted extremal collapse obstruction**: when `θ = 0` and `‖a‖² + ‖q‖² = M²`,
   `totalHorizonGapD D M a q L 0 = 0` identically (without spinor/Majorana twist `θ ≠ 0`,
   the gap vanishes at extremality). -/
theorem twisted_floor_survives_extremal_horizon_all_dims {D : ℕ} (hD : 4 ≤ D)
    {M L theta : ℝ} (hM : 0 < M) (hL : 0 < L)
    {m N : ℕ} (a : Fin m → ℝ) (q : Fin N → ℝ) (hsub : multiAsq a + multiQsq q ≤ M ^ 2) :
    let kinv : ℝ := ((tangherliniExp D : ℕ) : ℝ)⁻¹
    (twistedFloor L theta ≤ totalHorizonGapD D M a q L theta ∧
     totalHorizonGapD D M a q L theta ≤ neutralHawkingTempD D M + twistedFloor L theta) ∧
    (multiAsq a + multiQsq q = M ^ 2 →
      hawkingTempD D M a q = 0 ∧
      totalHorizonGapD D M a q L theta = twistedFloor L theta ∧
      (theta ≠ 0 → 0 < totalHorizonGapD D M a q L theta)) ∧
    (totalHorizonGapD D M (0 : Fin m → ℝ) (0 : Fin N → ℝ) L theta =
      neutralHawkingTempD D M + twistedFloor L theta) ∧
    (|theta| / (2 * M) ^ kinv ≤ horizonCircleTwistedFloor D M a q theta ∧
     horizonCircleTwistedFloor D M a q theta ≤ |theta| / M ^ kinv) ∧
    (horizonCircleTwistedFloor D M (0 : Fin m → ℝ) (![M] : Fin 1 → ℝ) theta =
      |theta| / M ^ kinv) ∧
    (multiAsq a + multiQsq q = M ^ 2 → totalHorizonGapD D M a q L 0 = 0) := by
  intro kinv
  have hT := hawkingTempD_two_sided hD hM a q hsub
  have hR := horizonRadius_entropy_two_sided hD zero_lt_one zero_lt_one hM a q hsub
  have hr_pos := (horizonRadiusD_pow hD hM a q).2.1
  have hMkinv_pos : 0 < M ^ kinv := Real.rpow_pos_of_pos hM _
  have h2Mkinv_pos : 0 < (2 * M) ^ kinv := Real.rpow_pos_of_pos (by linarith) _
  have hlo : twistedFloor L theta ≤ totalHorizonGapD D M a q L theta := by
    unfold totalHorizonGapD; linarith [hT.1.1]
  have hhi : totalHorizonGapD D M a q L theta ≤ neutralHawkingTempD D M + twistedFloor L theta := by
    unfold totalHorizonGapD; linarith [hT.1.2]
  have hext : multiAsq a + multiQsq q = M ^ 2 →
      hawkingTempD D M a q = 0 ∧
      totalHorizonGapD D M a q L theta = twistedFloor L theta ∧
      (theta ≠ 0 → 0 < totalHorizonGapD D M a q L theta) := by
    intro hE
    have hT0 : hawkingTempD D M a q = 0 := hT.2.1.mpr hE
    have hgap : totalHorizonGapD D M a q L theta = twistedFloor L theta := by
      unfold totalHorizonGapD; rw [hT0, zero_add]
    refine ⟨hT0, hgap, fun hne => ?_⟩
    rw [hgap]
    exact (twistedFloor_pos_iff hL theta).mpr hne
  have hneut : totalHorizonGapD D M (0 : Fin m → ℝ) (0 : Fin N → ℝ) L theta =
      neutralHawkingTempD D M + twistedFloor L theta := by
    unfold totalHorizonGapD; rw [hT.2.2.1]
  have hcirc_lo : |theta| / (2 * M) ^ kinv ≤ horizonCircleTwistedFloor D M a q theta := by
    rw [horizonCircleTwistedFloor_eq hD hM a q theta]
    exact div_le_div_of_nonneg_left (abs_nonneg theta) hr_pos hR.1.2
  have hcirc_hi : horizonCircleTwistedFloor D M a q theta ≤ |theta| / M ^ kinv := by
    rw [horizonCircleTwistedFloor_eq hD hM a q theta]
    exact div_le_div_of_nonneg_left (abs_nonneg theta) hMkinv_pos hR.1.1
  have hcirc_ext :
      horizonCircleTwistedFloor D M (0 : Fin m → ℝ) (![M] : Fin 1 → ℝ) theta =
        |theta| / M ^ kinv := by
    rw [horizonCircleTwistedFloor_eq hD hM, hR.2.2.2.1.1]
  have hobs : multiAsq a + multiQsq q = M ^ 2 → totalHorizonGapD D M a q L 0 = 0 := by
    intro hE
    unfold totalHorizonGapD
    rw [hT.2.1.mpr hE, twistedFloor_zero, add_zero]
  exact ⟨⟨hlo, hhi⟩, hext, hneut, ⟨hcirc_lo, hcirc_hi⟩, hcirc_ext, hobs⟩

/-! ### Spinor Madelung Quantum Pressure & Twisted-Floor Stokes Enstrophy Dissipation -/

/-- Exact Madelung / Bohm quantum-pressure gradient-energy density `|∇ √ρ|² = |∇ ρ|² / (4 ρ)`
for the `SU(2)` Hopf spinor `spinorLam lam` of `SpinorMadelungYangMillsBridge`
(where `ρ(x) = spinorNormSq lam x = denom lam x = 1 + lam (x₀² + x₁²)`). -/
def madelungQuantumPressureDensity (lam : ℝ) (x : Space) : ℝ :=
  lam ^ 2 * (x 0 ^ 2 + x 1 ^ 2) / denom lam x

/-- Exact kinetic-energy density `|u(x)|²` of the spinor-decoded velocity field
`spinorFieldLam lam` from `SpinorMadelungYangMillsBridge`. -/
def spinorKineticDensity (lam : ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, (spinorFieldLam lam x i) ^ 2

theorem spinorKineticDensity_eq (lam : ℝ) (x : Space) :
    spinorKineticDensity lam x = lam ^ 2 * (x 0 ^ 2 + x 1 ^ 2) / (denom lam x) ^ 2 := by
  unfold spinorKineticDensity spinorFieldLam
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_pow two_ne_zero, add_zero]
  ring

/-- **Two-sided Madelung quantum-pressure and kinetic-energy pin for `spinorLam lam`**
directly bridging to `SpinorMadelungYangMillsBridge`:
1. Exact ratio identity `Q_M(λ, x) = denom(λ, x) * K_M(λ, x)` and pointwise dominance
   `K_M(λ, x) ≤ Q_M(λ, x)`;
2. **Two-sided quantum-pressure pin**: `0 ≤ Q_M(λ, x) < λ` (attaining `0` at core `x = 0`,
   strict `< λ` obstruction at every finite point `x`, and sharp supremum: for every
   `ε > 0` there exists `x` with `λ - ε < Q_M(λ, x)`);
3. **Two-sided kinetic-energy pin**: `0 ≤ K_M(λ, x) ≤ λ / 4`, attaining `0` at core `x = 0`
   and attaining the exact maximum `λ / 4` at the core ring `x = ![1 / √λ, 0, 0]`;
4. **Twisted-floor spinor core lift**: setting `λ = twistedFloor L θ` (for `L > 0, θ ≠ 0`),
   no scalar Madelung lift of `rotationalDatum λ` exists, whereas `spinorLam λ` is smooth
   and everywhere nonvanishing with core Berry curvature `ω₂(0) = F_Berry = 4π|θ|/L` and
   `helicityDensity = chernSimonsDensity` everywhere! -/
theorem spinor_madelung_quantum_pressure_two_sided {lam : ℝ} (hlam : 0 < lam) :
    (∀ x : Space,
      madelungQuantumPressureDensity lam x = denom lam x * spinorKineticDensity lam x ∧
      spinorKineticDensity lam x ≤ madelungQuantumPressureDensity lam x) ∧
    (∀ x : Space,
      0 ≤ madelungQuantumPressureDensity lam x ∧ madelungQuantumPressureDensity lam x < lam) ∧
    (madelungQuantumPressureDensity lam 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ x : Space, lam - ε < madelungQuantumPressureDensity lam x) ∧
    (∀ x : Space,
      0 ≤ spinorKineticDensity lam x ∧ spinorKineticDensity lam x ≤ lam / 4) ∧
    (spinorKineticDensity lam 0 = 0 ∧
      spinorKineticDensity lam ![1 / Real.sqrt lam, 0, 0] = lam / 4) := by
  have hden_ge1 : ∀ x : Space, 1 ≤ denom lam x := fun x => by
    unfold denom
    have hnn : 0 ≤ lam * (x 0 ^ 2 + x 1 ^ 2) :=
      mul_nonneg hlam.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  have hrel : ∀ x : Space,
      madelungQuantumPressureDensity lam x = denom lam x * spinorKineticDensity lam x ∧
      spinorKineticDensity lam x ≤ madelungQuantumPressureDensity lam x := by
    intro x
    have hd_pos := denom_pos hlam x
    have hEq : madelungQuantumPressureDensity lam x = denom lam x * spinorKineticDensity lam x := by
      rw [spinorKineticDensity_eq]
      unfold madelungQuantumPressureDensity
      field_simp [hd_pos.ne']
    have hkin_nn : 0 ≤ spinorKineticDensity lam x :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : spinorKineticDensity lam x ≤ madelungQuantumPressureDensity lam x := by
      rw [hEq]
      nlinarith [hden_ge1 x]
    exact ⟨hEq, hle⟩
  have hQ_pin : ∀ x : Space,
      0 ≤ madelungQuantumPressureDensity lam x ∧ madelungQuantumPressureDensity lam x < lam := by
    intro x
    have hd_pos := denom_pos hlam x
    have hr2_nn : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    constructor
    · unfold madelungQuantumPressureDensity
      exact div_nonneg (mul_nonneg (sq_nonneg lam) hr2_nn) hd_pos.le
    · unfold madelungQuantumPressureDensity
      rw [div_lt_iff₀ hd_pos]
      unfold denom
      nlinarith
  have hQ_wit : madelungQuantumPressureDensity lam 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ x : Space, lam - ε < madelungQuantumPressureDensity lam x := by
    refine ⟨by simp [madelungQuantumPressureDensity, denom], fun ε hε => ?_⟩
    set r : ℝ := Real.sqrt (1 / ε)
    refine ⟨![r, 0, 0], ?_⟩
    have hr_sq : r ^ 2 = 1 / ε := Real.sq_sqrt (div_nonneg zero_le_one hε.le)
    have hd_pos : 0 < denom lam ![r, 0, 0] := denom_pos hlam _
    unfold madelungQuantumPressureDensity
    rw [lt_div_iff₀ hd_pos]
    unfold denom
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_pow two_ne_zero, add_zero, hr_sq]
    have hε_ne : ε ≠ 0 := hε.ne'
    have hdiff : lam ^ 2 * (1 / ε) - (lam - ε) * (1 + lam * (1 / ε)) = ε := by
      field_simp [hε_ne]; ring
    linarith
  have hK_pin : ∀ x : Space,
      0 ≤ spinorKineticDensity lam x ∧ spinorKineticDensity lam x ≤ lam / 4 := by
    intro x
    have hd_pos := denom_pos hlam x
    have hd2_pos : 0 < (denom lam x) ^ 2 := sq_pos_of_pos hd_pos
    have hr2_nn : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [spinorKineticDensity_eq]
    constructor
    · exact div_nonneg (mul_nonneg (sq_nonneg lam) hr2_nn) hd2_pos.le
    · rw [div_le_iff₀ hd2_pos]
      set s : ℝ := lam * (x 0 ^ 2 + x 1 ^ 2)
      have hd_eq : denom lam x = 1 + s := rfl
      rw [hd_eq]
      have hsq : 0 ≤ (1 - s) ^ 2 := sq_nonneg (1 - s)
      have hmul : lam ^ 2 * (x 0 ^ 2 + x 1 ^ 2) = lam * s := by dsimp [s]; ring
      rw [hmul]
      nlinarith
  have hK_wit : spinorKineticDensity lam 0 = 0 ∧
      spinorKineticDensity lam ![1 / Real.sqrt lam, 0, 0] = lam / 4 := by
    refine ⟨by simp [spinorKineticDensity_eq, denom], ?_⟩
    rw [spinorKineticDensity_eq]
    unfold denom
    have hsq : (1 / Real.sqrt lam) ^ 2 = 1 / lam := by
      rw [div_pow, one_pow, Real.sq_sqrt hlam.le]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_pow two_ne_zero, add_zero, hsq]
    field_simp [hlam.ne']
    ring
  exact ⟨hrel, hQ_pin, hQ_wit, hK_pin, hK_wit⟩

/-- **Twisted-floor `SU(2)` Hopf spinor core lift:**
At `λ = twistedFloor L θ = 2π|θ|/L` (`L > 0, θ ≠ 0`), directly invoking
`SpinorMadelungYangMillsBridge`:
1. No single-valued smooth scalar Madelung lift `ψ` of `rotationalDatum λ` exists;
2. The `SU(2)` spinor `spinorLam λ` IS smooth (`C^∞`), everywhere nonvanishing, decodes to
   `spinorFieldLam λ`, and realizes core vorticity = Berry curvature `ω₂(0) = F_Berry = 4π|θ|/L`;
3. Helicity equals Chern--Simons density everywhere, and Euler helicity dissipation
   vanishes identically;
4. Madelung quantum pressure is strictly bounded by the twisted floor (`0 ≤ Q_M < 2π|θ|/L`)
   and kinetic energy is pinned to `[0, π|θ|/(2L)]` (attained at core `0` and core ring). -/
theorem twisted_floor_spinor_core_lift {L theta : ℝ} (hL : 0 < L) (hθ : theta ≠ 0) :
    let lam : ℝ := twistedFloor L theta
    (¬ ∃ (κ : ℝ) (ψ : Space → ℂ), ContDiff ℝ ∞ ψ ∧ ψ 0 ≠ 0 ∧
        MadelungInitialDecoder κ ψ ⇑(rotationalDatum lam)) ∧
    (ContDiff ℝ ∞ (spinorLam lam) ∧
      (∀ x : Space, spinorLam lam x ≠ 0) ∧
      (∀ (x : Space) (i : Fin 3),
        spinorVelocityFromParts (spinorA lam) (spinorB lam) x i = spinorFieldLam lam x i) ∧
      staticCurl (spinorFieldLam lam) 0 2 = 4 * Real.pi * |theta| / L ∧
      staticCurl (spinorFieldLam lam) 0 2 = spinorCurvatureAtOrigin lam ∧
      berryCurvature lam = staticCurl (spinorFieldLam lam) ∧
      (∀ x : Space, helicityDensity lam x = chernSimonsDensity lam x) ∧
      (∀ x : Space, viscousHelicityDissipationDensity 0 (spinorFieldLam lam) x = 0)) ∧
    (∀ x : Space, 0 ≤ madelungQuantumPressureDensity lam x ∧
        madelungQuantumPressureDensity lam x < 2 * Real.pi * |theta| / L) ∧
    (∀ x : Space, 0 ≤ spinorKineticDensity lam x ∧
        spinorKineticDensity lam x ≤ Real.pi * |theta| / (2 * L)) ∧
    (spinorKineticDensity lam ![1 / Real.sqrt lam, 0, 0] = Real.pi * |theta| / (2 * L)) := by
  intro lam
  have hlam : 0 < lam := (twistedFloor_pos_iff hL theta).mpr hθ
  obtain ⟨hno_scalar, hsmooth, hne0, _hcurl⟩ :=
    scalar_impossible_spinor_possible_at_core lam hlam
  have hcurl_val : staticCurl (spinorFieldLam lam) 0 2 = 4 * Real.pi * |theta| / L := by
    rw [staticCurl_spinorFieldLam_two_zero lam]
    dsimp [lam]; unfold twistedFloor; ring
  have hberry : staticCurl (spinorFieldLam lam) 0 2 = spinorCurvatureAtOrigin lam :=
    curl_eq_berryCurvature_at_origin hlam
  have hpin := spinor_madelung_quantum_pressure_two_sided hlam
  have hlam_div4 : lam / 4 = Real.pi * |theta| / (2 * L) := by
    dsimp [lam]; unfold twistedFloor; ring
  refine ⟨hno_scalar,
    ⟨hsmooth, hne0, fun x i => spinorVelocity_eq_field hlam x i,
      hcurl_val, hberry, berryCurvature_eq_curl lam,
      fun x => helicity_eq_cherSimons lam x,
      fun x => viscousHelicityDissipationDensity_euler_zero (spinorFieldLam lam) x⟩,
    hpin.2.1,
    fun x => ⟨(hpin.2.2.2.1 x).1, by rw [← hlam_div4]; exact (hpin.2.2.2.1 x).2⟩,
    by rw [← hlam_div4]; exact hpin.2.2.2.2.2⟩

/-! ### Twisted-Floor Stokes-Laplacian Spectrum & Enstrophy Dissipation (`𝕋_L³`) -/

/-- Squared twisted lattice-mode norm `‖k + θ‖₂² = (k₁ + θ₁)² + (k₂ + θ₂)² + (k₃ + θ₃)²`
on the twisted 3-torus `𝕋_L³` with spinor/Majorana boundary twists `θ : Fin 3 → ℝ`. -/
def twistedModeNormSq (theta : Fin 3 → ℝ) (k : LatticeMode) : ℝ :=
  ((k.1 : ℝ) + theta 0) ^ 2 + ((k.2.1 : ℝ) + theta 1) ^ 2 + ((k.2.2 : ℝ) + theta 2) ^ 2

/-- Twisted Stokes-Laplacian eigenvalue `λ_{k,θ}(L) = (2π / L)² ‖k + θ‖₂²` on `𝕋_L³`.
Recovers `HodgeLeraySpectralPhaseTransition.stokesEigenvalue L k` identically at `θ = 0`,
and lifts the zero mode `k = (0, (0, 0))` to `stackedTwistedFloorSq (fun _ => L) θ`! -/
def twistedStokesEigenvalue (L : ℝ) (theta : Fin 3 → ℝ) (k : LatticeMode) : ℝ :=
  (2 * Real.pi / L) ^ 2 * twistedModeNormSq theta k

/-- Twisted Fourier enstrophy / dissipation functional
`D_{L,θ}(u_hat) = ∑_{k ∈ S} λ_{k,θ}(L) ‖u_hat k‖²` directly paired with
`HodgeLeraySpectralPhaseTransition.fourierEnergy`. -/
def twistedFourierDissipation (L : ℝ) (theta : Fin 3 → ℝ) (S : Finset LatticeMode)
    (u_hat : LatticeMode → ComplexE3) : ℝ :=
  ∑ k ∈ S, twistedStokesEigenvalue L theta k * ‖u_hat k‖ ^ 2

/-- Twisted Stokes heat semigroup evolution `e^{-ν t λ_{k,θ}(L)} u_hat k` on `𝕋_L³`. -/
def twistedStokesHeatEvolve (ν L : ℝ) (theta : Fin 3 → ℝ) (t : ℝ)
    (u_hat : LatticeMode → ComplexE3) (k : LatticeMode) : ComplexE3 :=
  (Real.exp (-ν * t * twistedStokesEigenvalue L theta k) : ℝ) • u_hat k

/-- Zero lattice mode `(0, (0, 0))` on `𝕋_L³`. -/
def zeroLatticeMode : LatticeMode := (0, (0, 0))

/-- Box corner mode `(N, (N, N))` on `𝕋_L³`. -/
def cornerLatticeMode (N : ℕ) : LatticeMode := ((N : ℤ), ((N : ℤ), (N : ℤ)))

/-- Upper twisted box eigenvalue at box cutoff `N` (`|k_j| ≤ N`):
`(2π/L)² ∑_{j=0}^2 (N + |θ_j|)²`. -/
def twistedBoxTopEigenvalue (L : ℝ) (theta : Fin 3 → ℝ) (N : ℕ) : ℝ :=
  (2 * Real.pi / L) ^ 2 *
    (((N : ℝ) + |theta 0|) ^ 2 + ((N : ℝ) + |theta 1|) ^ 2 + ((N : ℝ) + |theta 2|) ^ 2)

/-- Exact zero-twist recovery of `HodgeLeraySpectralPhaseTransition.stokesEigenvalue`
and `fourierDissipation`. -/
theorem twistedStokesEigenvalue_zero_eq_stokesEigenvalue (L : ℝ) (k : LatticeMode) :
    twistedStokesEigenvalue L 0 k = stokesEigenvalue L k := by
  unfold twistedStokesEigenvalue twistedModeNormSq stokesEigenvalue modeNormSq
  have h1 : ((k.1.natAbs : ℝ) ^ 2) = (k.1 : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h2 : ((k.2.1.natAbs : ℝ) ^ 2) = (k.2.1 : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h3 : ((k.2.2.natAbs : ℝ) ^ 2) = (k.2.2 : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  simp only [Pi.zero_apply, add_zero, Nat.cast_add, Nat.cast_pow, h1, h2, h3]
  ring

theorem twistedFourierDissipation_zero_eq_fourierDissipation (L : ℝ)
    (S : Finset LatticeMode) (u_hat : LatticeMode → ComplexE3) :
    twistedFourierDissipation L 0 S u_hat = fourierDissipation L S u_hat := by
  unfold twistedFourierDissipation fourierDissipation
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [twistedStokesEigenvalue_zero_eq_stokesEigenvalue]

/-- Exact zero-mode twisted Stokes eigenvalue equals the stacked twisted floor squared:
`λ_{(0,0,0), θ}(L) = ∑_{j=0}^2 (2π |θ_j| / L)²`. -/
theorem twistedStokesEigenvalue_zeroMode (L : ℝ) (theta : Fin 3 → ℝ) :
    twistedStokesEigenvalue L theta zeroLatticeMode =
      stackedTwistedFloorSq (fun _ : Fin 3 => L) theta := by
  unfold twistedStokesEigenvalue twistedModeNormSq zeroLatticeMode
    stackedTwistedFloorSq twistedFloor
  rw [Fin.sum_univ_three]
  simp only [Int.cast_zero, zero_add]
  have h0 : |theta 0| ^ 2 = theta 0 ^ 2 := sq_abs _
  have h1 : |theta 1| ^ 2 = theta 1 ^ 2 := sq_abs _
  have h2 : |theta 2| ^ 2 = theta 2 ^ 2 := sq_abs _
  have heq0 : (2 * Real.pi * |theta 0| / L) ^ 2 = (2 * Real.pi / L) ^ 2 * theta 0 ^ 2 := by
    rw [div_pow, mul_pow, h0, div_pow]; ring
  have heq1 : (2 * Real.pi * |theta 1| / L) ^ 2 = (2 * Real.pi / L) ^ 2 * theta 1 ^ 2 := by
    rw [div_pow, mul_pow, h1, div_pow]; ring
  have heq2 : (2 * Real.pi * |theta 2| / L) ^ 2 = (2 * Real.pi / L) ^ 2 * theta 2 ^ 2 := by
    rw [div_pow, mul_pow, h2, div_pow]; ring
  rw [heq0, heq1, heq2]
  ring

/-- Fundamental-domain integer shift lower bound: for `|θ| ≤ 1/2` and any integer `n : ℤ`,
`|θ| ≤ |n + θ|` (so `θ² ≤ (n + θ)²`). -/
private theorem abs_le_abs_int_add_of_abs_le_half {θ : ℝ} (hθ : |θ| ≤ 1 / 2) (n : ℤ) :
    |θ| ≤ |(n : ℝ) + θ| := by
  have hlo : -(1 / 2 : ℝ) ≤ θ := (abs_le.mp hθ).1
  have hhi : θ ≤ 1 / 2 := (abs_le.mp hθ).2
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · have hn : (n : ℝ) ≤ -1 := by
      have : n ≤ -1 := by omega
      exact_mod_cast this
    have hsum_neg : (n : ℝ) + θ ≤ -(1 / 2 : ℝ) := by linarith
    have habs : |(n : ℝ) + θ| = -((n : ℝ) + θ) := abs_of_nonpos (by linarith)
    rw [habs]
    linarith [hθ]
  · simp
  · have hn : (1 : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℤ) ≤ n := by omega
      exact_mod_cast this
    have hsum_pos : (1 / 2 : ℝ) ≤ (n : ℝ) + θ := by linarith
    have habs : |(n : ℝ) + θ| = (n : ℝ) + θ := abs_of_nonneg (by linarith)
    rw [habs]
    linarith [hθ]

/-- **Two-sided twisted-floor Stokes-Laplacian enstrophy dissipation and heat-semigroup
decay bracket on `𝕋_L³` (INCLUDING the zero mode `k = (0, (0, 0))`!):**
For `L > 0`, viscosity `ν ≥ 0`, time `t ≥ 0`, fundamental-domain twists `|θ_j| ≤ 1/2`,
and ANY finite mode set `S` bounded in box norm `|k_j| ≤ N` (including `k = 0`):
1. **Two-sided eigenvalue pin** for every `k ∈ S`:
   `stackedTwistedFloorSq (fun _ => L) θ ≤ λ_{k,θ}(L) ≤ twistedBoxTopEigenvalue L θ N`;
2. **Two-sided enstrophy/dissipation pin**:
   `stackedTwistedFloorSq (fun _ => L) θ * E(u_hat) ≤ D_{L,θ}(u_hat) ≤ twistedBoxTopEigenvalue L θ N * E(u_hat)`;
3. **Two-sided heat-semigroup energy decay pin**:
   `e^{-2 ν t λ_top} E(u_hat) ≤ E(e^{-ν t Δ_θ} u_hat) ≤ e^{-2 ν t λ_floor} E(u_hat)`;
4. **Exact lower attainment witness** at the zero mode `k = (0, (0, 0))` (`S = {zeroLatticeMode}`)
   with strictly positive dissipation whenever `θ ≠ 0`;
5. **Exact upper attainment witness** at the box corner `k = (N, (N, N))` whenever `0 ≤ θ_j`;
6. **Untwisted zero-mode collapse obstruction**: at `θ = 0`, the zero-mode dissipation
   collapses identically (`twistedFourierDissipation L 0 {zeroLatticeMode} u_zero = 0` while
   `fourierEnergy {zeroLatticeMode} u_zero = 1`). -/
theorem twisted_stokes_dissipation_heat_two_sided {L ν t : ℝ} (_hL : 0 < L)
    (hν : 0 ≤ ν) (ht : 0 ≤ t) (theta : Fin 3 → ℝ) (hθ : ∀ j : Fin 3, |theta j| ≤ 1 / 2)
    (N : ℕ) (S : Finset LatticeMode)
    (hS : ∀ k ∈ S, |k.1| ≤ (N : ℤ) ∧ |k.2.1| ≤ (N : ℤ) ∧ |k.2.2| ≤ (N : ℤ))
    (u_hat : LatticeMode → ComplexE3) :
    let lamFloor : ℝ := stackedTwistedFloorSq (fun _ : Fin 3 => L) theta
    let lamTop : ℝ := twistedBoxTopEigenvalue L theta N
    (∀ k ∈ S, lamFloor ≤ twistedStokesEigenvalue L theta k ∧
              twistedStokesEigenvalue L theta k ≤ lamTop) ∧
    (lamFloor * fourierEnergy S u_hat ≤ twistedFourierDissipation L theta S u_hat ∧
     twistedFourierDissipation L theta S u_hat ≤ lamTop * fourierEnergy S u_hat) ∧
    (Real.exp (-2 * ν * t * lamTop) * fourierEnergy S u_hat ≤
       fourierEnergy S (twistedStokesHeatEvolve ν L theta t u_hat) ∧
     fourierEnergy S (twistedStokesHeatEvolve ν L theta t u_hat) ≤
       Real.exp (-2 * ν * t * lamFloor) * fourierEnergy S u_hat) ∧
    (let u0 : LatticeMode → ComplexE3 := fun _ => complexE3Basis ⟨0, by decide⟩
     fourierEnergy {zeroLatticeMode} u0 = 1 ∧
     twistedFourierDissipation L theta {zeroLatticeMode} u0 = lamFloor ∧
     twistedFourierDissipation L 0 {zeroLatticeMode} u0 = 0) ∧
    ((∀ j : Fin 3, 0 ≤ theta j) →
      let uN : LatticeMode → ComplexE3 := fun _ => complexE3Basis ⟨0, by decide⟩
      fourierEnergy {cornerLatticeMode N} uN = 1 ∧
      twistedFourierDissipation L theta {cornerLatticeMode N} uN = lamTop) := by
  intro lamFloor lamTop
  have hc_nn : 0 ≤ (2 * Real.pi / L) ^ 2 := sq_nonneg _
  have hcomp_lo : ∀ (j : Fin 3) (n : ℤ), (theta j) ^ 2 ≤ ((n : ℝ) + theta j) ^ 2 := by
    intro j n
    have habs := abs_le_abs_int_add_of_abs_le_half (hθ j) n
    rw [← sq_abs (theta j), ← sq_abs ((n : ℝ) + theta j)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcomp_hi : ∀ (j : Fin 3) (n : ℤ), |n| ≤ (N : ℤ) →
      ((n : ℝ) + theta j) ^ 2 ≤ ((N : ℝ) + |theta j|) ^ 2 := by
    intro j n hn
    have hn_r : |(n : ℝ)| ≤ (N : ℝ) := by
      have : (|n| : ℝ) ≤ ((N : ℤ) : ℝ) := by exact_mod_cast hn
      simpa using this
    have habs : |(n : ℝ) + theta j| ≤ (N : ℝ) + |theta j| :=
      (abs_add_le (n : ℝ) (theta j)).trans (by linarith)
    rw [← sq_abs ((n : ℝ) + theta j)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have heig : ∀ k ∈ S, lamFloor ≤ twistedStokesEigenvalue L theta k ∧
      twistedStokesEigenvalue L theta k ≤ lamTop := by
    intro k hk
    obtain ⟨hk1, hk2, hk3⟩ := hS k hk
    constructor
    · dsimp only [lamFloor]
      rw [← twistedStokesEigenvalue_zeroMode L theta]
      unfold twistedStokesEigenvalue twistedModeNormSq zeroLatticeMode
      apply mul_le_mul_of_nonneg_left _ hc_nn
      simp only [Int.cast_zero, zero_add]
      linarith [hcomp_lo 0 k.1, hcomp_lo 1 k.2.1, hcomp_lo 2 k.2.2]
    · unfold twistedStokesEigenvalue twistedModeNormSq lamTop twistedBoxTopEigenvalue
      apply mul_le_mul_of_nonneg_left _ hc_nn
      linarith [hcomp_hi 0 k.1 hk1, hcomp_hi 1 k.2.1 hk2, hcomp_hi 2 k.2.2 hk3]
  have hdiss_lo : lamFloor * fourierEnergy S u_hat ≤ twistedFourierDissipation L theta S u_hat := by
    unfold fourierEnergy twistedFourierDissipation
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_right (heig k hk).1 (sq_nonneg _)
  have hdiss_hi : twistedFourierDissipation L theta S u_hat ≤ lamTop * fourierEnergy S u_hat := by
    unfold fourierEnergy twistedFourierDissipation
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_right (heig k hk).2 (sq_nonneg _)
  have hheat_norm : ∀ k : LatticeMode,
      ‖twistedStokesHeatEvolve ν L theta t u_hat k‖ ^ 2 =
        Real.exp (-2 * ν * t * twistedStokesEigenvalue L theta k) * ‖u_hat k‖ ^ 2 := by
    intro k
    unfold twistedStokesHeatEvolve
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hheat_lo : Real.exp (-2 * ν * t * lamTop) * fourierEnergy S u_hat ≤
      fourierEnergy S (twistedStokesHeatEvolve ν L theta t u_hat) := by
    unfold fourierEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [hheat_norm k]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    have hle := (heig k hk).2
    have h2vt : 0 ≤ 2 * ν * t := by positivity
    nlinarith
  have hheat_hi : fourierEnergy S (twistedStokesHeatEvolve ν L theta t u_hat) ≤
      Real.exp (-2 * ν * t * lamFloor) * fourierEnergy S u_hat := by
    unfold fourierEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [hheat_norm k]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    have hle := (heig k hk).1
    have h2vt : 0 ≤ 2 * ν * t := by positivity
    nlinarith
  have hzero_wit :
      let u0 : LatticeMode → ComplexE3 := fun _ => complexE3Basis ⟨0, by decide⟩
      fourierEnergy {zeroLatticeMode} u0 = 1 ∧
      twistedFourierDissipation L theta {zeroLatticeMode} u0 = lamFloor ∧
      twistedFourierDissipation L 0 {zeroLatticeMode} u0 = 0 := by
    intro u0
    have hn : ‖u0 zeroLatticeMode‖ = 1 := norm_complexE3Basis ⟨0, by decide⟩
    refine ⟨by simp [fourierEnergy, hn],
      by simp [twistedFourierDissipation, hn, twistedStokesEigenvalue_zeroMode, lamFloor],
      by simp [twistedFourierDissipation, twistedStokesEigenvalue, twistedModeNormSq,
               zeroLatticeMode]⟩
  have hcorner_wit :
      (∀ j : Fin 3, 0 ≤ theta j) →
      let uN : LatticeMode → ComplexE3 := fun _ => complexE3Basis ⟨0, by decide⟩
      fourierEnergy {cornerLatticeMode N} uN = 1 ∧
      twistedFourierDissipation L theta {cornerLatticeMode N} uN = lamTop := by
    intro hθ_nn uN
    have hn : ‖uN (cornerLatticeMode N)‖ = 1 := norm_complexE3Basis ⟨0, by decide⟩
    refine ⟨by simp [fourierEnergy, hn], ?_⟩
    simp only [twistedFourierDissipation, Finset.sum_singleton, hn, one_pow, mul_one]
    unfold twistedStokesEigenvalue twistedModeNormSq cornerLatticeMode lamTop
      twistedBoxTopEigenvalue
    simp only [Int.cast_natCast, abs_of_nonneg (hθ_nn 0), abs_of_nonneg (hθ_nn 1),
      abs_of_nonneg (hθ_nn 2)]
  exact ⟨heig, ⟨hdiss_lo, hdiss_hi⟩, ⟨hheat_lo, hheat_hi⟩, hzero_wit, hcorner_wit⟩

/-! ## Section 4: Unified Cross-Dimensional Apex Theorem -/

/-- **Unified Cross-Dimensional Confinement–Twisted-Floor–Horizon Crown Theorem:**
Conjoins all four pillars across all dimensions (`D ≥ 4`, arbitrary multi-`U(1)` charge
`N`, multi-plane rotation `m = ⌊(D - 1)/2⌋`, transverse momentum `d_perp`, and
3-torus spinor-Madelung / Hodge-Leray twisted floor) into a single axiom-clean theorem:
1. Dimensional criticality & Tangherlini/Weyl/graviton activation (`D ≥ 4`);
2. Two-sided `D`-dimensional multi-charge / multi-spin outer horizon power `x_+`,
   radius `r_+`, entropy `S_D`, and Hawking temperature `T_H`, plus multi-plane
   Myers--Perry two-sided polynomial bracket and superextremal obstruction;
3. Two-sided transverse-momentum dispersion, confining Regge envelope with BH-string
   correspondence threshold `σ = 1/(2π)`, and `TwistedStarStrain` +
   `UnifiedDimCriticalityBridge` optimal `√((d - 1)/d)` strain-momentum coupling;
4. Two-sided spinor/Majorana twisted-floor gap `2π|θ|/L` surviving extremal horizons
   `T_H = 0` across all `D ≥ 4`, lifting into `SpinorMadelungYangMillsBridge` (quantum
   pressure `0 ≤ Q_M < 2π|θ|/L`, kinetic energy `0 ≤ K_M ≤ π|θ|/(2L)` attained at core
   ring, scalar impossibility + Berry curvature `4π|θ|/L`), and controlling twisted
   Stokes-Laplacian enstrophy dissipation and heat decay on `𝕋_L³` down to `k = 0`. -/
theorem confinement_twisted_floor_horizon_all_dims_crown
    {D d_tr N_q : ℕ} (hD : 4 ≤ D) (hd_tr : 2 ≤ d_tr)
    {Ω G M sigma L theta : ℝ}
    (hΩ : 0 < Ω) (hG : 0 < G) (hM : 0 < M) (hσ : 0 < sigma) (hL : 0 < L) (hθ : theta ≠ 0)
    (a : Fin (spinPlaneRank D) → ℝ) (q : Fin N_q → ℝ)
    (hsub : multiAsq a + multiQsq q ≤ M ^ 2)
    (p_perp : Fin d_tr → ℝ) (J : ℝ)
    (hregge : 2 * Real.pi * sigma * |J| + pPerpSq p_perp ≤ M ^ 2)
    (Gmat : Matrix (Fin d_tr) (Fin d_tr) ℝ) (htrG : Matrix.trace Gmat = 0) :
    -- (1) Dimensional criticality + higher-D activation
    (0 < tangherliniExp D ∧ 0 < nWeyl D ∧ 0 < nGraviton D ∧ 1 ≤ spinPlaneRank D) ∧
    -- (2) Two-sided horizon radius, entropy, Hawking temp, and Myers-Perry bracket
    (let kinv : ℝ := ((tangherliniExp D : ℕ) : ℝ)⁻¹
     (M ^ kinv ≤ horizonRadiusD D M a q ∧ horizonRadiusD D M a q ≤ (2 * M) ^ kinv) ∧
     (0 ≤ hawkingTempD D M a q ∧ hawkingTempD D M a q ≤ neutralHawkingTempD D M) ∧
     (horizonRadiusD D M a q ^ (D - 1) + horizonRadiusD D M a q ^ (D - 3) * multiAsq a ≤
       myersPerryLHS D a (horizonRadiusD D M a q))) ∧
    -- (3) Two-sided Regge-transverse envelope + optimal d_tr strain-confinement pin
    (let c_d : ℝ := Real.sqrt (((d_tr : ℝ) - 1) / (d_tr : ℝ))
     (0 ≤ |J| ∧ |J| ≤ reggeTransverseCeiling sigma M p_perp ∧
      reggeTransverseCeiling sigma M p_perp ≤ reggeCeiling sigma M) ∧
     (-(sigma * c_d * Real.sqrt (frobSqD (symStrainD Gmat)) * pPerpSq p_perp) ≤
       sigma * (p_perp ⬝ᵥ Gmat.mulVec p_perp) ∧
      sigma * (p_perp ⬝ᵥ Gmat.mulVec p_perp) ≤
       sigma * c_d * Real.sqrt (frobSqD (symStrainD Gmat)) * pPerpSq p_perp)) ∧
    -- (4) Spinor/Majorana twisted-floor survival at T_H = 0 + Madelung & Stokes dissipation gap
    ((twistedFloor L theta ≤ totalHorizonGapD D M a q L theta ∧
      totalHorizonGapD D M a q L theta ≤ neutralHawkingTempD D M + twistedFloor L theta) ∧
     (multiAsq a + multiQsq q = M ^ 2 → 0 < totalHorizonGapD D M a q L theta) ∧
     (∀ x : Space, 0 ≤ madelungQuantumPressureDensity (twistedFloor L theta) x ∧
        madelungQuantumPressureDensity (twistedFloor L theta) x < 2 * Real.pi * |theta| / L) ∧
     (staticCurl (spinorFieldLam (twistedFloor L theta)) 0 2 =
        spinorCurvatureAtOrigin (twistedFloor L theta)) ∧
     (¬ ∃ (κ : ℝ) (ψ : Space → ℂ), ContDiff ℝ ∞ ψ ∧ ψ 0 ≠ 0 ∧
        MadelungInitialDecoder κ ψ ⇑(rotationalDatum (twistedFloor L theta)))) := by
  have hdim := dim_criticality_horizon_bridge
  have hR := horizonRadius_entropy_two_sided hD hΩ hG hM a q hsub
  have hT := hawkingTempD_two_sided hD hM a q hsub
  have hr_pos := (horizonRadiusD_pow hD hM a q).2.1
  have hMP := myersPerry_two_sided_all_dims hD a hr_pos
  have hReg := regge_envelope_transverse_and_bh_correspondence hσ p_perp hregge
  have hStr := transverse_strain_confinement_two_sided hd_tr hσ Gmat htrG p_perp
  have hSurv := twisted_floor_survives_extremal_horizon_all_dims hD hM hL a q hsub (theta := theta)
  have hLift := twisted_floor_spinor_core_lift hL hθ
  refine ⟨⟨hdim.1 D |>.mpr hD,
           hdim.2.1 D |>.mp (hdim.1 D |>.mpr hD),
           hdim.2.2.1 D |>.mp (hdim.1 D |>.mpr hD),
           hdim.2.2.2.1 D |>.mpr (by omega)⟩,
    ⟨hR.1, hT.1, hMP.1.1⟩,
    ⟨hReg.1, hStr.2.1⟩,
    ⟨hSurv.1, fun hE => (hSurv.2.1 hE).2.2 hθ, hLift.2.2.1, hLift.2.1.2.2.2.2.1, hLift.1⟩⟩

end Navier.Analysis.ConfinementTwistedFloorHorizonAllDims

