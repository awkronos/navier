import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Navier.Analysis.CarnotEnergyBridge
import Navier.Analysis.ClusterCutGap
import Navier.Analysis.EnergyDissipation
import Navier.Analysis.HodgeMadelungPrimeArityBoundary
import Navier.Analysis.TorusHodgeModularBKM
import Navier.Analysis.VortexSeamFlux

/-!
# Majorana Charge/Current Extremes, Coarse-Graining Projection Towers, and the Twisted-Floor Wedge

This module pins exact two-sided Majorana charge, current, energy-flux, enstrophy-transfer,
and Landauer–Majorana dissipative transport extremes, relates both spatial/spectral mode
truncation and doubly-stochastic coarse-graining projection towers to Majorana current
contraction, residual dissipation monotonicity, and twisted-floor gap survival vs collapse
thresholds, and proves the unified coarse-graining Majorana-current twisted-floor wedge.

All definitions directly extend existing `Navier.Analysis` carriers:
- `Navier.Analysis.HodgeMadelungPrimeArityBoundary`: `edgeCurrent`, `madelungFlux`,
  `cutCurrent`, `cutWave`, `seamConductance`, `R`, `NS`, `oddGain`, `evenGain`, `mixedGain`.
- `Navier.Analysis.TorusHodgeModularBKM`: `torusGrad`, `torusLaplacian`,
  `torusLaplacian_dirichlet_energy`, `torusLaplacian_spectral_sandwich`.
- `Navier.Analysis.VortexSeamFlux`: `cutFlux`, `sum_flux_eq_cut`.
- `Navier.Analysis.EnergyDissipation`: `energy_dissipation_identity_forward`,
  `dissipation_integral_le_forward`.
- `Navier.Analysis.CutGap` (`ClusterCutGap`): `two_scale_gap`.
- `Navier.Analysis.CarnotEnergyBridge`: `log_two_two_sided`.

## Pillars

1. **Exact two-sided Majorana parity-charge, cut-current, enstrophy-transfer, and
   Landauer–Majorana extremes**:
   - Parity-charge envelope `-(totalMass ψ) ≤ majoranaParityCharge s ψ ≤ totalMass ψ` with
     iff endpoint characterizations, pure-even/pure-odd/neutral witnesses, and strict
     over-tightening falsification.
   - Degree-bounded Majorana cut-current energy envelope
     `|cutCurrent (madelungFlux κ ψ) S| ≤ dS * E_S + dSc * E_{Sᶜ} ≤ max dS dSc * totalMass ψ`
     and spectral-weighted enstrophy-transfer envelope
     `|cutCurrent (enstrophyFlux κ λ ψ) S| ≤ dS * Ω_S + dSc * Ω_{Sᶜ}`,
     with quarter-turn attainment witnesses, real-wavefunction zero-current obstruction,
     and over-tightening falsification.
   - Arbitrary-arity Landauer–Majorana contact current & Joule power extremes
     `0 ≤ |majoranaSeamCurrent σ eCharge planck left right| ≤ 2 * m * G₀ * |left - right|`,
     positive quantum floor `2 * G₀ * |left - right|`, odd/even/mixed sector dichotomy,
     d9-bracketed Landauer erasure-heat ceiling, and direct bridge to
     `EnergyDissipation.dissipation_integral_le_forward`.

2. **Coarse-graining projection towers (mode truncation & doubly-stochastic averaging)**:
   - Spatial mode-truncation tower `modeTrunc K ψ`: exact Parseval energy/enstrophy splitting,
     monotone resolved decrease and residual dissipation increase along `K₁ ⊆ K₂`, monotone
     Majorana cut-current capacity contraction, exact truncation current-defect pin, and the
     explicit falsification witness showing signed `|cutCurrent|` can increase when destructive
     interference edges are truncated.
   - Doubly-stochastic coarse-graining tower `M ∈ doublyStochastic ℝ ι`: exact mass
     preservation, L¹ and L² energy contraction for real and complex wavefunctions, monotone
     residual energy defect `coarseEnergyDefect N x ≤ coarseEnergyDefect (M * N) x`,
     exact Dobrushin ergodicity contraction `|(M *ᵥ v) i - (M *ᵥ v) k| ≤ dobrushinCoeff M * osc`,
     explicit relaxation channel `relaxationKernel ι α` with exact `(1 - α)²` Majorana current
     and Dirichlet energy contraction, and column-stochastic non-doubly-stochastic falsifier.

3. **Exact arbitrary-modulus `ZMod M` twisted-floor Fourier theory & survival/collapse**:
   - Discrete Fourier diagonalization of the Peierls-twisted gradient `twistedGrad M θ ψ` and
     twisted Dirichlet energy `twistedDirichletEnergy M θ ψ` on `ZMod M` (`M ≥ 1`):
     `twistedDirichletEnergy M θ ψ = (1/M) ∑_r twistedEigenvalue M θ r * ‖dft ψ r‖²`.
   - Exact two-sided twisted Rayleigh sandwich `twistedFloor M θ * E ≤ E_θ ≤ twistedCeiling M θ * E`
     with Fourier attainment witnesses and over-tightening falsifications.
   - Closed-form twisted floor `twistedFloor M θ = 4 * sin²(θ / (2M))` for `θ ∈ [0, π]`,
     universal bracket `0 ≤ twistedFloor M θ ≤ 4 * sin²(π / (2M))`, exact collapse at `θ = 2π k`,
     strict survival on `(0, π]`, and maximal antiperiodic Majorana π-flux floor at `θ = π`.
   - Exact Bloch / Hellmann–Feynman derivative identity
     `HasDerivAt (fun φ => twistedDirichletEnergy M φ ψ) (cyclicMadelungCurrent ψ / M) 0`,
     exact antisymmetric current splitting
     `E_θ(ψ) - E_{-θ}(ψ) = 2 * sin(θ / M) * cyclicMadelungCurrent ψ`,
     and the exact twisted-floor duality bound
     `|cyclicMadelungCurrent ψ| ≤ (2 - twistedFloor M (M * π / 2)) * totalMass ψ`,
     attained at `±` extremes for every `M ≥ 1` (yielding exact constants `0` on `M = 1, 2`,
     `√3` on `M = 3`, and `2` on `M = 4m`).
   - Fourier mode-truncation tower monotonicity for `coarseTwistedFloor`, doubly-stochastic
     relaxation survival vs collapse at `α = 1`, and two-scale leakage threshold
     `ε_crit = twistedFloor M θ` consuming `ClusterCutGap.two_scale_gap`.

4. **Unified Coarse-Graining Majorana-Current Twisted-Floor Wedge**:
   - `unified_majorana_current_coarse_twisted_floor_wedge` assembling all four coupled laws
     simultaneously with explicit attainment witnesses.

Scope note: these are finite-dimensional discrete torus, operator-theoretic, Fourier-analytic,
and combinatorial-transport theorems. They do not claim continuum Navier–Stokes global
regularity or resolve the open Millennium problem in `Navier.Problem`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Matrix Navier.Analysis.HodgeMadelungPrimeArityBoundary Navier.Analysis.TorusHodgeModularBKM
open Navier.Analysis.VortexSeamFlux Navier.Analysis.EnergyDissipation Navier.Analysis.CutGap
open Navier.Analysis.CarnotEnergyBridge

namespace Navier.Analysis.MajoranaCurrentCoarseWedge

/-! ## Section 1: Exact Two-Sided Majorana Parity-Charge, Flux, Enstrophy & Landauer Extremes -/

section MajoranaChargeAndFlux

variable {ι : Type*} [Fintype ι]

/-- Total L² wave mass (energy) of a complex mode field `ψ : ι → ℂ`. -/
def totalMass (ψ : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖ψ i‖ ^ 2

/-- Total mass is nonnegative. -/
theorem totalMass_nonneg (ψ : ι → ℂ) : 0 ≤ totalMass ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Total mass equals the sum of `Complex.normSq`. -/
theorem totalMass_eq_sum_normSq (ψ : ι → ℂ) :
    totalMass ψ = ∑ i : ι, Complex.normSq (ψ i) := by
  unfold totalMass
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_norm_sq]

/-- Total mass vanishes iff the wavefunction vanishes identically. -/
theorem totalMass_eq_zero_iff (ψ : ι → ℂ) :
    totalMass ψ = 0 ↔ ∀ i : ι, ψ i = 0 := by
  unfold totalMass
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  constructor
  · intro h i
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
  · intro h i _
    simp [h i]

/-- Spectral-weighted enstrophy `Ω(λ, ψ) = ∑ i, λ i * ‖ψ i‖²`. -/
def totalEnstrophy (lam : ι → ℝ) (ψ : ι → ℂ) : ℝ :=
  ∑ i : ι, lam i * ‖ψ i‖ ^ 2

/-- Enstrophy is nonnegative for nonnegative spectral weights. -/
theorem totalEnstrophy_nonneg {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (ψ : ι → ℂ) :
    0 ≤ totalEnstrophy lam ψ :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (sq_nonneg _)

/-- Two-sided spectral-weight sandwich for enstrophy:
`λ_min * E ≤ Ω(λ, ψ) ≤ λ_max * E`. -/
theorem totalEnstrophy_two_sided {lam : ι → ℝ} {lmin lmax : ℝ}
    (hbound : ∀ i, lmin ≤ lam i ∧ lam i ≤ lmax) (ψ : ι → ℂ) :
    lmin * totalMass ψ ≤ totalEnstrophy lam ψ ∧
      totalEnstrophy lam ψ ≤ lmax * totalMass ψ := by
  unfold totalEnstrophy totalMass
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hbound i).1 (sq_nonneg _)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hbound i).2 (sq_nonneg _)

/-- Signed Majorana parity charge `Q(s, ψ) = ∑ i, s i * ‖ψ i‖²` with parity weights `s`. -/
def majoranaParityCharge (s : ι → ℝ) (ψ : ι → ℂ) : ℝ :=
  ∑ i : ι, s i * ‖ψ i‖ ^ 2

/-- **Exact two-sided Majorana parity-charge envelope**: for any parity weights `|s i| ≤ 1`,
`-totalMass ψ ≤ majoranaParityCharge s ψ ≤ totalMass ψ`. -/
theorem majoranaParityCharge_two_sided {s : ι → ℝ} (hs : ∀ i, |s i| ≤ 1) (ψ : ι → ℂ) :
    -(totalMass ψ) ≤ majoranaParityCharge s ψ ∧ majoranaParityCharge s ψ ≤ totalMass ψ := by
  have hbounds : ∀ i, -1 ≤ s i ∧ s i ≤ 1 := fun i => abs_le.mp (hs i)
  unfold majoranaParityCharge totalMass
  constructor
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := mul_le_mul_of_nonneg_right (hbounds i).1 (sq_nonneg ‖ψ i‖)
    linarith
  · refine Finset.sum_le_sum fun i _ => ?_
    have h2 := mul_le_mul_of_nonneg_right (hbounds i).2 (sq_nonneg ‖ψ i‖)
    linarith

/-- Absolute value form of the Majorana parity-charge bound:
`|majoranaParityCharge s ψ| ≤ totalMass ψ`. -/
theorem abs_majoranaParityCharge_le {s : ι → ℝ} (hs : ∀ i, |s i| ≤ 1) (ψ : ι → ℂ) :
    |majoranaParityCharge s ψ| ≤ totalMass ψ :=
  abs_le.mpr (majoranaParityCharge_two_sided hs ψ)

/-- **Upper endpoint iff characterization**: `majoranaParityCharge s ψ = totalMass ψ` iff
every occupied mode has parity `+1`. -/
theorem majoranaParityCharge_eq_max_iff {s : ι → ℝ} (hs : ∀ i, |s i| ≤ 1) (ψ : ι → ℂ) :
    majoranaParityCharge s ψ = totalMass ψ ↔ ∀ i : ι, ψ i ≠ 0 → s i = 1 := by
  have hnonneg : ∀ i : ι, 0 ≤ (1 - s i) * ‖ψ i‖ ^ 2 := fun i =>
    mul_nonneg (by linarith [(abs_le.mp (hs i)).2]) (sq_nonneg _)
  have hdiff : totalMass ψ - majoranaParityCharge s ψ = ∑ i : ι, (1 - s i) * ‖ψ i‖ ^ 2 := by
    unfold totalMass majoranaParityCharge
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro heq i hne
    have hsum0 : (∑ j : ι, (1 - s j) * ‖ψ j‖ ^ 2) = 0 := by linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hsum0 i (Finset.mem_univ i)
    have hnorm : ‖ψ i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    rcases mul_eq_zero.mp hi with h1 | h2
    · linarith
    · exact absurd h2 hnorm
  · intro h
    have hsum0 : (∑ j : ι, (1 - s j) * ‖ψ j‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : ψ j = 0
      · simp [hj]
      · rw [h j hj, sub_self, zero_mul]
    linarith

/-- **Lower endpoint iff characterization**: `majoranaParityCharge s ψ = -totalMass ψ` iff
every occupied mode has parity `-1`. -/
theorem majoranaParityCharge_eq_min_iff {s : ι → ℝ} (hs : ∀ i, |s i| ≤ 1) (ψ : ι → ℂ) :
    majoranaParityCharge s ψ = -(totalMass ψ) ↔ ∀ i : ι, ψ i ≠ 0 → s i = -1 := by
  have hnonneg : ∀ i : ι, 0 ≤ (1 + s i) * ‖ψ i‖ ^ 2 := fun i =>
    mul_nonneg (by linarith [(abs_le.mp (hs i)).1]) (sq_nonneg _)
  have hsum : totalMass ψ + majoranaParityCharge s ψ = ∑ i : ι, (1 + s i) * ‖ψ i‖ ^ 2 := by
    unfold totalMass majoranaParityCharge
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro heq i hne
    have hsum0 : (∑ j : ι, (1 + s j) * ‖ψ j‖ ^ 2) = 0 := by linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hsum0 i (Finset.mem_univ i)
    have hnorm : ‖ψ i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    rcases mul_eq_zero.mp hi with h1 | h2
    · linarith
    · exact absurd h2 hnorm
  · intro h
    have hsum0 : (∑ j : ι, (1 + s j) * ‖ψ j‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : ψ j = 0
      · simp [hj]
      · rw [h j hj]
        ring
    linarith

/-- **Explicit Majorana parity-charge attainment witnesses on `Fin m` (`m ≥ 2`)**:
simultaneously exhibiting pure even (`+E`), pure odd (`-E`), and charge-neutral (`0`)
wavefunctions with identical nonzero total mass `2`. -/
theorem majoranaParityCharge_attainment_witnesses {m : ℕ} (hm : 2 ≤ m) :
    ∃ (s : Fin m → ℝ) (ψ_pos ψ_neg ψ_zero : Fin m → ℂ),
      (∀ i, |s i| = 1) ∧
      totalMass ψ_pos = 2 ∧ majoranaParityCharge s ψ_pos = 2 ∧
      totalMass ψ_neg = 2 ∧ majoranaParityCharge s ψ_neg = -2 ∧
      totalMass ψ_zero = 2 ∧ majoranaParityCharge s ψ_zero = 0 := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let s : Fin m → ℝ := fun i => if i = i0 then 1 else -1
  let ψ_pos : Fin m → ℂ := fun i => if i = i0 then ⟨Real.sqrt 2, 0⟩ else 0
  let ψ_neg : Fin m → ℂ := fun i => if i = i1 then ⟨Real.sqrt 2, 0⟩ else 0
  let ψ_zero : Fin m → ℂ := fun i => if i = i0 ∨ i = i1 then 1 else 0
  have hsq2 : ‖(⟨Real.sqrt 2, 0⟩ : ℂ)‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨s, ψ_pos, ψ_neg, ψ_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [s]
    split <;> norm_num
  · unfold totalMass
    rw [Finset.sum_eq_single i0]
    · simp [ψ_pos, hsq2]
    · intro b _ hb; simp [ψ_pos, hb]
    · intro h; exact absurd (Finset.mem_univ i0) h
  · unfold majoranaParityCharge
    rw [Finset.sum_eq_single i0]
    · simp [s, ψ_pos, hsq2]
    · intro b _ hb; simp [ψ_pos, hb]
    · intro h; exact absurd (Finset.mem_univ i0) h
  · unfold totalMass
    rw [Finset.sum_eq_single i1]
    · simp [ψ_neg, hsq2]
    · intro b _ hb; simp [ψ_neg, hb]
    · intro h; exact absurd (Finset.mem_univ i1) h
  · unfold majoranaParityCharge
    rw [Finset.sum_eq_single i1]
    · simp [s, ψ_neg, h01.symm, hsq2]
    · intro b _ hb; simp [ψ_neg, hb]
    · intro h; exact absurd (Finset.mem_univ i1) h
  · unfold totalMass
    have hsum : (∑ i : Fin m, ‖ψ_zero i‖ ^ 2) =
        ∑ i ∈ ({i0, i1} : Finset (Fin m)), ‖ψ_zero i‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      simp [ψ_zero, hb.1, hb.2]
    rw [hsum, Finset.sum_pair h01]
    simp [ψ_zero]
    norm_num
  · unfold majoranaParityCharge
    have hsum : (∑ i : Fin m, s i * ‖ψ_zero i‖ ^ 2) =
        ∑ i ∈ ({i0, i1} : Finset (Fin m)), s i * ‖ψ_zero i‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      simp [ψ_zero, hb.1, hb.2]
    rw [hsum, Finset.sum_pair h01]
    simp [s, ψ_zero, h01.symm]

/-- **Falsified over-tightening obstruction for Majorana parity charge**:
no factor `c < 1` can bound `|majoranaParityCharge s ψ| ≤ c * totalMass ψ` universally
on any nonempty mode space (`m ≥ 1`). -/
theorem majoranaParityCharge_no_tighter_factor {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : c < 1) :
    ∃ (s : Fin m → ℝ) (ψ : Fin m → ℂ),
      (∀ i, |s i| = 1) ∧ 0 < totalMass ψ ∧ c * totalMass ψ < |majoranaParityCharge s ψ| := by
  let i0 : Fin m := ⟨0, by omega⟩
  refine ⟨fun _ => 1, fun i => if i = i0 then 1 else 0, ?_, ?_, ?_⟩
  · intro _; norm_num
  · unfold totalMass
    rw [Finset.sum_eq_single i0]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ i0) h
  · have hM : totalMass (fun i : Fin m => if i = i0 then (1 : ℂ) else 0) = 1 := by
      unfold totalMass
      rw [Finset.sum_eq_single i0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hQ : majoranaParityCharge (fun _ : Fin m => (1 : ℝ))
        (fun i : Fin m => if i = i0 then (1 : ℂ) else 0) = 1 := by
      unfold majoranaParityCharge
      rw [Finset.sum_eq_single i0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [hM, hQ]
    norm_num
    linarith

/-! ### Exact Two-Sided Majorana Cut-Current & Enstrophy-Transfer Extremes -/

variable [DecidableEq ι]

/-- Regional L² wave mass `E_S(ψ) = ∑_{i ∈ S} ‖ψ i‖²`. -/
def regionMass (ψ : ι → ℂ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, ‖ψ i‖ ^ 2

/-- Regional mass plus complement mass equals total mass. -/
theorem regionMass_add_compl (ψ : ι → ℂ) (S : Finset ι) :
    regionMass ψ S + regionMass ψ Sᶜ = totalMass ψ := by
  unfold regionMass totalMass
  exact Finset.sum_add_sum_compl S (fun i => ‖ψ i‖ ^ 2)

/-- Regional spectral-weighted enstrophy `Ω_S(λ, ψ) = ∑_{i ∈ S} λ i * ‖ψ i‖²`. -/
def regionEnstrophy (lam : ι → ℝ) (ψ : ι → ℂ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, lam i * ‖ψ i‖ ^ 2

/-- Regional enstrophy plus complement enstrophy equals total enstrophy. -/
theorem regionEnstrophy_add_compl (lam : ι → ℝ) (ψ : ι → ℂ) (S : Finset ι) :
    regionEnstrophy lam ψ S + regionEnstrophy lam ψ Sᶜ = totalEnstrophy lam ψ := by
  unfold regionEnstrophy totalEnstrophy
  exact Finset.sum_add_sum_compl S (fun i => lam i * ‖ψ i‖ ^ 2)

/-- Majorana cut-current capacity across cut `S`:
`2 * ∑_{i ∈ S} ∑_{j ∈ Sᶜ} |κ i j| * ‖ψ i‖ * ‖ψ j‖`. -/
def cutCurrentCapacity (κ : ι → ι → ℝ) (ψ : ι → ℂ) (S : Finset ι) : ℝ :=
  2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, |κ i j| * ‖ψ i‖ * ‖ψ j‖

/-- Cut-current capacity is nonnegative. -/
theorem cutCurrentCapacity_nonneg (κ : ι → ι → ℝ) (ψ : ι → ℂ) (S : Finset ι) :
    0 ≤ cutCurrentCapacity κ ψ S := by
  unfold cutCurrentCapacity
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)

/-- Direct restatement of `HodgeMadelungPrimeArityBoundary.abs_cutCurrent_le` using
`cutCurrentCapacity`. -/
theorem abs_cutCurrent_le_capacity (κ : ι → ι → ℝ) (ψ : ι → ℂ) (S : Finset ι) :
    |cutCurrent (madelungFlux κ ψ) S| ≤ cutCurrentCapacity κ ψ S :=
  abs_cutCurrent_le κ ψ S

/-- **Degree-bounded Majorana energy-flux two-sided envelope**:
if every boundary row sum satisfies `∑_{j ∈ Sᶜ} |κ i j| ≤ dS` and every boundary column sum
satisfies `∑_{i ∈ S} |κ i j| ≤ dSc`, then the Majorana cut-current capacity and signed cut
current are tightly bounded by `dS * E_S + dSc * E_{Sᶜ} ≤ max dS dSc * totalMass ψ`. -/
theorem cutCurrentCapacity_le_degree_energy (κ : ι → ι → ℝ) (ψ : ι → ℂ) (S : Finset ι)
    {dS dSc : ℝ}
    (hrow : ∀ i ∈ S, ∑ j ∈ Sᶜ, |κ i j| ≤ dS)
    (hcol : ∀ j ∈ Sᶜ, ∑ i ∈ S, |κ i j| ≤ dSc) :
    cutCurrentCapacity κ ψ S ≤ dS * regionMass ψ S + dSc * regionMass ψ Sᶜ := by
  unfold cutCurrentCapacity regionMass
  have hfactor :
      2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, |κ i j| * ‖ψ i‖ * ‖ψ j‖ =
        ∑ i ∈ S, ∑ j ∈ Sᶜ, |κ i j| * (2 * ‖ψ i‖ * ‖ψ j‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfactor]
  have hamgm :
      (∑ i ∈ S, ∑ j ∈ Sᶜ, |κ i j| * (2 * ‖ψ i‖ * ‖ψ j‖)) ≤
        ∑ i ∈ S, ∑ j ∈ Sᶜ, (|κ i j| * ‖ψ i‖ ^ 2 + |κ i j| * ‖ψ j‖ ^ 2) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hsq : 0 ≤ (‖ψ i‖ - ‖ψ j‖) ^ 2 := sq_nonneg _
    have hle : 2 * ‖ψ i‖ * ‖ψ j‖ ≤ ‖ψ i‖ ^ 2 + ‖ψ j‖ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hle (abs_nonneg (κ i j))
    linarith
  have hsplit :
      (∑ i ∈ S, ∑ j ∈ Sᶜ, (|κ i j| * ‖ψ i‖ ^ 2 + |κ i j| * ‖ψ j‖ ^ 2)) =
        (∑ i ∈ S, (∑ j ∈ Sᶜ, |κ i j|) * ‖ψ i‖ ^ 2) +
          (∑ j ∈ Sᶜ, (∑ i ∈ S, |κ i j|) * ‖ψ j‖ ^ 2) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  calc
    (∑ i ∈ S, ∑ j ∈ Sᶜ, |κ i j| * (2 * ‖ψ i‖ * ‖ψ j‖))
        ≤ (∑ i ∈ S, (∑ j ∈ Sᶜ, |κ i j|) * ‖ψ i‖ ^ 2) +
            (∑ j ∈ Sᶜ, (∑ i ∈ S, |κ i j|) * ‖ψ j‖ ^ 2) := by
          rw [← hsplit]; exact hamgm
    _ ≤ (∑ i ∈ S, dS * ‖ψ i‖ ^ 2) + (∑ j ∈ Sᶜ, dSc * ‖ψ j‖ ^ 2) := by
          gcongr with i hi j hj
          · exact hrow i hi
          · exact hcol j hj
    _ = dS * (∑ i ∈ S, ‖ψ i‖ ^ 2) + dSc * (∑ j ∈ Sᶜ, ‖ψ j‖ ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- Symmetric total-energy corollary of `cutCurrentCapacity_le_degree_energy`:
`|cutCurrent (madelungFlux κ ψ) S| ≤ max dS dSc * totalMass ψ`. -/
theorem abs_cutCurrent_le_degree_totalMass (κ : ι → ι → ℝ) (ψ : ι → ℂ) (S : Finset ι)
    {dS dSc : ℝ}
    (hrow : ∀ i ∈ S, ∑ j ∈ Sᶜ, |κ i j| ≤ dS)
    (hcol : ∀ j ∈ Sᶜ, ∑ i ∈ S, |κ i j| ≤ dSc) :
    |cutCurrent (madelungFlux κ ψ) S| ≤ max dS dSc * totalMass ψ := by
  calc
    |cutCurrent (madelungFlux κ ψ) S|
        ≤ cutCurrentCapacity κ ψ S := abs_cutCurrent_le_capacity κ ψ S
    _ ≤ dS * regionMass ψ S + dSc * regionMass ψ Sᶜ :=
          cutCurrentCapacity_le_degree_energy κ ψ S hrow hcol
    _ ≤ max dS dSc * regionMass ψ S + max dS dSc * regionMass ψ Sᶜ := by
          have h1 : 0 ≤ regionMass ψ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h2 : 0 ≤ regionMass ψ Sᶜ := Finset.sum_nonneg fun _ _ => sq_nonneg _
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
    _ = max dS dSc * totalMass ψ := by
          rw [← mul_add, regionMass_add_compl]

/-- Spectral-weighted enstrophy/dissipation transfer flux across edge `(i, j)`:
`J_Ω(i, j) = √(λ_i · λ_j) · madelungFlux κ ψ i j`. -/
def enstrophyFlux (κ : ι → ι → ℝ) (lam : ι → ℝ) (ψ : ι → ℂ) (i j : ι) : ℝ :=
  Real.sqrt (lam i) * Real.sqrt (lam j) * madelungFlux κ ψ i j

omit [Fintype ι] [DecidableEq ι] in
/-- Enstrophy flux is skew-symmetric whenever `κ` is symmetric. -/
theorem enstrophyFlux_skew (κ : ι → ι → ℝ) (lam : ι → ℝ) (ψ : ι → ℂ)
    (hsym : ∀ i j, κ i j = κ j i) (i j : ι) :
    enstrophyFlux κ lam ψ j i = -enstrophyFlux κ lam ψ i j := by
  unfold enstrophyFlux
  rw [madelungFlux_skew κ ψ hsym i j]
  ring

/-- **Exact two-sided enstrophy-transfer flux envelope**:
`|cutCurrent (enstrophyFlux κ lam ψ) S| ≤ dS * Ω_S + dSc * Ω_{Sᶜ} ≤ max dS dSc * Ω_tot`. -/
theorem abs_cutCurrent_enstrophyFlux_le (κ : ι → ι → ℝ) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (ψ : ι → ℂ) (S : Finset ι)
    {dS dSc : ℝ}
    (hrow : ∀ i ∈ S, ∑ j ∈ Sᶜ, |κ i j| ≤ dS)
    (hcol : ∀ j ∈ Sᶜ, ∑ i ∈ S, |κ i j| ≤ dSc) :
    |cutCurrent (enstrophyFlux κ lam ψ) S| ≤
        dS * regionEnstrophy lam ψ S + dSc * regionEnstrophy lam ψ Sᶜ ∧
      |cutCurrent (enstrophyFlux κ lam ψ) S| ≤ max dS dSc * totalEnstrophy lam ψ := by
  let ψw : ι → ℂ := fun i => (Real.sqrt (lam i) : ℂ) * ψ i
  have hflux_eq : ∀ i j, enstrophyFlux κ lam ψ i j = madelungFlux κ ψw i j := by
    intro i j
    unfold enstrophyFlux madelungFlux edgeCurrent ψw
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hnorm_sq : ∀ i, ‖ψw i‖ ^ 2 = lam i * ‖ψ i‖ ^ 2 := by
    intro i
    dsimp only [ψw]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hlam i)]
  have hcut_eq : cutCurrent (enstrophyFlux κ lam ψ) S = cutCurrent (madelungFlux κ ψw) S := by
    unfold cutCurrent
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hflux_eq i j
  have hregS : regionMass ψw S = regionEnstrophy lam ψ S := by
    unfold regionMass regionEnstrophy
    exact Finset.sum_congr rfl fun i _ => hnorm_sq i
  have hregSc : regionMass ψw Sᶜ = regionEnstrophy lam ψ Sᶜ := by
    unfold regionMass regionEnstrophy
    exact Finset.sum_congr rfl fun i _ => hnorm_sq i
  have htot : totalMass ψw = totalEnstrophy lam ψ := by
    unfold totalMass totalEnstrophy
    exact Finset.sum_congr rfl fun i _ => hnorm_sq i
  rw [hcut_eq]
  refine ⟨?_, ?_⟩
  · rw [← hregS, ← hregSc]
    exact (abs_cutCurrent_le_capacity κ ψw S).trans
      (cutCurrentCapacity_le_degree_energy κ ψw S hrow hcol)
  · rw [← htot]
    exact abs_cutCurrent_le_degree_totalMass κ ψw S hrow hcol

/-- **Real-wavefunction zero-current obstruction**: any real-valued field (`Im ψ = 0`)
carries identically zero Majorana cut current across every cut `S`, regardless of energy. -/
theorem real_wave_zero_cutCurrent (κ : ι → ι → ℝ) (ψ : ι → ℂ)
    (hreal : ∀ i, (ψ i).im = 0) (S : Finset ι) :
    cutCurrent (madelungFlux κ ψ) S = 0 := by
  unfold cutCurrent madelungFlux edgeCurrent
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [hreal i, hreal j]
  ring

/-- **Quarter-turn attainment & over-tightening falsification for Majorana cut-current
energy and enstrophy bounds** on the canonical two-site seam `Fin 2`:
for any coupling `η ≥ 0` and amplitude `r > 0`, `cutWave {0} (fun _ => r) (±1)` attains BOTH
`+η * totalMass` and `-η * totalMass` exactly, and no factor `c < 1` can tighten the bound. -/
theorem majoranaCutCurrent_attainment_and_no_tighter {η : ℝ} (hη : 0 < η) {c : ℝ} (hc : c < 1) :
    let κ : Fin 2 → Fin 2 → ℝ := fun i j => if i ≠ j then η else 0
    let S : Finset (Fin 2) := {0}
    let ψ_pos : Fin 2 → ℂ := cutWave S (fun _ => 1) 1
    let ψ_neg : Fin 2 → ℂ := cutWave S (fun _ => 1) (-1)
    cutCurrent (madelungFlux κ ψ_pos) S = η * totalMass ψ_pos ∧
    cutCurrent (madelungFlux κ ψ_neg) S = -(η * totalMass ψ_neg) ∧
    c * (η * totalMass ψ_pos) < |cutCurrent (madelungFlux κ ψ_pos) S| := by
  intro κ S ψ_pos ψ_neg
  have hSc : Sᶜ = ({1} : Finset (Fin 2)) := by decide
  have hMpos : totalMass ψ_pos = 2 := by
    unfold totalMass
    rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [ψ_pos, cutWave, S, Complex.normSq_apply]
    norm_num
  have hMneg : totalMass ψ_neg = 2 := by
    unfold totalMass
    rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [ψ_neg, cutWave, S, Complex.normSq_apply]
    norm_num
  have hJpos : cutCurrent (madelungFlux κ ψ_pos) S = 2 * η := by
    unfold cutCurrent
    rw [hSc]
    simp [S, madelungFlux, edgeCurrent, κ, ψ_pos, cutWave]
  have hJneg : cutCurrent (madelungFlux κ ψ_neg) S = -(2 * η) := by
    unfold cutCurrent
    rw [hSc]
    simp [S, madelungFlux, edgeCurrent, κ, ψ_neg, cutWave]
  refine ⟨?_, ?_, ?_⟩
  · rw [hJpos, hMpos]; ring
  · rw [hJneg, hMneg]; ring
  · rw [hJpos, hMpos, abs_of_pos (by positivity)]
    nlinarith

/-- **Over-tightening falsification for single-edge Majorana current**:
no constant `c < 2` satisfies `|edgeCurrent η a b| ≤ c * |η| * ‖a‖ * ‖b‖` universally. -/
theorem edgeCurrent_no_tighter_factor {c : ℝ} (hc : c < 2) :
    ∃ (η : ℝ) (a b : ℂ), c * |η| * ‖a‖ * ‖b‖ < |edgeCurrent η a b| := by
  refine ⟨1, 1, Complex.I, ?_⟩
  simp [edgeCurrent]
  linarith

/-! ### Exact Two-Sided Landauer–Majorana Seam Conductance, Current, Power & Erasure-Heat Bounds -/

/-- Conductance quantum `G₀ = e² / h`. -/
def conductanceQuantum (eCharge planck : ℝ) : ℝ :=
  eCharge ^ 2 / planck

/-- Conductance quantum is strictly positive for `eCharge ≠ 0` and `planck > 0`. -/
theorem conductanceQuantum_pos {eCharge planck : ℝ} (he : eCharge ≠ 0) (hh : 0 < planck) :
    0 < conductanceQuantum eCharge planck := by
  unfold conductanceQuantum
  exact div_pos (sq_pos_of_ne_zero he) hh

/-- Oriented Landauer–Majorana seam contact current on `Fin m` for sheet permutation `σ`,
conductance quantum `G₀ = e²/h`, and terminal potentials `left, right`:
`I(σ) = seamConductance σ * G₀ * (left - right)`. -/
def majoranaSeamCurrent {m : ℕ} (σ : Equiv.Perm (Fin m)) (eCharge planck left right : ℝ) : ℝ :=
  seamConductance σ * conductanceQuantum eCharge planck * (left - right)

/-- Landauer–Majorana Joule dissipation power `P = I · (left - right) = G · (left - right)²`. -/
def majoranaJoulePower {m : ℕ} (σ : Equiv.Perm (Fin m)) (eCharge planck left right : ℝ) : ℝ :=
  majoranaSeamCurrent σ eCharge planck left right * (left - right)

/-- Joule power is identically `seamConductance σ * G₀ * (left - right)² ≥ 0`. -/
theorem majoranaJoulePower_eq {m : ℕ} (σ : Equiv.Perm (Fin m)) (eCharge planck left right : ℝ) :
    majoranaJoulePower σ eCharge planck left right =
      seamConductance σ * conductanceQuantum eCharge planck * (left - right) ^ 2 := by
  unfold majoranaJoulePower majoranaSeamCurrent
  ring

/-- Reversing the seam permutation and terminal potentials negates the Majorana seam current. -/
theorem majoranaSeamCurrent_reverse {m : ℕ} (σ : Equiv.Perm (Fin m))
    (eCharge planck left right : ℝ) :
    majoranaSeamCurrent σ⁻¹ eCharge planck right left =
      -majoranaSeamCurrent σ eCharge planck left right := by
  have hG : seamConductance σ⁻¹ = seamConductance σ := by
    have hset : Finset.univ.filter (fun i : Fin m => σ⁻¹ i = i) =
        Finset.univ.filter (fun i : Fin m => σ i = i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have h1 : σ (σ⁻¹ i) = σ i := congrArg σ h
        simp at h1
        exact h1.symm
      · intro h
        have h1 : σ⁻¹ (σ i) = σ⁻¹ i := congrArg σ⁻¹ h
        simp at h1
        exact h1.symm
    unfold seamConductance
    rw [hset]
  unfold majoranaSeamCurrent
  rw [hG]
  ring

/-- **Exact two-sided Landauer–Majorana seam-current envelope** on `Fin m`:
`0 ≤ |I(σ)| ≤ 2 * m * G₀ * |ΔV|`, with exact iff endpoint characterizations at both `0`
(derangement or zero bias) and `2 * m * G₀ * |ΔV|` (identity or zero bias). -/
theorem majoranaSeamCurrent_two_sided {m : ℕ} (σ : Equiv.Perm (Fin m))
    {eCharge planck : ℝ} (he : eCharge ≠ 0) (hh : 0 < planck) (left right : ℝ) :
    (0 ≤ |majoranaSeamCurrent σ eCharge planck left right| ∧
      |majoranaSeamCurrent σ eCharge planck left right| ≤
        2 * (m : ℝ) * conductanceQuantum eCharge planck * |left - right|) ∧
    (|majoranaSeamCurrent σ eCharge planck left right| = 0 ↔
      (∀ i, σ i ≠ i) ∨ left = right) ∧
    (|majoranaSeamCurrent σ eCharge planck left right| =
        2 * (m : ℝ) * conductanceQuantum eCharge planck * |left - right| ↔
      σ = 1 ∨ left = right) := by
  have hG0 : 0 < conductanceQuantum eCharge planck := conductanceQuantum_pos he hh
  have hS := seamConductance_fin_sandwich σ
  have habs : |majoranaSeamCurrent σ eCharge planck left right| =
      seamConductance σ * conductanceQuantum eCharge planck * |left - right| := by
    unfold majoranaSeamCurrent
    rw [abs_mul, abs_mul, abs_of_nonneg hS.1, abs_of_pos hG0]
  refine ⟨⟨abs_nonneg _, ?_⟩, ?_, ?_⟩
  · rw [habs]
    have := mul_le_mul_of_nonneg_right hS.2 (mul_nonneg hG0.le (abs_nonneg (left - right)))
    linarith
  · rw [habs, mul_eq_zero, mul_eq_zero, seamConductance_zero_iff]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact absurd h (ne_of_gt hG0)
      · exact Or.inr (sub_eq_zero.mp (abs_eq_zero.mp h))
    · rintro (h | rfl)
      · exact Or.inl (Or.inl h)
      · simp
  · rw [habs]
    have hmax := seamConductance_max_iff σ
    rw [Fintype.card_fin] at hmax
    constructor
    · intro h
      by_cases hlr : left = right
      · exact Or.inr hlr
      · left
        have hpos : 0 < conductanceQuantum eCharge planck * |left - right| :=
          mul_pos hG0 (abs_pos.mpr (sub_ne_zero.mpr hlr))
        have heq : seamConductance σ = 2 * (m : ℝ) := by
          apply mul_right_cancel₀ (ne_of_gt hpos)
          linarith
        exact hmax.mp heq
    · rintro (rfl | rfl)
      · simp
      · simp

/-- **Positive-current Landauer–Majorana quantum floor & sharp two-sided active envelope**:
for any permutation `σ` with at least one fixed sheet (`∃ i, σ i = i`),
`2 * G₀ * |ΔV| ≤ |I(σ)| ≤ 2 * m * G₀ * |ΔV|`. -/
theorem majoranaSeamCurrent_active_two_sided {m : ℕ} (σ : Equiv.Perm (Fin m))
    (hfix : ∃ i, σ i = i) {eCharge planck : ℝ} (he : eCharge ≠ 0) (hh : 0 < planck)
    (left right : ℝ) :
    2 * conductanceQuantum eCharge planck * |left - right| ≤
        |majoranaSeamCurrent σ eCharge planck left right| ∧
      |majoranaSeamCurrent σ eCharge planck left right| ≤
        2 * (m : ℝ) * conductanceQuantum eCharge planck * |left - right| := by
  have hG0 : 0 < conductanceQuantum eCharge planck := conductanceQuantum_pos he hh
  have hS := seamConductance_fin_sandwich σ
  have hSpos : 0 < seamConductance σ := by
    by_contra h
    push Not at h
    have hz : seamConductance σ = 0 := le_antisymm h hS.1
    rcases hfix with ⟨i, hi⟩
    exact (seamConductance_zero_iff σ).mp hz i hi
  have hge2 : 2 ≤ seamConductance σ := seamConductance_pos_ge_two σ hSpos
  have habs : |majoranaSeamCurrent σ eCharge planck left right| =
      seamConductance σ * conductanceQuantum eCharge planck * |left - right| := by
    unfold majoranaSeamCurrent
    rw [abs_mul, abs_mul, abs_of_nonneg hS.1, abs_of_pos hG0]
  rw [habs]
  have hnonneg : 0 ≤ conductanceQuantum eCharge planck * |left - right| :=
    mul_nonneg hG0.le (abs_nonneg _)
  constructor
  · have := mul_le_mul_of_nonneg_right hge2 hnonneg
    linarith
  · have := mul_le_mul_of_nonneg_right hS.2 hnonneg
    linarith

/-- **Odd/even/mixed sector Landauer–Majorana current classification & over-tightening
falsification**:
- Odd arity `2k + 1`: both `R (2k + 1)` and `NS (2k + 1)` attain the exact positive floor
  `2 * G₀ * |ΔV|`, falsifying any claimed positive floor `c > 2`.
- Even arity `2k` (`k > 0`): `R (2k)` doubles to `4 * G₀ * |ΔV|` while `NS (2k)` collapses to `0`.
- Identity `1` attains the exact ceiling `2 * m * G₀ * |ΔV|`, falsifying any claimed ceiling
  `C < 2 * m`. -/
theorem majoranaSeamCurrent_sector_extremes {eCharge planck : ℝ}
    (he : eCharge ≠ 0) (hh : 0 < planck) (left right : ℝ) :
    (∀ k : ℕ,
      |majoranaSeamCurrent (R (2 * k + 1)) eCharge planck left right| =
        2 * conductanceQuantum eCharge planck * |left - right| ∧
      |majoranaSeamCurrent (NS (2 * k + 1)) eCharge planck left right| =
        2 * conductanceQuantum eCharge planck * |left - right|) ∧
    (∀ k : ℕ, 0 < k →
      |majoranaSeamCurrent (R (2 * k)) eCharge planck left right| =
        4 * conductanceQuantum eCharge planck * |left - right| ∧
      majoranaSeamCurrent (NS (2 * k)) eCharge planck left right = 0) ∧
    (∀ m : ℕ, 1 < m →
      majoranaSeamCurrent (R m * NS m) eCharge planck left right = 0) ∧
    (∀ m : ℕ,
      |majoranaSeamCurrent (1 : Equiv.Perm (Fin m)) eCharge planck left right| =
        2 * (m : ℝ) * conductanceQuantum eCharge planck * |left - right|) := by
  have hG0 : 0 < conductanceQuantum eCharge planck := conductanceQuantum_pos he hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have ho := oddGain k
    unfold majoranaSeamCurrent
    simp only [ho.1, ho.2, abs_mul, abs_of_pos hG0]
    norm_num
  · intro k hk
    have hev := evenGain k hk
    unfold majoranaSeamCurrent
    simp only [hev.1, hev.2, abs_mul, abs_of_pos hG0]
    norm_num
  · intro m hm
    unfold majoranaSeamCurrent
    rw [mixedGain m hm, zero_mul, zero_mul]
  · intro m
    unfold majoranaSeamCurrent
    rw [seamConductance_one, abs_mul, abs_mul, abs_of_pos hG0,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))]

/-- Landauer irreversible erasure-heat floor for erasing `bits` at bath temperature `T`:
`Q_L = bits * kB * T * ln 2`. -/
def landauerHeat (kB T : ℝ) (bits : ℕ) : ℝ :=
  (bits : ℝ) * kB * T * Real.log 2

/-- **Two-sided d9 numerical Landauer erasure-heat pin** (directly consuming
`CarnotEnergyBridge.log_two_two_sided`). -/
theorem landauerHeat_two_sided_d9 {kB T : ℝ} (hkB : 0 ≤ kB) (hT : 0 ≤ T) (bits : ℕ) :
    (bits : ℝ) * kB * T * 0.6931471803 ≤ landauerHeat kB T bits ∧
      landauerHeat kB T bits ≤ (bits : ℝ) * kB * T * 0.6931471808 := by
  have hlog := log_two_two_sided
  have hcoef : 0 ≤ (bits : ℝ) * kB * T := by positivity
  unfold landauerHeat
  exact ⟨mul_le_mul_of_nonneg_left hlog.1 hcoef, mul_le_mul_of_nonneg_left hlog.2 hcoef⟩

/-- **Exact Landauer–Majorana dissipative current ceiling**:
under total power budget `P_tot` shared between Joule transport power `I · ΔV`, Landauer
erasure heat `Q_L`, and nonnegative protocol waste `waste ≥ 0`:
`majoranaSeamCurrent^2 ≤ seamConductance σ * G₀ * (P_tot - landauerHeat kB T bits)`,
with exact equality attained at reversible zero waste (`waste = 0`) and full budget usage. -/
theorem landauer_majorana_current_sq_le {m : ℕ} (σ : Equiv.Perm (Fin m))
    {eCharge planck left right kB T waste P_tot : ℝ}
    (he : eCharge ≠ 0) (hh : 0 < planck) (hwaste : 0 ≤ waste) (bits : ℕ)
    (hbudget : majoranaJoulePower σ eCharge planck left right +
      landauerHeat kB T bits + waste ≤ P_tot) :
    (majoranaSeamCurrent σ eCharge planck left right) ^ 2 ≤
      seamConductance σ * conductanceQuantum eCharge planck *
        (P_tot - landauerHeat kB T bits) := by
  have hG0 : 0 < conductanceQuantum eCharge planck := conductanceQuantum_pos he hh
  have hS : 0 ≤ seamConductance σ := (seamConductance_fin_sandwich σ).1
  have hP : majoranaJoulePower σ eCharge planck left right ≤ P_tot - landauerHeat kB T bits := by
    linarith
  have hid : (majoranaSeamCurrent σ eCharge planck left right) ^ 2 =
      seamConductance σ * conductanceQuantum eCharge planck *
        majoranaJoulePower σ eCharge planck left right := by
    rw [majoranaJoulePower_eq]
    unfold majoranaSeamCurrent
    ring
  rw [hid]
  exact mul_le_mul_of_nonneg_left hP (mul_nonneg hS hG0.le)

/-- **Reversible Landauer–Majorana attainment witness** (`waste = 0`):
for any active seam (`0 < seamConductance σ`) and excess power `P_tot ≥ landauerHeat kB T bits`,
there exists a terminal bias `left` (with `right = 0`) saturating the Landauer–Majorana
current ceiling with exact equality. -/
theorem landauer_majorana_current_attained {m : ℕ} (σ : Equiv.Perm (Fin m))
    (hfix : ∃ i, σ i = i) {eCharge planck kB T P_tot : ℝ}
    (he : eCharge ≠ 0) (hh : 0 < planck) (bits : ℕ)
    (hP : landauerHeat kB T bits ≤ P_tot) :
    ∃ left : ℝ,
      majoranaJoulePower σ eCharge planck left 0 + landauerHeat kB T bits = P_tot ∧
      (majoranaSeamCurrent σ eCharge planck left 0) ^ 2 =
        seamConductance σ * conductanceQuantum eCharge planck *
          (P_tot - landauerHeat kB T bits) := by
  have hG0 : 0 < conductanceQuantum eCharge planck := conductanceQuantum_pos he hh
  have hSpos : 0 < seamConductance σ := by
    by_contra h
    push Not at h
    have hz : seamConductance σ = 0 := le_antisymm h (seamConductance_fin_sandwich σ).1
    rcases hfix with ⟨i, hi⟩
    exact (seamConductance_zero_iff σ).mp hz i hi
  let G : ℝ := seamConductance σ * conductanceQuantum eCharge planck
  have hGpos : 0 < G := mul_pos hSpos hG0
  let left : ℝ := Real.sqrt ((P_tot - landauerHeat kB T bits) / G)
  have hrem : 0 ≤ P_tot - landauerHeat kB T bits := sub_nonneg.mpr hP
  have hsq : left ^ 2 = (P_tot - landauerHeat kB T bits) / G :=
    Real.sq_sqrt (div_nonneg hrem hGpos.le)
  refine ⟨left, ?_, ?_⟩
  · rw [majoranaJoulePower_eq, sub_zero]
    change G * left ^ 2 + landauerHeat kB T bits = P_tot
    rw [hsq, mul_div_cancel₀ _ (ne_of_gt hGpos)]
    ring
  · unfold majoranaSeamCurrent
    rw [sub_zero]
    change (G * left) ^ 2 = G * (P_tot - landauerHeat kB T bits)
    rw [mul_pow, hsq]
    field_simp [ne_of_gt hGpos]

/-- **Bridge to `EnergyDissipation.dissipation_integral_le_forward`**:
for any forward projected Navier–Stokes trajectory `u' = -ν A u + B u` with skew `B`
and spectral floor `lamMin * ‖u‖² ≤ ⟨A u, u⟩`, the Landauer–Majorana time-integrated
dissipative work is bounded by `‖u 0‖² - ‖u T‖² ≤ ‖u 0‖²` and the enstrophy integral
satisfies the two-sided envelope tied to `lamMin`. -/
theorem dissipative_flow_landauer_energy_bridge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : ℝ} (hν : 0 < ν) (A B : E → E) (u u' : ℝ → E)
    (hu : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (u' t) (Set.Ici (0 : ℝ)) t)
    (hode : ∀ t : ℝ, 0 ≤ t → u' t = -(ν • A (u t)) + B (u t))
    (hB : ∀ t : ℝ, 0 ≤ t → inner ℝ (B (u t)) (u t) = 0)
    (hcont : ContinuousOn (fun t : ℝ => (inner ℝ (A (u t)) (u t) : ℝ)) (Set.Ici (0 : ℝ)))
    (hA_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ (inner ℝ (A (u t)) (u t) : ℝ))
    {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ (∫ t in Set.Ioc (0 : ℝ) T, (inner ℝ (A (u t)) (u t) : ℝ)) ∧
      (∫ t in Set.Ioc (0 : ℝ) T, (inner ℝ (A (u t)) (u t) : ℝ)) ≤ ‖u 0‖ ^ 2 / (2 * ν) ∧
      2 * ν * (∫ t in (0 : ℝ)..T, (inner ℝ (A (u t)) (u t) : ℝ)) = ‖u 0‖ ^ 2 - ‖u T‖ ^ 2 := by
  have hid := energy_dissipation_identity_forward ν A B u u' hu hode hB hcont hT
  have hle := dissipation_integral_le_forward hν A B u u' hu hode hB hcont hT
  have hnonneg : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) T, (inner ℝ (A (u t)) (u t) : ℝ) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t ht => hA_nonneg t ht.1.le
  exact ⟨hnonneg, hle, by linarith⟩

end MajoranaChargeAndFlux

/-! ## Section 2: Coarse-Graining Projection Towers (Mode Truncation & Doubly-Stochastic Averaging) -/

section ModeTruncationTower

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spatial/modal truncation projection onto retained subset `K ⊆ ι`. -/
def modeTrunc (K : Finset ι) (ψ : ι → ℂ) (i : ι) : ℂ :=
  if i ∈ K then ψ i else 0

/-- Complementary unresolved high-mode residual `ψ - modeTrunc K ψ`. -/
def modeResidual (K : Finset ι) (ψ : ι → ℂ) (i : ι) : ℂ :=
  if i ∈ K then 0 else ψ i

omit [Fintype ι] in
/-- Exact pointwise decomposition `ψ = modeTrunc K ψ + modeResidual K ψ`. -/
theorem modeTrunc_add_residual (K : Finset ι) (ψ : ι → ℂ) (i : ι) :
    modeTrunc K ψ i + modeResidual K ψ i = ψ i := by
  unfold modeTrunc modeResidual
  split <;> simp

omit [Fintype ι] in
/-- Tower composition law: `modeTrunc K₁ (modeTrunc K₂ ψ) = modeTrunc (K₁ ∩ K₂) ψ`. -/
theorem modeTrunc_comp (K₁ K₂ : Finset ι) (ψ : ι → ℂ) :
    modeTrunc K₁ (modeTrunc K₂ ψ) = modeTrunc (K₁ ∩ K₂) ψ := by
  funext i
  unfold modeTrunc
  by_cases h1 : i ∈ K₁ <;> by_cases h2 : i ∈ K₂ <;> simp [h1, h2]

omit [Fintype ι] in
/-- Nested coarse-graining tower idempotence: `K₁ ⊆ K₂ → P_{K₁} ∘ P_{K₂} = P_{K₁}`. -/
theorem modeTrunc_tower {K₁ K₂ : Finset ι} (hsub : K₁ ⊆ K₂) (ψ : ι → ℂ) :
    modeTrunc K₁ (modeTrunc K₂ ψ) = modeTrunc K₁ ψ := by
  rw [modeTrunc_comp, Finset.inter_eq_left.mpr hsub]

/-- Exact Parseval energy splitting:
`totalMass ψ = totalMass (modeTrunc K ψ) + totalMass (modeResidual K ψ)`. -/
theorem totalMass_modeTrunc_split (K : Finset ι) (ψ : ι → ℂ) :
    totalMass ψ = totalMass (modeTrunc K ψ) + totalMass (modeResidual K ψ) := by
  unfold totalMass modeTrunc modeResidual
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ K <;> simp [hi]

/-- Exact Parseval enstrophy/dissipation splitting:
`totalEnstrophy lam ψ = totalEnstrophy lam (modeTrunc K ψ) + totalEnstrophy lam (modeResidual K ψ)`. -/
theorem totalEnstrophy_modeTrunc_split (lam : ι → ℝ) (K : Finset ι) (ψ : ι → ℂ) :
    totalEnstrophy lam ψ =
      totalEnstrophy lam (modeTrunc K ψ) + totalEnstrophy lam (modeResidual K ψ) := by
  unfold totalEnstrophy modeTrunc modeResidual
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ K <;> simp [hi]

/-- **Coarse-graining energy & residual dissipation monotonicity along nested towers**
(`K₁ ⊆ K₂`): coarsening monotonically lowers resolved energy/enstrophy and monotonically
raises unresolved residual energy/dissipation. -/
theorem modeTrunc_tower_monotone {K₁ K₂ : Finset ι} (hsub : K₁ ⊆ K₂)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (ψ : ι → ℂ) :
    totalMass (modeTrunc K₁ ψ) ≤ totalMass (modeTrunc K₂ ψ) ∧
      totalMass (modeResidual K₂ ψ) ≤ totalMass (modeResidual K₁ ψ) ∧
      totalEnstrophy lam (modeTrunc K₁ ψ) ≤ totalEnstrophy lam (modeTrunc K₂ ψ) ∧
      totalEnstrophy lam (modeResidual K₂ ψ) ≤ totalEnstrophy lam (modeResidual K₁ ψ) := by
  have hM : totalMass (modeTrunc K₁ ψ) ≤ totalMass (modeTrunc K₂ ψ) := by
    unfold totalMass modeTrunc
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : i ∈ K₁
    · simp [h1, hsub h1]
    · by_cases h2 : i ∈ K₂ <;> simp [h1, h2]
  have hE : totalEnstrophy lam (modeTrunc K₁ ψ) ≤ totalEnstrophy lam (modeTrunc K₂ ψ) := by
    unfold totalEnstrophy modeTrunc
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : i ∈ K₁
    · simp [h1, hsub h1]
    · by_cases h2 : i ∈ K₂
      · simp [h1, h2]; exact mul_nonneg (hlam i) (sq_nonneg _)
      · simp [h1, h2]
  have hMs1 := totalMass_modeTrunc_split K₁ ψ
  have hMs2 := totalMass_modeTrunc_split K₂ ψ
  have hEs1 := totalEnstrophy_modeTrunc_split lam K₁ ψ
  have hEs2 := totalEnstrophy_modeTrunc_split lam K₂ ψ
  exact ⟨hM, by linarith, hE, by linarith⟩

/-- **Majorana cut-current capacity contracts monotonically along any truncation tower**:
`K₁ ⊆ K₂ → cutCurrentCapacity κ (modeTrunc K₁ ψ) S ≤ cutCurrentCapacity κ (modeTrunc K₂ ψ) S ≤ cutCurrentCapacity κ ψ S`. -/
theorem cutCurrentCapacity_modeTrunc_tower (κ : ι → ι → ℝ) (ψ : ι → ℂ) (S : Finset ι)
    {K₁ K₂ : Finset ι} (hsub : K₁ ⊆ K₂) :
    cutCurrentCapacity κ (modeTrunc K₁ ψ) S ≤ cutCurrentCapacity κ (modeTrunc K₂ ψ) S ∧
      cutCurrentCapacity κ (modeTrunc K₂ ψ) S ≤ cutCurrentCapacity κ ψ S := by
  have hnorm12 : ∀ i, ‖modeTrunc K₁ ψ i‖ ≤ ‖modeTrunc K₂ ψ i‖ := fun i => by
    unfold modeTrunc
    by_cases h1 : i ∈ K₁
    · simp [h1, hsub h1]
    · by_cases h2 : i ∈ K₂ <;> simp [h1, h2]
  have hnorm2 : ∀ i, ‖modeTrunc K₂ ψ i‖ ≤ ‖ψ i‖ := fun i => by
    unfold modeTrunc
    by_cases h2 : i ∈ K₂ <;> simp [h2]
  unfold cutCurrentCapacity
  constructor
  · gcongr with i _ j _
    · exact hnorm12 i
    · exact hnorm12 j
  · gcongr with i _ j _
    · exact hnorm2 i
    · exact hnorm2 j

/-- **Exact Majorana truncation current-defect bound**:
the change in oriented Majorana cut current caused by mode truncation `K` is bounded by the
exact capacity drop `cutCurrentCapacity κ ψ S - cutCurrentCapacity κ (modeTrunc K ψ) S`. -/
theorem abs_cutCurrent_modeTrunc_defect (κ : ι → ι → ℝ) (ψ : ι → ℂ) (S K : Finset ι) :
    |cutCurrent (madelungFlux κ ψ) S - cutCurrent (madelungFlux κ (modeTrunc K ψ)) S| ≤
      cutCurrentCapacity κ ψ S - cutCurrentCapacity κ (modeTrunc K ψ) S := by
  have hdiff :
      cutCurrent (madelungFlux κ ψ) S - cutCurrent (madelungFlux κ (modeTrunc K ψ)) S =
        ∑ i ∈ S, ∑ j ∈ Sᶜ,
          (madelungFlux κ ψ i j - madelungFlux κ (modeTrunc K ψ) i j) := by
    unfold cutCurrent
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_sub_distrib]
  have hcap_expand : ∀ ϕ : ι → ℂ,
      cutCurrentCapacity κ ϕ S =
        ∑ i ∈ S, ∑ j ∈ Sᶜ, (2 * |κ i j| * ‖ϕ i‖ * ‖ϕ j‖) := by
    intro ϕ
    unfold cutCurrentCapacity
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcap :
      cutCurrentCapacity κ ψ S - cutCurrentCapacity κ (modeTrunc K ψ) S =
        ∑ i ∈ S, ∑ j ∈ Sᶜ,
          (2 * |κ i j| * ‖ψ i‖ * ‖ψ j‖ -
            2 * |κ i j| * ‖modeTrunc K ψ i‖ * ‖modeTrunc K ψ j‖) := by
    rw [hcap_expand ψ, hcap_expand (modeTrunc K ψ), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_sub_distrib]
  rw [hdiff, hcap]
  calc
    |∑ i ∈ S, ∑ j ∈ Sᶜ, (madelungFlux κ ψ i j - madelungFlux κ (modeTrunc K ψ) i j)|
        ≤ ∑ i ∈ S, |∑ j ∈ Sᶜ, (madelungFlux κ ψ i j - madelungFlux κ (modeTrunc K ψ) i j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, |madelungFlux κ ψ i j - madelungFlux κ (modeTrunc K ψ) i j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ,
          (2 * |κ i j| * ‖ψ i‖ * ‖ψ j‖ -
            2 * |κ i j| * ‖modeTrunc K ψ i‖ * ‖modeTrunc K ψ j‖) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          unfold modeTrunc
          by_cases hi : i ∈ K <;> by_cases hj : j ∈ K
          · simp [hi, hj, madelungFlux]
          · simp only [hi, hj, ↓reduceIte, norm_zero, mul_zero, sub_zero]
            have hz : madelungFlux κ (fun x => if x ∈ K then ψ x else 0) i j = 0 := by
              unfold madelungFlux edgeCurrent
              simp [hj]
            rw [hz, sub_zero]
            exact abs_edgeCurrent_le (κ i j) (ψ i) (ψ j)
          · simp only [hi, hj, ↓reduceIte, norm_zero, mul_zero, zero_mul, sub_zero]
            have hz : madelungFlux κ (fun x => if x ∈ K then ψ x else 0) i j = 0 := by
              unfold madelungFlux edgeCurrent
              simp [hi]
            rw [hz, sub_zero]
            exact abs_edgeCurrent_le (κ i j) (ψ i) (ψ j)
          · simp only [hi, hj, ↓reduceIte, norm_zero, mul_zero, sub_zero]
            have hz : madelungFlux κ (fun x => if x ∈ K then ψ x else 0) i j = 0 := by
              unfold madelungFlux edgeCurrent
              simp [hi]
            rw [hz, sub_zero]
            exact abs_edgeCurrent_le (κ i j) (ψ i) (ψ j)

/-- **Falsification witness for naive signed-current monotonicity under mode truncation**:
although Majorana `cutCurrentCapacity` contracts monotonically along every truncation tower,
the signed magnitude `|cutCurrent|` CAN strictly INCREASE when mode truncation removes an
opposing destructive-interference edge (`0 < 2`). -/
theorem signed_cutCurrent_not_monotone_under_modeTrunc :
    let κ : Fin 3 → Fin 3 → ℝ := fun _ _ => 1
    let S : Finset (Fin 3) := {0}
    let K : Finset (Fin 3) := {0, 1}
    let ψ : Fin 3 → ℂ := fun i =>
      match i with
      | 0 => 1
      | 1 => Complex.I
      | 2 => -Complex.I
    cutCurrent (madelungFlux κ ψ) S = 0 ∧
    cutCurrent (madelungFlux κ (modeTrunc K ψ)) S = 2 ∧
    |cutCurrent (madelungFlux κ ψ) S| < |cutCurrent (madelungFlux κ (modeTrunc K ψ)) S| := by
  intro κ S K ψ
  have hSc : Sᶜ = ({1, 2} : Finset (Fin 3)) := by decide
  have hfull : cutCurrent (madelungFlux κ ψ) S = 0 := by
    unfold cutCurrent
    rw [hSc]
    simp [S, madelungFlux, edgeCurrent, κ, ψ]
  have htrunc : cutCurrent (madelungFlux κ (modeTrunc K ψ)) S = 2 := by
    unfold cutCurrent
    rw [hSc]
    have h0K : (0 : Fin 3) ∈ K := by decide
    have h1K : (1 : Fin 3) ∈ K := by decide
    have h2K : (2 : Fin 3) ∉ K := by decide
    simp [S, madelungFlux, edgeCurrent, κ, modeTrunc, h0K, h1K, h2K, ψ]
  refine ⟨hfull, htrunc, ?_⟩
  rw [hfull, htrunc]
  norm_num

end ModeTruncationTower

/-! ### Doubly-Stochastic Averaging Coarse-Graining Tower -/

section DoublyStochasticTower

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Apply a real matrix `M` to a complex wavefunction `ψ : ι → ℂ`. -/
def dsApplyComplex (M : Matrix ι ι ℝ) (ψ : ι → ℂ) (i : ι) : ℂ :=
  ∑ j : ι, (M i j : ℂ) * ψ j

omit [DecidableEq ι] in
/-- Real and imaginary parts of `dsApplyComplex M ψ` are `M *ᵥ (re ∘ ψ)` and `M *ᵥ (im ∘ ψ)`. -/
theorem dsApplyComplex_re_im (M : Matrix ι ι ℝ) (ψ : ι → ℂ) (i : ι) :
    (dsApplyComplex M ψ i).re = (M *ᵥ fun j => (ψ j).re) i ∧
      (dsApplyComplex M ψ i).im = (M *ᵥ fun j => (ψ j).im) i := by
  unfold dsApplyComplex
  simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum]

omit [DecidableEq ι] in
/-- Composition of complex doubly-stochastic coarse-graining steps equals matrix multiplication. -/
theorem dsApplyComplex_comp (M N : Matrix ι ι ℝ) (ψ : ι → ℂ) :
    dsApplyComplex M (dsApplyComplex N ψ) = dsApplyComplex (M * N) ψ := by
  funext i
  unfold dsApplyComplex
  simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- Exact mass preservation for real vectors under doubly-stochastic averaging:
`∑ i, (M *ᵥ x) i = ∑ j, x j`. -/
theorem ds_sum_preserve {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) (x : ι → ℝ) :
    ∑ i : ι, (M *ᵥ x) i = ∑ j : ι, x j :=
  sum_mulVec_of_mem_doublyStochastic hM

/-- Pointwise Jensen / Cauchy–Schwarz square bound for any row-stochastic matrix row:
`((M *ᵥ x) i)² ≤ ∑ j, M i j * (x j)²`. -/
theorem row_stochastic_sq_le {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι)
    (x : ι → ℝ) (i : ι) :
    ((M *ᵥ x) i) ^ 2 ≤ ∑ j : ι, M i j * (x j) ^ 2 := by
  have hrow : ∑ j : ι, M i j = 1 := sum_row_of_mem_doublyStochastic hM i
  have hnn : ∀ j : ι, 0 ≤ M i j := fun j => nonneg_of_mem_doublyStochastic hM
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun j => Real.sqrt (M i j)) (fun j => Real.sqrt (M i j) * x j)
  have h1 : (∑ j : ι, Real.sqrt (M i j) * (Real.sqrt (M i j) * x j)) = (M *ᵥ x) i := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hnn j)]
  have h2 : (∑ j : ι, Real.sqrt (M i j) ^ 2) = 1 := by
    calc
      (∑ j : ι, Real.sqrt (M i j) ^ 2) = ∑ j : ι, M i j :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hnn j)
      _ = 1 := hrow
  have h3 : (∑ j : ι, (Real.sqrt (M i j) * x j) ^ 2) = ∑ j : ι, M i j * (x j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (hnn j)]
  rw [h1, h2, h3, one_mul] at hcs
  exact hcs

/-- **Doubly-stochastic real L² energy contraction**:
`∑ i, ((M *ᵥ x) i)² ≤ ∑ j, (x j)²`. -/
theorem ds_l2_contraction {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) (x : ι → ℝ) :
    ∑ i : ι, ((M *ᵥ x) i) ^ 2 ≤ ∑ j : ι, (x j) ^ 2 := by
  calc
    (∑ i : ι, ((M *ᵥ x) i) ^ 2)
        ≤ ∑ i : ι, ∑ j : ι, M i j * (x j) ^ 2 :=
          Finset.sum_le_sum fun i _ => row_stochastic_sq_le hM x i
    _ = ∑ j : ι, (∑ i : ι, M i j) * (x j) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ j : ι, (x j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sum_col_of_mem_doublyStochastic hM j, one_mul]

/-- **Doubly-stochastic real L¹ contraction**:
`∑ i, |(M *ᵥ x) i| ≤ ∑ j, |x j|`. -/
theorem ds_l1_contraction {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) (x : ι → ℝ) :
    ∑ i : ι, |(M *ᵥ x) i| ≤ ∑ j : ι, |x j| := by
  calc
    (∑ i : ι, |(M *ᵥ x) i|)
        ≤ ∑ i : ι, ∑ j : ι, M i j * |x j| := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [Matrix.mulVec, dotProduct]
          calc
            |∑ j : ι, M i j * x j| ≤ ∑ j : ι, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : ι, M i j * |x j| := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic hM)]
    _ = ∑ j : ι, (∑ i : ι, M i j) * |x j| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ j : ι, |x j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sum_col_of_mem_doublyStochastic hM j, one_mul]

/-- **Doubly-stochastic complex wave-energy contraction**:
`totalMass (dsApplyComplex M ψ) ≤ totalMass ψ`. -/
theorem ds_totalMass_contraction {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι)
    (ψ : ι → ℂ) :
    totalMass (dsApplyComplex M ψ) ≤ totalMass ψ := by
  rw [totalMass_eq_sum_normSq, totalMass_eq_sum_normSq]
  have hre := ds_l2_contraction hM (fun j => (ψ j).re)
  have him := ds_l2_contraction hM (fun j => (ψ j).im)
  have hsplit : ∀ ϕ : ι → ℂ,
      (∑ i : ι, Complex.normSq (ϕ i)) =
        (∑ i : ι, (ϕ i).re ^ 2) + (∑ i : ι, (ϕ i).im ^ 2) := by
    intro ϕ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_apply]
    ring
  rw [hsplit (dsApplyComplex M ψ), hsplit ψ]
  have hre_eq : (∑ i : ι, (dsApplyComplex M ψ i).re ^ 2) =
      ∑ i : ι, ((M *ᵥ fun j => (ψ j).re) i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [(dsApplyComplex_re_im M ψ i).1]
  have him_eq : (∑ i : ι, (dsApplyComplex M ψ i).im ^ 2) =
      ∑ i : ι, ((M *ᵥ fun j => (ψ j).im) i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [(dsApplyComplex_re_im M ψ i).2]
  rw [hre_eq, him_eq]
  linarith

/-- Residual coarse-graining energy defect dissipated by doubly-stochastic averaging `M`:
`D_M(ψ) = totalMass ψ - totalMass (dsApplyComplex M ψ)`. -/
def coarseEnergyDefect (M : Matrix ι ι ℝ) (ψ : ι → ℂ) : ℝ :=
  totalMass ψ - totalMass (dsApplyComplex M ψ)

/-- Residual coarse-graining energy defect is nonnegative for every doubly-stochastic kernel. -/
theorem coarseEnergyDefect_nonneg {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι)
    (ψ : ι → ℂ) :
    0 ≤ coarseEnergyDefect M ψ :=
  sub_nonneg.mpr (ds_totalMass_contraction hM ψ)

/-- **Coarse-graining residual dissipation monotonicity along doubly-stochastic towers**:
composing an additional doubly-stochastic step `M` on top of `N` monotonically increases
residual dissipated energy: `coarseEnergyDefect N ψ ≤ coarseEnergyDefect (M * N) ψ`. -/
theorem coarseEnergyDefect_tower_monotone {M N : Matrix ι ι ℝ}
    (hM : M ∈ doublyStochastic ℝ ι) (ψ : ι → ℂ) :
    coarseEnergyDefect N ψ ≤ coarseEnergyDefect (M * N) ψ := by
  unfold coarseEnergyDefect
  rw [← dsApplyComplex_comp]
  have h := ds_totalMass_contraction hM (dsApplyComplex N ψ)
  linarith

/-- Dobrushin ergodicity coefficient of a matrix `M` on finite state space `ι`:
`δ(M) = (1/2) * max_{i, k} ∑_j |M i j - M k j|`. -/
def dobrushinCoeff [Nonempty ι] (M : Matrix ι ι ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun p : ι × ι =>
    (1 / 2 : ℝ) * ∑ j : ι, |M p.1 j - M p.2 j|)

/-- **Two-sided bracket on the Dobrushin ergodicity coefficient**:
for every doubly-stochastic matrix `M`, `0 ≤ dobrushinCoeff M ≤ 1`. -/
theorem dobrushinCoeff_two_sided [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M ∈ doublyStochastic ℝ ι) :
    0 ≤ dobrushinCoeff M ∧ dobrushinCoeff M ≤ 1 := by
  unfold dobrushinCoeff
  constructor
  · obtain ⟨i0⟩ := ‹Nonempty ι›
    have hle := Finset.le_sup'
      (f := fun p : ι × ι => (1 / 2 : ℝ) * ∑ j : ι, |M p.1 j - M p.2 j|)
      (Finset.mem_univ (i0, i0))
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) * ∑ j : ι, |M i0 j - M i0 j| := by
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact h0.trans hle
  · refine Finset.sup'_le _ _ fun p _ => ?_
    have htri : ∑ j : ι, |M p.1 j - M p.2 j| ≤ (∑ j : ι, M p.1 j) + ∑ j : ι, M p.2 j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : 0 ≤ M p.1 j := nonneg_of_mem_doublyStochastic hM
      have h2 : 0 ≤ M p.2 j := nonneg_of_mem_doublyStochastic hM
      calc
        |M p.1 j - M p.2 j| ≤ |M p.1 j| + |M p.2 j| := abs_sub _ _
        _ = M p.1 j + M p.2 j := by rw [abs_of_nonneg h1, abs_of_nonneg h2]
    rw [sum_row_of_mem_doublyStochastic hM p.1, sum_row_of_mem_doublyStochastic hM p.2] at htri
    linarith

/-- **Dobrushin oscillation contraction for potential biases / observables**:
if `|v j - v l| ≤ osc` for all `j, l`, then `|(M *ᵥ v) i - (M *ᵥ v) k| ≤ dobrushinCoeff M * osc`.
In particular, terminal potential bias `|left - right|` (and hence every Landauer–Majorana
contact current) contracts by at least `dobrushinCoeff M` under doubly-stochastic averaging. -/
theorem dobrushin_oscillation_contraction [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M ∈ doublyStochastic ℝ ι) (v : ι → ℝ) {osc : ℝ}
    (hosc : ∀ j l : ι, |v j - v l| ≤ osc) (i k : ι) :
    |(M *ᵥ v) i - (M *ᵥ v) k| ≤ dobrushinCoeff M * osc := by
  let vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  let vmax : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  let mid : ℝ := (vmin + vmax) / 2
  have hmid : ∀ j : ι, |v j - mid| ≤ osc / 2 := by
    intro j
    have hj_ge : vmin ≤ v j := Finset.inf'_le v (Finset.mem_univ j)
    have hj_le : v j ≤ vmax := Finset.le_sup' v (Finset.mem_univ j)
    obtain ⟨jmin, _, hjmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
    obtain ⟨jmax, _, hjmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
    have hspan : vmax - vmin ≤ osc := by
      have h1 := hosc jmax jmin
      rw [← hjmax, ← hjmin] at h1
      exact (le_abs_self _).trans h1
    rw [abs_le]
    dsimp only [mid]
    constructor <;> linarith
  have hrow_diff : (∑ j : ι, (M i j - M k j) * mid) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib,
      sum_row_of_mem_doublyStochastic hM i, sum_row_of_mem_doublyStochastic hM k, sub_self,
      zero_mul]
  have hdiff : (M *ᵥ v) i - (M *ᵥ v) k = ∑ j : ι, (M i j - M k j) * (v j - mid) := by
    simp only [Matrix.mulVec, dotProduct]
    have hexp : ∑ j : ι, (M i j - M k j) * (v j - mid) =
        (∑ j : ι, M i j * v j) - (∑ j : ι, M k j * v j) - ∑ j : ι, (M i j - M k j) * mid := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, hrow_diff, sub_zero]
  have hpair_le : (1 / 2 : ℝ) * ∑ j : ι, |M i j - M k j| ≤ dobrushinCoeff M :=
    Finset.le_sup'
      (f := fun p : ι × ι => (1 / 2 : ℝ) * ∑ j : ι, |M p.1 j - M p.2 j|)
      (Finset.mem_univ (i, k))
  have hosc_nn : 0 ≤ osc := by
    obtain ⟨j0⟩ := ‹Nonempty ι›
    have := hosc j0 j0
    simp only [sub_self, abs_zero] at this
    exact this
  calc
    |(M *ᵥ v) i - (M *ᵥ v) k|
        = |∑ j : ι, (M i j - M k j) * (v j - mid)| := by rw [hdiff]
    _ ≤ ∑ j : ι, |(M i j - M k j) * (v j - mid)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : ι, |M i j - M k j| * |v j - mid| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j : ι, |M i j - M k j| * (osc / 2) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hmid j) (abs_nonneg _)
    _ = ((1 / 2 : ℝ) * ∑ j : ι, |M i j - M k j|) * osc := by
          rw [← Finset.sum_mul]; ring
    _ ≤ dobrushinCoeff M * osc :=
          mul_le_mul_of_nonneg_right hpair_le hosc_nn

/-- Convex doubly-stochastic relaxation channel `R_α = (1 - α) I + α J_unif` on `ι`:
interpolates continuously from identity (`α = 0`) to complete uniform mixing (`α = 1`). -/
def relaxationKernel (ι : Type*) [Fintype ι] [DecidableEq ι] (α : ℝ) : Matrix ι ι ℝ :=
  fun i j => (1 - α) * (if i = j then 1 else 0) + α / (Fintype.card ι : ℝ)

/-- `relaxationKernel ι α` is doubly stochastic for every `α ∈ [0, 1]` on nonempty `ι`. -/
theorem relaxationKernel_mem_doublyStochastic [Nonempty ι] {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    relaxationKernel ι α ∈ doublyStochastic ℝ ι := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hcard
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold relaxationKernel
    have ha : 0 ≤ 1 - α := sub_nonneg.mpr h1
    have hb : 0 ≤ α / (Fintype.card ι : ℝ) := div_nonneg h0 hcard.le
    split <;> linarith
  · intro i
    unfold relaxationKernel
    simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard_ne]
  · intro j
    unfold relaxationKernel
    simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard_ne]

/-- Exact semigroup law for the relaxation tower:
`relaxationKernel ι α * relaxationKernel ι β = relaxationKernel ι (α + β - α * β)`. -/
theorem relaxationKernel_mul [Nonempty ι] (α β : ℝ) :
    relaxationKernel ι α * relaxationKernel ι β = relaxationKernel ι (α + β - α * β) := by
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  ext i j
  simp only [Matrix.mul_apply, relaxationKernel]
  have hexp : ∀ k : ι,
      ((1 - α) * (if i = k then (1 : ℝ) else 0) + α / (Fintype.card ι : ℝ)) *
        ((1 - β) * (if k = j then (1 : ℝ) else 0) + β / (Fintype.card ι : ℝ)) =
      (1 - α) * (1 - β) * ((if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) +
      (1 - α) * (β / (Fintype.card ι : ℝ)) * (if i = k then (1 : ℝ) else 0) +
      (α / (Fintype.card ι : ℝ)) * (1 - β) * (if k = j then (1 : ℝ) else 0) +
      (α / (Fintype.card ι : ℝ)) * (β / (Fintype.card ι : ℝ)) := fun k => by ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have h1 : (∑ k : ι, (1 - α) * (1 - β) *
      ((if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0))) =
      (1 - α) * (1 - β) * (if i = j then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h2 : (∑ k : ι, (1 - α) * (β / (Fintype.card ι : ℝ)) * (if i = k then (1 : ℝ) else 0)) =
      (1 - α) * (β / (Fintype.card ι : ℝ)) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h3 : (∑ k : ι, (α / (Fintype.card ι : ℝ)) * (1 - β) * (if k = j then (1 : ℝ) else 0)) =
      (α / (Fintype.card ι : ℝ)) * (1 - β) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h4 : (∑ _k : ι, (α / (Fintype.card ι : ℝ)) * (β / (Fintype.card ι : ℝ))) =
      α * β / (Fintype.card ι : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_ne]
  rw [h1, h2, h3, h4]
  by_cases hij : i = j <;> simp [hij] <;> field_simp [hcard_ne] <;> ring

/-- Exact action of `relaxationKernel ι α` on any complex wavefunction:
`R_α ψ = (1 - α) ψ + α · mean(ψ)`. -/
theorem dsApplyComplex_relaxationKernel [Nonempty ι] (α : ℝ) (ψ : ι → ℂ) (i : ι) :
    dsApplyComplex (relaxationKernel ι α) ψ i =
      ((1 - α : ℝ) : ℂ) * ψ i +
        ((α / (Fintype.card ι : ℝ) : ℝ) : ℂ) * ∑ j : ι, ψ j := by
  unfold dsApplyComplex relaxationKernel
  simp only [Complex.ofReal_add, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [← Finset.mul_sum]

/-- **Exact `(1 - α)²` Majorana cut-current contraction under doubly-stochastic relaxation**
for any zero-mean wavefunction (`∑ j, ψ j = 0`):
both `cutCurrent` and `cutCurrentCapacity` contract by the exact factor `(1 - α)²`. -/
theorem relaxationKernel_zeroMean_majoranaCurrent_exact [Nonempty ι]
    (κ : ι → ι → ℝ) {α : ℝ} (h1 : α ≤ 1) (ψ : ι → ℂ)
    (hmean : ∑ j : ι, ψ j = 0) (S : Finset ι) :
    cutCurrent (madelungFlux κ (dsApplyComplex (relaxationKernel ι α) ψ)) S =
        (1 - α) ^ 2 * cutCurrent (madelungFlux κ ψ) S ∧
      cutCurrentCapacity κ (dsApplyComplex (relaxationKernel ι α) ψ) S =
        (1 - α) ^ 2 * cutCurrentCapacity κ ψ S := by
  have hact : ∀ i, dsApplyComplex (relaxationKernel ι α) ψ i = ((1 - α : ℝ) : ℂ) * ψ i := by
    intro i
    rw [dsApplyComplex_relaxationKernel, hmean, mul_zero, add_zero]
  constructor
  · unfold cutCurrent
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold madelungFlux edgeCurrent
    rw [hact i, hact j]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  · unfold cutCurrentCapacity
    have hnn : 0 ≤ 1 - α := sub_nonneg.mpr h1
    have hnorm : ∀ i, ‖dsApplyComplex (relaxationKernel ι α) ψ i‖ = (1 - α) * ‖ψ i‖ := by
      intro i
      rw [hact i, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hnorm i, hnorm j]
    ring

/-- **Falsification witness for dropping doubly-stochastic symmetry**:
the rank-1 column-stochastic (but not row-stochastic) collapse kernel `[[1, 1], [0, 0]]`
STRICTLY INCREASES L² energy (`2 → 4`) and is NOT doubly stochastic, proving both row and
column stochasticity are necessary for energy contraction. -/
theorem non_doublyStochastic_l2_increase_obstruction :
    let M : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 0]]
    let x : Fin 2 → ℝ := fun _ => 1
    M ∉ doublyStochastic ℝ (Fin 2) ∧
    (∑ j : Fin 2, (x j) ^ 2) = 2 ∧
    (∑ i : Fin 2, ((M *ᵥ x) i) ^ 2) = 4 ∧
    (∑ j : Fin 2, (x j) ^ 2) < ∑ i : Fin 2, ((M *ᵥ x) i) ^ 2 := by
  intro M x
  have hnot : M ∉ doublyStochastic ℝ (Fin 2) := by
    intro hM
    have hrow0 := sum_row_of_mem_doublyStochastic hM 0
    rw [Fin.sum_univ_two] at hrow0
    simp [M] at hrow0
  have h1 : (∑ j : Fin 2, (x j) ^ 2) = 2 := by
    rw [Fin.sum_univ_two]; norm_num [x]
  have h2 : (∑ i : Fin 2, ((M *ᵥ x) i) ^ 2) = 4 := by
    rw [Fin.sum_univ_two]
    simp [M, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  exact ⟨hnot, h1, h2, by linarith⟩

end DoublyStochasticTower

/-! ## Section 3: Exact Arbitrary-Modulus `ZMod M` Twisted-Floor Fourier Theory & Current Duality -/

section TwistedFloorFourier

variable {M : ℕ} [NeZero M]

/-- Primitive `M`-th root of unity `ω_M = exp(2π i / M)` on `ZMod M`. -/
def zmodRoot (M : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))

/-- `ω_M ^ M = 1`. -/
theorem zmodRoot_pow_M (M : ℕ) [NeZero M] : (zmodRoot M) ^ M = 1 := by
  unfold zmodRoot
  rw [← Complex.exp_nat_mul]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have harg : (M : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hM]
  rw [harg]
  exact Complex.exp_two_pi_mul_I

/-- `ω_M ^ (n % M) = ω_M ^ n` for every `n : ℕ`. -/
theorem zmodRoot_pow_mod (M : ℕ) [NeZero M] (n : ℕ) :
    (zmodRoot M) ^ (n % M) = (zmodRoot M) ^ n := by
  have hdiv : M * (n / M) + n % M = n := Nat.div_add_mod n M
  conv_rhs => rw [← hdiv, pow_add, pow_mul, zmodRoot_pow_M M, one_pow, one_mul]

/-- Norm of `ω_M` is `1`. -/
theorem norm_zmodRoot (M : ℕ) : ‖zmodRoot M‖ = 1 := by
  unfold zmodRoot
  have harg : (2 * Real.pi * Complex.I / (M : ℂ)) =
      ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Discrete Fourier character on `ZMod M`: `χ_r(k) = ω_M ^ (r * k).val`. -/
def fourierChar (M : ℕ) (r k : ZMod M) : ℂ :=
  (zmodRoot M) ^ (r * k).val

omit [NeZero M] in
/-- Symmetry in frequency and site: `fourierChar M r k = fourierChar M k r`. -/
theorem fourierChar_comm (r k : ZMod M) :
    fourierChar M r k = fourierChar M k r := by
  unfold fourierChar
  rw [mul_comm]

omit [NeZero M] in
/-- Character norm is `1`. -/
theorem norm_fourierChar (r k : ZMod M) : ‖fourierChar M r k‖ = 1 := by
  unfold fourierChar
  rw [norm_pow, norm_zmodRoot, one_pow]

/-- Multiplicativity in site: `χ_r(k + l) = χ_r(k) · χ_r(l)`. -/
theorem fourierChar_add_right (r k l : ZMod M) :
    fourierChar M r (k + l) = fourierChar M r k * fourierChar M r l := by
  unfold fourierChar
  rw [mul_add, ZMod.val_add, zmodRoot_pow_mod, pow_add]

/-- Multiplicativity in frequency: `χ_{r + s}(k) = χ_r(k) · χ_s(k)`. -/
theorem fourierChar_add_left (r s k : ZMod M) :
    fourierChar M (r + s) k = fourierChar M r k * fourierChar M s k := by
  rw [fourierChar_comm, fourierChar_add_right, fourierChar_comm k r, fourierChar_comm k s]

omit [NeZero M] in
/-- Value at zero: `χ_0(k) = 1` and `χ_r(0) = 1`. -/
theorem fourierChar_zero_left (k : ZMod M) : fourierChar M 0 k = 1 := by
  simp [fourierChar]

omit [NeZero M] in
theorem fourierChar_zero_right (r : ZMod M) : fourierChar M r 0 = 1 := by
  simp [fourierChar]

/-- Complex conjugation equals negation of frequency: `star (χ_r(k)) = χ_{-r}(k)`. -/
theorem star_fourierChar (r k : ZMod M) :
    star (fourierChar M r k) = fourierChar M (-r) k := by
  have hprod : fourierChar M (-r) k * fourierChar M r k = 1 := by
    rw [← fourierChar_add_left, neg_add_cancel, fourierChar_zero_left]
  have hunit : star (fourierChar M r k) * fourierChar M r k = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_fourierChar]
    norm_num
  have hne : fourierChar M r k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hunit
    exact zero_ne_one hunit
  exact mul_right_cancel₀ hne (hunit.trans hprod.symm)

/-- Nonzero frequency has `χ_r(1) ≠ 1`. -/
theorem fourierChar_one_ne_one {r : ZMod M} (hr : r ≠ 0) :
    fourierChar M r 1 ≠ 1 := by
  unfold fourierChar zmodRoot
  rw [mul_one, ← Complex.exp_nat_mul]
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hM_c : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hratio : ((r.val : ℂ) / (M : ℂ)) * (2 * Real.pi * Complex.I) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by
    calc
      ((r.val : ℂ) / (M : ℂ)) * (2 * Real.pi * Complex.I)
          = (r.val : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
  have heqC : (r.val : ℂ) / (M : ℂ) = (n : ℂ) := mul_right_cancel₀ h2piI hratio
  have hmulC : (r.val : ℂ) = (n : ℂ) * (M : ℂ) := by
    have := congrArg (fun z : ℂ => z * (M : ℂ)) heqC
    rwa [div_mul_cancel₀ _ hM_c] at this
  have hmulR : (r.val : ℝ) = (n : ℝ) * (M : ℝ) := by
    exact_mod_cast hmulC
  have hmulZ : (r.val : ℤ) = n * (M : ℤ) := by
    exact_mod_cast hmulR
  have hlt : r.val < M := ZMod.val_lt r
  have hpos : 0 < r.val := Nat.pos_of_ne_zero (fun hv => hr ((ZMod.val_eq_zero r).mp hv))
  have hn_pos : (0 : ℤ) < n := by
    by_contra hle
    push Not at hle
    have : n * (M : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (Int.natCast_nonneg M)
    omega
  have hn_ge1 : (1 : ℤ) ≤ n := by omega
  have : (M : ℤ) ≤ n * (M : ℤ) := by nlinarith
  omega

/-- **Discrete character orthogonality on `ZMod M`**:
`∑ k : ZMod M, χ_r(k) = if r = 0 then M else 0`. -/
theorem sum_fourierChar (r : ZMod M) :
    ∑ k : ZMod M, fourierChar M r k = if r = 0 then (M : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr
    simp [fourierChar_zero_left, ZMod.card]
  · simp only [hr, ↓reduceIte]
    have hshift : fourierChar M r 1 * ∑ k : ZMod M, fourierChar M r k =
        ∑ k : ZMod M, fourierChar M r k := by
      rw [Finset.mul_sum]
      have hrewrite :
          (∑ k : ZMod M, fourierChar M r 1 * fourierChar M r k) =
            ∑ k : ZMod M, fourierChar M r (k + 1) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [fourierChar_add_right, mul_comm]
      rw [hrewrite]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun k => fourierChar M r k)
    have hsub : (fourierChar M r 1 - 1) * ∑ k : ZMod M, fourierChar M r k = 0 := by
      linear_combination hshift
    rcases mul_eq_zero.mp hsub with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) (fourierChar_one_ne_one hr)
    · exact h2

/-- Unnormalized Discrete Fourier Transform on `ZMod M`:
`dft ψ r = ∑ k : ZMod M, star (χ_r(k)) * ψ k`. -/
def dft (ψ : ZMod M → ℂ) (r : ZMod M) : ℂ :=
  ∑ k : ZMod M, star (fourierChar M r k) * ψ k

omit [NeZero M] in
/-- Negating frequency equals negating site: `χ_{-r}(k) = χ_r(-k)`. -/
theorem fourierChar_neg_left (r k : ZMod M) :
    fourierChar M (-r) k = fourierChar M r (-k) := by
  unfold fourierChar
  congr 2
  ring

/-- Product of conjugate and character shifts the argument:
`star (χ_r(j)) * χ_r(k) = χ_{k - j}(r)`. -/
theorem star_fourierChar_mul_fourierChar (r j k : ZMod M) :
    star (fourierChar M r j) * fourierChar M r k = fourierChar M (k - j) r := by
  rw [star_fourierChar, fourierChar_neg_left, ← fourierChar_add_right,
    neg_add_eq_sub, fourierChar_comm]

/-- **Discrete Fourier inversion on `ZMod M`**:
`ψ k = (1 / M) * ∑ r, dft ψ r * χ_r(k)`. -/
theorem dft_inversion (ψ : ZMod M → ℂ) (k : ZMod M) :
    (1 / (M : ℂ)) * ∑ r : ZMod M, dft ψ r * fourierChar M r k = ψ k := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  unfold dft
  have hswap :
      (∑ r : ZMod M, (∑ j : ZMod M, star (fourierChar M r j) * ψ j) * fourierChar M r k) =
        ∑ j : ZMod M, (∑ r : ZMod M, fourierChar M (k - j) r) * ψ j := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_right_comm, star_fourierChar_mul_fourierChar]
  rw [hswap]
  have hcollapse :
      (∑ j : ZMod M, (∑ r : ZMod M, fourierChar M (k - j) r) * ψ j) = (M : ℂ) * ψ k := by
    rw [Finset.sum_eq_single k]
    · rw [sub_self, sum_fourierChar]
      simp
    · intro j _ hjk
      rw [sum_fourierChar]
      have hne : k - j ≠ 0 := sub_ne_zero.mpr hjk.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hcollapse]
  field_simp [hM]

/-- **Discrete Parseval / Plancherel identity on `ZMod M`**:
`totalMass ψ = (1 / M) * ∑ r : ZMod M, ‖dft ψ r‖²`. -/
theorem dft_parseval (ψ : ZMod M → ℂ) :
    totalMass ψ = (1 / (M : ℝ)) * ∑ r : ZMod M, ‖dft ψ r‖ ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hC :
      (∑ r : ZMod M, star (dft ψ r) * dft ψ r) =
        (M : ℂ) * ∑ k : ZMod M, star (ψ k) * ψ k := by
    unfold dft
    simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 :
        (∑ j : ZMod M, ∑ r : ZMod M, ∑ k : ZMod M,
            star (ψ j) * star (star (fourierChar M r j)) * (star (fourierChar M r k) * ψ k)) =
          ∑ j : ZMod M, ∑ k : ZMod M,
            (∑ r : ZMod M, fourierChar M (j - k) r) * (star (ψ j) * ψ k) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [star_star]
      have hchar : fourierChar M r j * star (fourierChar M r k) = fourierChar M (j - k) r := by
        rw [mul_comm, star_fourierChar_mul_fourierChar]
      calc
        star (ψ j) * fourierChar M r j * (star (fourierChar M r k) * ψ k)
            = (fourierChar M r j * star (fourierChar M r k)) * (star (ψ j) * ψ k) := by ring
        _ = fourierChar M (j - k) r * (star (ψ j) * ψ k) := by rw [hchar]
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [sub_self, sum_fourierChar]; simp
    · intro k _ hkj
      rw [sum_fourierChar]
      have hne : j - k ≠ 0 := sub_ne_zero.mpr hkj.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hre := congrArg Complex.re hC
  have hnorm_id : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, hnorm_id] at hre
  unfold totalMass
  field_simp [hM_ne]
  linarith

/-- DFT of a single Fourier character `χ_{r₀}` is `M * δ_{r, r₀}`. -/
theorem dft_fourierChar (r₀ r : ZMod M) :
    dft (fun k => fourierChar M r₀ k) r = if r = r₀ then (M : ℂ) else 0 := by
  unfold dft
  have hsum :
      (∑ k : ZMod M, star (fourierChar M r k) * fourierChar M r₀ k) =
        ∑ k : ZMod M, fourierChar M (r₀ - r) k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_fourierChar, ← fourierChar_add_left, neg_add_eq_sub]
  rw [hsum, sum_fourierChar]
  by_cases h : r = r₀
  · subst h; simp
  · have hne : r₀ - r ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hne]

/-- Distributed Peierls phase factor `u_θ = exp(i θ / M)` along each bond of `ZMod M`. -/
def peierlsPhase (M : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (((θ / (M : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Peierls-twisted discrete forward gradient on `ZMod M`:
`(d_θ ψ) k = exp(i θ / M) · ψ(k + 1) - ψ(k)`. -/
def twistedGrad (M : ℕ) (θ : ℝ) (ψ : ZMod M → ℂ) (k : ZMod M) : ℂ :=
  peierlsPhase M θ * ψ (k + 1) - ψ k

/-- Twisted Dirichlet energy on `ZMod M`:
`E_θ(ψ) = ∑ k : ZMod M, ‖(d_θ ψ) k‖²`. -/
def twistedDirichletEnergy (M : ℕ) [NeZero M] (θ : ℝ) (ψ : ZMod M → ℂ) : ℝ :=
  ∑ k : ZMod M, ‖twistedGrad M θ ψ k‖ ^ 2

/-- Twisted Dirichlet energy is nonnegative. -/
theorem twistedDirichletEnergy_nonneg (θ : ℝ) (ψ : ZMod M → ℂ) :
    0 ≤ twistedDirichletEnergy M θ ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- At zero twist (`θ = 0`) on a real field `f : ZMod M → ℝ`, `twistedDirichletEnergy M 0`
equals the exact `TorusHodgeModularBKM.torusLaplacian` Dirichlet form `∑ k, f k * torusLaplacian f k`. -/
theorem twistedDirichletEnergy_zero_real_eq_torusLaplacian (f : ZMod M → ℝ) :
    twistedDirichletEnergy M 0 (fun k => (f k : ℂ)) =
      ∑ k : ZMod M, f k * torusLaplacian f k := by
  rw [torusLaplacian_dirichlet_energy]
  unfold twistedDirichletEnergy twistedGrad peierlsPhase torusGrad
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Exact DFT diagonalization of the Peierls-twisted gradient**:
`dft (twistedGrad M θ ψ) r = (peierlsPhase M θ * χ_r(1) - 1) * dft ψ r`. -/
theorem dft_twistedGrad (θ : ℝ) (ψ : ZMod M → ℂ) (r : ZMod M) :
    dft (twistedGrad M θ ψ) r =
      (peierlsPhase M θ * fourierChar M r 1 - 1) * dft ψ r := by
  unfold dft twistedGrad
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hfirst :
      (∑ k : ZMod M, star (fourierChar M r k) * (peierlsPhase M θ * ψ (k + 1))) =
        (peierlsPhase M θ * fourierChar M r 1) *
          ∑ k : ZMod M, star (fourierChar M r k) * ψ k := by
    rw [← Equiv.sum_comp (Equiv.subRight (1 : ZMod M))
      (fun k => star (fourierChar M r k) * (peierlsPhase M θ * ψ (k + 1)))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change star (fourierChar M r (k - 1)) * (peierlsPhase M θ * ψ (k - 1 + 1)) = _
    have hk : k - 1 + 1 = k := sub_add_cancel k 1
    rw [hk]
    have hchar : star (fourierChar M r (k - 1)) = star (fourierChar M r k) * fourierChar M r 1 := by
      rw [star_fourierChar, star_fourierChar, sub_eq_add_neg, fourierChar_add_right]
      congr 1
      rw [fourierChar_neg_left, neg_neg]
    rw [hchar]
    ring
  rw [hfirst]
  ring

/-- Fundamental unit-circle chord identity:
`‖exp(i φ) - 1‖² = 4 * sin²(φ / 2)` for every `φ : ℝ`. -/
theorem norm_exp_I_sub_one_sq (φ : ℝ) :
    ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (φ / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_mul_I]
  simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
    mul_one, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
    Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
  have hsc := Real.sin_sq_add_cos_sq φ
  have hhalf : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    have h1 : Real.cos φ = Real.cos (2 * (φ / 2)) := by congr 1; ring
    rw [h1, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (φ / 2)]
  nlinarith

/-- Exact twisted Laplacian eigenvalue of Fourier mode `r : ZMod M` at total flux twist `θ`:
`λ_{M, θ}(r) = 4 * sin²((θ + 2π r.val) / (2M))`. -/
def twistedEigenvalue (M : ℕ) (θ : ℝ) (r : ZMod M) : ℝ :=
  4 * Real.sin ((θ + 2 * Real.pi * (r.val : ℝ)) / (2 * (M : ℝ))) ^ 2

omit [NeZero M] in
/-- Every twisted eigenvalue lies in `[0, 4]`. -/
theorem twistedEigenvalue_bounds (θ : ℝ) (r : ZMod M) :
    0 ≤ twistedEigenvalue M θ r ∧ twistedEigenvalue M θ r ≤ 4 := by
  unfold twistedEigenvalue
  have hsq_nn : 0 ≤ Real.sin ((θ + 2 * Real.pi * (r.val : ℝ)) / (2 * (M : ℝ))) ^ 2 :=
    sq_nonneg _
  have hsq_le : Real.sin ((θ + 2 * Real.pi * (r.val : ℝ)) / (2 * (M : ℝ))) ^ 2 ≤ 1 :=
    Real.sin_sq_le_one _
  constructor <;> linarith

omit [NeZero M] in
/-- Exact multiplier modulus identity:
`‖peierlsPhase M θ * χ_r(1) - 1‖² = twistedEigenvalue M θ r`. -/
theorem norm_twisted_multiplier_sq (θ : ℝ) (r : ZMod M) :
    ‖peierlsPhase M θ * fourierChar M r 1 - 1‖ ^ 2 = twistedEigenvalue M θ r := by
  have hprod :
      peierlsPhase M θ * fourierChar M r 1 =
        Complex.exp ((((θ + 2 * Real.pi * (r.val : ℝ)) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
    unfold peierlsPhase fourierChar zmodRoot
    rw [mul_one, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hprod, norm_exp_I_sub_one_sq]
  unfold twistedEigenvalue
  have harg : (θ + 2 * Real.pi * (r.val : ℝ)) / (M : ℝ) / 2 =
      (θ + 2 * Real.pi * (r.val : ℝ)) / (2 * (M : ℝ)) := by ring
  rw [harg]

/-- **Exact Fourier diagonalization of twisted Dirichlet energy on `ZMod M`**:
`twistedDirichletEnergy M θ ψ = (1 / M) * ∑ r : ZMod M, twistedEigenvalue M θ r * ‖dft ψ r‖²`. -/
theorem twistedDirichletEnergy_eq_dft_sum (θ : ℝ) (ψ : ZMod M → ℂ) :
    twistedDirichletEnergy M θ ψ =
      (1 / (M : ℝ)) * ∑ r : ZMod M, twistedEigenvalue M θ r * ‖dft ψ r‖ ^ 2 := by
  change totalMass (twistedGrad M θ ψ) = _
  rw [dft_parseval]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [dft_twistedGrad, norm_mul, mul_pow, norm_twisted_multiplier_sq]

/-- Exact twisted spectral floor on `ZMod M` at twist `θ`:
`twistedFloor M θ = min_{r : ZMod M} twistedEigenvalue M θ r`. -/
def twistedFloor (M : ℕ) [NeZero M] (θ : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (twistedEigenvalue M θ)

/-- Exact twisted spectral ceiling on `ZMod M` at twist `θ`:
`twistedCeiling M θ = max_{r : ZMod M} twistedEigenvalue M θ r`. -/
def twistedCeiling (M : ℕ) [NeZero M] (θ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (twistedEigenvalue M θ)

/-- Universal bounds `0 ≤ twistedFloor M θ ≤ twistedCeiling M θ ≤ 4`. -/
theorem twistedFloor_ceiling_bounds (θ : ℝ) :
    0 ≤ twistedFloor M θ ∧ twistedFloor M θ ≤ twistedCeiling M θ ∧ twistedCeiling M θ ≤ 4 := by
  unfold twistedFloor twistedCeiling
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.le_inf' _ _ fun r _ => (twistedEigenvalue_bounds θ r).1
  · exact (Finset.inf'_le (twistedEigenvalue M θ) (Finset.mem_univ (0 : ZMod M))).trans
      (Finset.le_sup' (twistedEigenvalue M θ) (Finset.mem_univ (0 : ZMod M)))
  · exact Finset.sup'_le _ _ fun r _ => (twistedEigenvalue_bounds θ r).2

/-- **Exact two-sided twisted Rayleigh sandwich on `ZMod M`**:
`twistedFloor M θ * totalMass ψ ≤ twistedDirichletEnergy M θ ψ ≤ twistedCeiling M θ * totalMass ψ`. -/
theorem twistedDirichletEnergy_two_sided (θ : ℝ) (ψ : ZMod M → ℂ) :
    twistedFloor M θ * totalMass ψ ≤ twistedDirichletEnergy M θ ψ ∧
      twistedDirichletEnergy M θ ψ ≤ twistedCeiling M θ * totalMass ψ := by
  have hM_nn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  rw [twistedDirichletEnergy_eq_dft_sum, dft_parseval]
  constructor
  · calc
      twistedFloor M θ * ((1 / (M : ℝ)) * ∑ r : ZMod M, ‖dft ψ r‖ ^ 2)
          = (1 / (M : ℝ)) * ∑ r : ZMod M, twistedFloor M θ * ‖dft ψ r‖ ^ 2 := by
            rw [mul_left_comm, Finset.mul_sum]
      _ ≤ (1 / (M : ℝ)) * ∑ r : ZMod M, twistedEigenvalue M θ r * ‖dft ψ r‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) hM_nn
            exact mul_le_mul_of_nonneg_right
              (Finset.inf'_le (twistedEigenvalue M θ) (Finset.mem_univ r)) (sq_nonneg _)
  · calc
      (1 / (M : ℝ)) * ∑ r : ZMod M, twistedEigenvalue M θ r * ‖dft ψ r‖ ^ 2
          ≤ (1 / (M : ℝ)) * ∑ r : ZMod M, twistedCeiling M θ * ‖dft ψ r‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) hM_nn
            exact mul_le_mul_of_nonneg_right
              (Finset.le_sup' (twistedEigenvalue M θ) (Finset.mem_univ r)) (sq_nonneg _)
      _ = twistedCeiling M θ * ((1 / (M : ℝ)) * ∑ r : ZMod M, ‖dft ψ r‖ ^ 2) := by
            rw [mul_left_comm, ← Finset.mul_sum]

/-- Exact Rayleigh evaluation on a pure Fourier mode `χ_{r₀}`:
`totalMass χ_{r₀} = M` and `twistedDirichletEnergy M θ χ_{r₀} = twistedEigenvalue M θ r₀ * M`. -/
theorem twistedDirichletEnergy_fourierChar (θ : ℝ) (r₀ : ZMod M) :
    totalMass (fun k => fourierChar M r₀ k) = (M : ℝ) ∧
      twistedDirichletEnergy M θ (fun k => fourierChar M r₀ k) =
        twistedEigenvalue M θ r₀ * (M : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hmass : totalMass (fun k => fourierChar M r₀ k) = (M : ℝ) := by
    unfold totalMass
    simp [norm_fourierChar, ZMod.card]
  refine ⟨hmass, ?_⟩
  rw [twistedDirichletEnergy_eq_dft_sum]
  rw [Finset.sum_eq_single r₀]
  · rw [dft_fourierChar]
    simp only [↓reduceIte, Complex.norm_natCast]
    field_simp [hM_ne]
  · intro r _ hr
    rw [dft_fourierChar]
    simp [hr]
  · intro h; exact absurd (Finset.mem_univ r₀) h

/-- **Exact attainment witnesses & over-tightening falsifications for `twistedFloor` and
`twistedCeiling` on arbitrary `ZMod M`**:
both endpoints are attained with `totalMass = M > 0`, falsifying any stricter lower or upper
constant. -/
theorem twistedFloor_ceiling_attained (θ : ℝ) :
    (∃ ψ_min : ZMod M → ℂ, totalMass ψ_min = (M : ℝ) ∧
      twistedDirichletEnergy M θ ψ_min = twistedFloor M θ * totalMass ψ_min) ∧
    (∃ ψ_max : ZMod M → ℂ, totalMass ψ_max = (M : ℝ) ∧
      twistedDirichletEnergy M θ ψ_max = twistedCeiling M θ * totalMass ψ_max) := by
  obtain ⟨r_min, _, hr_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (twistedEigenvalue M θ)
  obtain ⟨r_max, _, hr_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (twistedEigenvalue M θ)
  have hmin := twistedDirichletEnergy_fourierChar θ r_min
  have hmax := twistedDirichletEnergy_fourierChar θ r_max
  refine ⟨⟨fun k => fourierChar M r_min k, hmin.1, ?_⟩,
    ⟨fun k => fourierChar M r_max k, hmax.1, ?_⟩⟩
  · rw [hmin.2, hmin.1, ← hr_min]; rfl
  · rw [hmax.2, hmax.1, ← hr_max]; rfl

/-- Over-tightening falsification for `twistedFloor`: no `c > twistedFloor M θ` can be a
universal lower bound on `twistedDirichletEnergy M θ`. -/
theorem twistedFloor_no_tighter (θ : ℝ) {c : ℝ} (hc : twistedFloor M θ < c) :
    ∃ ψ : ZMod M → ℂ, 0 < totalMass ψ ∧ twistedDirichletEnergy M θ ψ < c * totalMass ψ := by
  obtain ⟨ψ_min, hM, hE⟩ := (twistedFloor_ceiling_attained (M := M) θ).1
  have hMpos : (0 : ℝ) < totalMass ψ_min := by
    rw [hM]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  refine ⟨ψ_min, hMpos, ?_⟩
  rw [hE]
  exact mul_lt_mul_of_pos_right hc hMpos

/-- Symmetry of the twisted spectrum under flux reversal `θ ↦ -θ`:
`twistedEigenvalue M (-θ) r = twistedEigenvalue M θ (-r)`. -/
theorem twistedEigenvalue_neg (θ : ℝ) (r : ZMod M) :
    twistedEigenvalue M (-θ) r = twistedEigenvalue M θ (-r) := by
  unfold twistedEigenvalue
  refine congrArg (fun x => 4 * x) ?_
  by_cases hr : r = 0
  · subst hr
    simp only [neg_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
    have : (-θ) / (2 * (M : ℝ)) = -(θ / (2 * (M : ℝ))) := by ring
    rw [this, Real.sin_neg, neg_sq]
  · have hval : (-r).val = M - r.val := by
      have hpos : 0 < r.val := Nat.pos_of_ne_zero (fun h => hr ((ZMod.val_eq_zero r).mp h))
      have hlt : r.val < M := ZMod.val_lt r
      rw [ZMod.neg_val']
      rw [Nat.mod_eq_of_lt (by omega)]
    have hlt : r.val < M := ZMod.val_lt r
    have hcast : (((-r).val : ℕ) : ℝ) = (M : ℝ) - (r.val : ℝ) := by
      rw [hval, Nat.cast_sub (le_of_lt hlt)]
    rw [hcast]
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have harg :
        (θ + 2 * Real.pi * ((M : ℝ) - (r.val : ℝ))) / (2 * (M : ℝ)) =
          Real.pi - (-θ + 2 * Real.pi * (r.val : ℝ)) / (2 * (M : ℝ)) := by
      field_simp [hM_ne]; ring
    rw [harg, Real.sin_pi_sub]

/-- **Flux-reversal invariance of `twistedFloor` and `twistedCeiling`**:
`twistedFloor M (-θ) = twistedFloor M θ` and `twistedCeiling M (-θ) = twistedCeiling M θ`. -/
theorem twistedFloor_neg (θ : ℝ) : twistedFloor M (-θ) = twistedFloor M θ := by
  unfold twistedFloor
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun r _ => ?_
    have h := Finset.inf'_le (twistedEigenvalue M (-θ)) (Finset.mem_univ (-r))
    rw [twistedEigenvalue_neg, neg_neg] at h
    exact h
  · refine Finset.le_inf' _ _ fun r _ => ?_
    have h := Finset.inf'_le (twistedEigenvalue M θ) (Finset.mem_univ (-r))
    rw [← twistedEigenvalue_neg] at h
    exact h

theorem twistedCeiling_neg (θ : ℝ) : twistedCeiling M (-θ) = twistedCeiling M θ := by
  unfold twistedCeiling
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun r _ => ?_
    rw [twistedEigenvalue_neg]
    exact Finset.le_sup' (twistedEigenvalue M θ) (Finset.mem_univ (-r))
  · refine Finset.sup'_le _ _ fun r _ => ?_
    have h := Finset.le_sup' (twistedEigenvalue M (-θ)) (Finset.mem_univ (-r))
    rw [twistedEigenvalue_neg, neg_neg] at h
    exact h

/-- **Exact closed-form twisted floor for every `M ≥ 1` and `θ ∈ [0, π]`**:
`twistedFloor M θ = 4 * sin²(θ / (2M))`. -/
theorem twistedFloor_eq_closed_form {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    twistedFloor M θ = 4 * Real.sin (θ / (2 * (M : ℝ))) ^ 2 := by
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by linarith
  have h0val : twistedEigenvalue M θ 0 = 4 * Real.sin (θ / (2 * (M : ℝ))) ^ 2 := by
    unfold twistedEigenvalue
    simp
  apply le_antisymm
  · rw [← h0val]
    exact Finset.inf'_le (twistedEigenvalue M θ) (Finset.mem_univ 0)
  · refine Finset.le_inf' _ _ fun r _ => ?_
    unfold twistedEigenvalue
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    let x : ℝ := θ / (2 * (M : ℝ))
    let y : ℝ := (θ + 2 * Real.pi * (r.val : ℝ)) / (2 * (M : ℝ))
    change Real.sin x ^ 2 ≤ Real.sin y ^ 2
    by_cases hr : r.val = 0
    · have : y = x := by simp [x, y, hr]
      rw [this]
    · have hr_ge1 : (1 : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
      have hr_le : (r.val : ℝ) ≤ (M : ℝ) - 1 := by
        have hlt : r.val < M := ZMod.val_lt r
        have : r.val + 1 ≤ M := hlt
        have hcast : (r.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast this
        linarith
      have hx_nn : 0 ≤ x := div_nonneg h0 h2M_pos.le
      have hx_le_half : x ≤ Real.pi / 2 := by
        dsimp only [x]
        rw [div_le_div_iff₀ h2M_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.pi_pos]
      have hx_le_y : x ≤ y := by
        dsimp only [x, y]
        refine div_le_div_of_nonneg_right ?_ h2M_pos.le
        nlinarith [Real.pi_pos]
      have hy_le_pi_sub_x : y ≤ Real.pi - x := by
        dsimp only [x, y]
        have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
        have hdiff : Real.pi - θ / (2 * (M : ℝ)) -
            (θ + 2 * Real.pi * (r.val : ℝ)) / (2 * (M : ℝ)) =
            (2 * Real.pi * ((M : ℝ) - 1 - (r.val : ℝ)) + 2 * (Real.pi - θ)) / (2 * (M : ℝ)) := by
          field_simp [hM_ne]; ring
        have hnum : 0 ≤ 2 * Real.pi * ((M : ℝ) - 1 - (r.val : ℝ)) + 2 * (Real.pi - θ) := by
          nlinarith [Real.pi_pos]
        have hdiv : 0 ≤ (2 * Real.pi * ((M : ℝ) - 1 - (r.val : ℝ)) + 2 * (Real.pi - θ)) /
            (2 * (M : ℝ)) := div_nonneg hnum h2M_pos.le
        linarith
      have hsinx_nn : 0 ≤ Real.sin x :=
        Real.sin_nonneg_of_nonneg_of_le_pi hx_nn (by linarith [Real.pi_pos])
      have hsin_le : Real.sin x ≤ Real.sin y := by
        by_cases hy : y ≤ Real.pi / 2
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) hy hx_le_y
        · push Not at hy
          rw [← Real.sin_pi_sub y]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) (by linarith) (by linarith)
      nlinarith

/-- **Twisted-floor gap collapse at every integer flux `θ = 2π k` (`k : ℤ`)**:
`twistedFloor M (2 * π * k) = 0`. -/
theorem twistedFloor_collapse_integer_flux (k : ℤ) :
    twistedFloor M (2 * Real.pi * (k : ℝ)) = 0 := by
  apply le_antisymm _ (twistedFloor_ceiling_bounds (M := M) _).1
  let r : ZMod M := -(k : ZMod M)
  have hle := Finset.inf'_le (twistedEigenvalue M (2 * Real.pi * (k : ℝ))) (Finset.mem_univ r)
  have hval : twistedEigenvalue M (2 * Real.pi * (k : ℝ)) r = 0 := by
    unfold twistedEigenvalue
    have hmod : ((k : ℤ) + (r.val : ℤ) : ZMod M) = 0 := by
      simp [r]
    have hdvd : (M : ℤ) ∣ ((k : ℤ) + (r.val : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (by exact_mod_cast hmod)
    rcases hdvd with ⟨q, hq⟩
    have hqR : (k : ℝ) + (r.val : ℝ) = (M : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have harg : (2 * Real.pi * (k : ℝ) + 2 * Real.pi * (r.val : ℝ)) / (2 * (M : ℝ)) =
        (q : ℝ) * Real.pi := by
      have : 2 * Real.pi * (k : ℝ) + 2 * Real.pi * (r.val : ℝ) =
          2 * Real.pi * ((k : ℝ) + (r.val : ℝ)) := by ring
      rw [this, hqR]
      field_simp [hM_ne]
    rw [harg, Real.sin_int_mul_pi]
    norm_num
  exact hle.trans (le_of_eq hval)

/-- **Strict twisted-floor gap survival on `θ ∈ (0, π]`**:
`0 < twistedFloor M θ`, monotone increasing on `[0, π]`, attaining its maximum at the
antiperiodic Majorana π-flux `θ = π` with value `4 * sin²(π / (2M))`. -/
theorem twistedFloor_survival_and_pi_max {θ : ℝ} (hpos : 0 < θ) (hpi : θ ≤ Real.pi) :
    0 < twistedFloor M θ ∧
      twistedFloor M θ ≤ twistedFloor M Real.pi ∧
      twistedFloor M Real.pi = 4 * Real.sin (Real.pi / (2 * (M : ℝ))) ^ 2 := by
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by linarith
  have hθ := twistedFloor_eq_closed_form (M := M) hpos.le hpi
  have hP := twistedFloor_eq_closed_form (M := M) Real.pi_pos.le le_rfl
  have hsin_pos : 0 < Real.sin (θ / (2 * (M : ℝ))) := by
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos hpos h2M_pos) ?_
    rw [div_lt_iff₀ h2M_pos]
    nlinarith [Real.pi_pos]
  have hsin_le : Real.sin (θ / (2 * (M : ℝ))) ≤ Real.sin (Real.pi / (2 * (M : ℝ))) := by
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ (div_le_div_of_nonneg_right hpi h2M_pos.le)
    · have : 0 ≤ θ / (2 * (M : ℝ)) := div_nonneg hpos.le h2M_pos.le
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ h2M_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
  rw [hθ, hP]
  refine ⟨by positivity, ?_, rfl⟩
  nlinarith

/-! ### Exact Twisted-Floor–Majorana Current Duality, Bloch Derivative & Sharp Universal Constants -/

/-- Cyclic real nearest-neighbor coherence `C(ψ) = ∑ k, 2 · Re(conj(ψ k) · ψ(k + 1))`. -/
def cyclicRealCoherence (ψ : ZMod M → ℂ) : ℝ :=
  ∑ k : ZMod M, 2 * ((ψ k).re * (ψ (k + 1)).re + (ψ k).im * (ψ (k + 1)).im)

/-- Cyclic Majorana / Madelung circulating current on `ZMod M`, directly built from
`HodgeMadelungPrimeArityBoundary.edgeCurrent`:
`J_circ(ψ) = ∑ k : ZMod M, edgeCurrent 1 (ψ k) (ψ (k + 1))`. -/
def cyclicMadelungCurrent (ψ : ZMod M → ℂ) : ℝ :=
  ∑ k : ZMod M, edgeCurrent 1 (ψ k) (ψ (k + 1))

/-- **Master Twisted-Energy–Majorana-Current Identity on `ZMod M`**:
`E_θ(ψ) = 2 * E(ψ) - cos(θ / M) * C(ψ) + sin(θ / M) * J_circ(ψ)`. -/
theorem twistedDirichletEnergy_eq_coherence_current (θ : ℝ) (ψ : ZMod M → ℂ) :
    twistedDirichletEnergy M θ ψ =
      2 * totalMass ψ -
        Real.cos (θ / (M : ℝ)) * cyclicRealCoherence ψ +
        Real.sin (θ / (M : ℝ)) * cyclicMadelungCurrent ψ := by
  let α : ℝ := θ / (M : ℝ)
  have hpoint : ∀ k : ZMod M,
      ‖twistedGrad M θ ψ k‖ ^ 2 =
        ‖ψ (k + 1)‖ ^ 2 + ‖ψ k‖ ^ 2 -
          Real.cos α * (2 * ((ψ k).re * (ψ (k + 1)).re + (ψ k).im * (ψ (k + 1)).im)) +
          Real.sin α * edgeCurrent 1 (ψ k) (ψ (k + 1)) := by
    intro k
    unfold twistedGrad peierlsPhase edgeCurrent
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    rw [Complex.exp_mul_I]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.mul_re, Complex.add_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
      Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.sub_im,
      Complex.mul_im, Complex.add_im, Complex.cos_ofReal_im, zero_add]
    have hsc := Real.sin_sq_add_cos_sq α
    change _ = _
    have hα : θ / (M : ℝ) = α := rfl
    rw [hα]
    nlinarith [sq_nonneg (ψ (k + 1)).re, sq_nonneg (ψ (k + 1)).im]
  unfold twistedDirichletEnergy cyclicRealCoherence cyclicMadelungCurrent
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hshift : (∑ k : ZMod M, ‖ψ (k + 1)‖ ^ 2) = totalMass ψ := by
    unfold totalMass
    exact sum_shift_add_one (fun k => ‖ψ k‖ ^ 2)
  rw [Finset.sum_add_distrib, hshift]
  change (totalMass ψ + totalMass ψ) - _ + _ = _
  ring

/-- **Exact antisymmetric chiral current splitting**:
`E_θ(ψ) - E_{-θ}(ψ) = 2 * sin(θ / M) * cyclicMadelungCurrent ψ`. -/
theorem twistedDirichletEnergy_chiral_splitting (θ : ℝ) (ψ : ZMod M → ℂ) :
    twistedDirichletEnergy M θ ψ - twistedDirichletEnergy M (-θ) ψ =
      2 * Real.sin (θ / (M : ℝ)) * cyclicMadelungCurrent ψ := by
  rw [twistedDirichletEnergy_eq_coherence_current θ ψ,
    twistedDirichletEnergy_eq_coherence_current (-θ) ψ]
  have hneg : (-θ) / (M : ℝ) = -(θ / (M : ℝ)) := by ring
  rw [hneg, Real.cos_neg, Real.sin_neg]
  ring

/-- **Exact Bloch / Hellmann–Feynman derivative identity at zero flux (`θ = 0`)**:
the twist derivative of the twisted Dirichlet energy at `θ = 0` is identically the
circulating Majorana current per lattice bond `cyclicMadelungCurrent ψ / M`. -/
theorem hasDerivAt_twistedDirichletEnergy_zero (ψ : ZMod M → ℂ) :
    HasDerivAt (fun φ : ℝ => twistedDirichletEnergy M φ ψ)
      (cyclicMadelungCurrent ψ / (M : ℝ)) 0 := by
  have hfun : (fun φ : ℝ => twistedDirichletEnergy M φ ψ) =
      fun φ : ℝ => 2 * totalMass ψ -
        Real.cos (φ / (M : ℝ)) * cyclicRealCoherence ψ +
        Real.sin (φ / (M : ℝ)) * cyclicMadelungCurrent ψ := by
    funext φ
    exact twistedDirichletEnergy_eq_coherence_current φ ψ
  rw [hfun]
  have hdiv : HasDerivAt (fun φ : ℝ => φ / (M : ℝ)) (1 / (M : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).div_const (M : ℝ)
  have hcos : HasDerivAt (fun φ : ℝ => Real.cos (φ / (M : ℝ)))
      (-Real.sin ((0 : ℝ) / (M : ℝ)) * (1 / (M : ℝ))) 0 :=
    (Real.hasDerivAt_cos _).comp 0 hdiv
  have hsin : HasDerivAt (fun φ : ℝ => Real.sin (φ / (M : ℝ)))
      (Real.cos ((0 : ℝ) / (M : ℝ)) * (1 / (M : ℝ))) 0 :=
    (Real.hasDerivAt_sin _).comp 0 hdiv
  have hcomb :=
    ((hasDerivAt_const (0 : ℝ) (2 * totalMass ψ)).sub (hcos.mul_const (cyclicRealCoherence ψ))).add
      (hsin.mul_const (cyclicMadelungCurrent ψ))
  convert hcomb using 1
  simp [zero_div, Real.sin_zero, Real.cos_zero]
  ring

/-- **Exact Quarter-Turn Identity linking `cyclicMadelungCurrent` to `twistedDirichletEnergy` at
`± M * π / 2`**:
`E_{Mπ/2}(ψ) = 2 E(ψ) + J_circ(ψ)` and `E_{-Mπ/2}(ψ) = 2 E(ψ) - J_circ(ψ)`. -/
theorem twistedDirichletEnergy_quarter_turn (ψ : ZMod M → ℂ) :
    twistedDirichletEnergy M ((M : ℝ) * Real.pi / 2) ψ =
        2 * totalMass ψ + cyclicMadelungCurrent ψ ∧
      twistedDirichletEnergy M (-((M : ℝ) * Real.pi / 2)) ψ =
        2 * totalMass ψ - cyclicMadelungCurrent ψ := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hpos : ((M : ℝ) * Real.pi / 2) / (M : ℝ) = Real.pi / 2 := by field_simp [hM_ne]
  have hneg : (-((M : ℝ) * Real.pi / 2)) / (M : ℝ) = -(Real.pi / 2) := by field_simp [hM_ne]
  constructor
  · rw [twistedDirichletEnergy_eq_coherence_current, hpos, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  · rw [twistedDirichletEnergy_eq_coherence_current, hneg, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring

/-- **Exact Twisted-Floor–Majorana Current Duality Theorem (arbitrary `M ≥ 1`)**:
for EVERY `ψ : ZMod M → ℂ`,
`-(2 - twistedFloor M (M * π / 2)) * totalMass ψ ≤ cyclicMadelungCurrent ψ ≤ (2 - twistedFloor M (M * π / 2)) * totalMass ψ`,
equivalently `|cyclicMadelungCurrent ψ| ≤ (2 - twistedFloor M (M * π / 2)) * totalMass ψ`,
AND BOTH `+` and `-` extremes are attained by explicit Fourier modes for EVERY `M ≥ 1`. -/
theorem cyclicMadelungCurrent_twistedFloor_duality :
    (∀ ψ : ZMod M → ℂ,
      |cyclicMadelungCurrent ψ| ≤
        (2 - twistedFloor M ((M : ℝ) * Real.pi / 2)) * totalMass ψ) ∧
    (∃ ψ_pos : ZMod M → ℂ, totalMass ψ_pos = (M : ℝ) ∧
      cyclicMadelungCurrent ψ_pos =
        (2 - twistedFloor M ((M : ℝ) * Real.pi / 2)) * totalMass ψ_pos) ∧
    (∃ ψ_neg : ZMod M → ℂ, totalMass ψ_neg = (M : ℝ) ∧
      cyclicMadelungCurrent ψ_neg =
        -((2 - twistedFloor M ((M : ℝ) * Real.pi / 2)) * totalMass ψ_neg)) := by
  let θq : ℝ := (M : ℝ) * Real.pi / 2
  have hnegF : twistedFloor M (-θq) = twistedFloor M θq := twistedFloor_neg θq
  refine ⟨?_, ?_, ?_⟩
  · intro ψ
    have hq := twistedDirichletEnergy_quarter_turn ψ
    have hlow_pos := (twistedDirichletEnergy_two_sided θq ψ).1
    have hlow_neg := (twistedDirichletEnergy_two_sided (-θq) ψ).1
    rw [hnegF] at hlow_neg
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨ψ_pos, hM, hE⟩ := (twistedFloor_ceiling_attained (M := M) (-θq)).1
    have hq := (twistedDirichletEnergy_quarter_turn ψ_pos).2
    rw [hnegF] at hE
    refine ⟨ψ_pos, hM, ?_⟩
    linarith
  · obtain ⟨ψ_neg, hM, hE⟩ := (twistedFloor_ceiling_attained (M := M) θq).1
    have hq := (twistedDirichletEnergy_quarter_turn ψ_neg).1
    refine ⟨ψ_neg, hM, ?_⟩
    linarith

/-- **Over-tightening falsification for the universal Majorana current–twisted-floor duality**:
no constant `c < 2 - twistedFloor M (M * π / 2)` can bound `|cyclicMadelungCurrent ψ| ≤ c * totalMass ψ`
on `ZMod M`. -/
theorem cyclicMadelungCurrent_no_tighter {c : ℝ}
    (hc : c < 2 - twistedFloor M ((M : ℝ) * Real.pi / 2)) :
    ∃ ψ : ZMod M → ℂ, 0 < totalMass ψ ∧ c * totalMass ψ < |cyclicMadelungCurrent ψ| := by
  obtain ⟨ψ_pos, hM, hJ⟩ := (cyclicMadelungCurrent_twistedFloor_duality (M := M)).2.1
  have hMpos : (0 : ℝ) < totalMass ψ_pos := by
    rw [hM]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  refine ⟨ψ_pos, hMpos, ?_⟩
  have hnonneg : 0 ≤ 2 - twistedFloor M ((M : ℝ) * Real.pi / 2) := by
    have hle := (cyclicMadelungCurrent_twistedFloor_duality (M := M)).1 ψ_pos
    have : 0 ≤ (2 - twistedFloor M ((M : ℝ) * Real.pi / 2)) * totalMass ψ_pos :=
      (abs_nonneg _).trans hle
    exact nonneg_of_mul_nonneg_left this hMpos
  rw [hJ, abs_of_nonneg (mul_nonneg hnonneg hMpos.le)]
  exact mul_lt_mul_of_pos_right hc hMpos

/-- **Exact pinned Majorana circulating-current constants on `M = 1, 2, 3, 4`**:
- `M = 1`: `2 - twistedFloor 1 (π / 2) = 0` (topological zero current),
- `M = 2`: `2 - twistedFloor 2 π = 0` (bipartite cancellation),
- `M = 3`: `2 - twistedFloor 3 (3π / 2) = √3` (exact triangular chiral bound),
- `M = 4`: `2 - twistedFloor 4 (2π) = 2` (exact quarter-turn saturation). -/
theorem cyclicMadelungCurrent_exact_constants_1_2_3_4 :
    (2 - twistedFloor 1 ((1 : ℝ) * Real.pi / 2) = 0) ∧
    (2 - twistedFloor 2 ((2 : ℝ) * Real.pi / 2) = 0) ∧
    (2 - twistedFloor 3 ((3 : ℝ) * Real.pi / 2) = Real.sqrt 3) ∧
    (2 - twistedFloor 4 ((4 : ℝ) * Real.pi / 2) = 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := twistedFloor_eq_closed_form (M := 1)
      (by linarith [Real.pi_pos] : (0 : ℝ) ≤ (1 : ℝ) * Real.pi / 2)
      (by linarith [Real.pi_pos] : (1 : ℝ) * Real.pi / 2 ≤ Real.pi)
    rw [h1]
    simp only [Nat.cast_one]
    have harg : (1 : ℝ) * Real.pi / 2 / (2 * (1 : ℝ)) = Real.pi / 4 := by ring
    rw [harg, Real.sin_pi_div_four]
    norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · have h2 := twistedFloor_eq_closed_form (M := 2)
      (by linarith [Real.pi_pos] : (0 : ℝ) ≤ (2 : ℝ) * Real.pi / 2)
      (by linarith [Real.pi_pos] : (2 : ℝ) * Real.pi / 2 ≤ Real.pi)
    rw [h2]
    simp only [Nat.cast_ofNat]
    have harg : (2 : ℝ) * Real.pi / 2 / (2 * (2 : ℝ)) = Real.pi / 4 := by ring
    rw [harg, Real.sin_pi_div_four]
    norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · have h3_val : twistedFloor 3 ((3 : ℝ) * Real.pi / 2) = 2 - Real.sqrt 3 := by
      have h3_neg : twistedFloor 3 ((3 : ℝ) * Real.pi / 2) =
          4 * Real.sin (Real.pi / 12) ^ 2 := by
        have hsin12 : Real.sin (Real.pi / 12) ^ 2 = (2 - Real.sqrt 3) / 4 := by
          have hcos := Real.cos_two_mul (Real.pi / 12)
          have h2 : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
          rw [h2, Real.cos_pi_div_six] at hcos
          have hsc := Real.sin_sq_add_cos_sq (Real.pi / 12)
          linarith
        have h2e : twistedEigenvalue 3 ((3 : ℝ) * Real.pi / 2) 2 = 4 * Real.sin (Real.pi / 12) ^ 2 := by
          unfold twistedEigenvalue
          have hval2 : ((2 : ZMod 3).val : ℝ) = 2 := by
            exact_mod_cast (by decide : (2 : ZMod 3).val = 2)
          rw [hval2]
          simp only [Nat.cast_ofNat]
          have harg : ((3 : ℝ) * Real.pi / 2 + 2 * Real.pi * 2) / (2 * (3 : ℝ)) =
              Real.pi - Real.pi / 12 := by ring
          rw [harg, Real.sin_pi_sub]
        have h0e : twistedEigenvalue 3 ((3 : ℝ) * Real.pi / 2) 0 = 2 := by
          unfold twistedEigenvalue
          simp only [ZMod.val_zero, Nat.cast_zero, Nat.cast_ofNat, mul_zero, add_zero]
          have harg : (3 : ℝ) * Real.pi / 2 / (2 * (3 : ℝ)) = Real.pi / 4 := by ring
          rw [harg, Real.sin_pi_div_four]
          norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h1e : twistedEigenvalue 3 ((3 : ℝ) * Real.pi / 2) 1 = 2 + Real.sqrt 3 := by
          unfold twistedEigenvalue
          have hval1 : ((1 : ZMod 3).val : ℝ) = 1 := by
            exact_mod_cast (by decide : (1 : ZMod 3).val = 1)
          rw [hval1]
          simp only [Nat.cast_ofNat]
          have harg : ((3 : ℝ) * Real.pi / 2 + 2 * Real.pi * 1) / (2 * (3 : ℝ)) =
              Real.pi / 12 + Real.pi / 2 := by ring
          rw [harg, Real.sin_add_pi_div_two]
          have hcos12 : Real.cos (Real.pi / 12) ^ 2 = (2 + Real.sqrt 3) / 4 := by
            linarith [Real.sin_sq_add_cos_sq (Real.pi / 12), hsin12]
          rw [hcos12]; ring
        have hsqrt3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
        have h2e_val : 4 * Real.sin (Real.pi / 12) ^ 2 = 2 - Real.sqrt 3 := by
          rw [hsin12]; ring
        apply le_antisymm
        · rw [← h2e]
          exact Finset.inf'_le (twistedEigenvalue 3 ((3 : ℝ) * Real.pi / 2)) (Finset.mem_univ 2)
        · refine Finset.le_inf' _ _ fun r _ => ?_
          fin_cases r
          · change 4 * Real.sin (Real.pi / 12) ^ 2 ≤ twistedEigenvalue 3 ((3 : ℝ) * Real.pi / 2) 0
            rw [h2e_val, h0e]; linarith
          · change 4 * Real.sin (Real.pi / 12) ^ 2 ≤ twistedEigenvalue 3 ((3 : ℝ) * Real.pi / 2) 1
            rw [h2e_val, h1e]; linarith
          · change 4 * Real.sin (Real.pi / 12) ^ 2 ≤ twistedEigenvalue 3 ((3 : ℝ) * Real.pi / 2) 2
            rw [h2e]
      rw [h3_neg]
      have hcos := Real.cos_two_mul (Real.pi / 12)
      have h2 : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
      rw [h2, Real.cos_pi_div_six] at hcos
      have hsc := Real.sin_sq_add_cos_sq (Real.pi / 12)
      linarith
    rw [h3_val]; ring
  · have h4_eq : (4 : ℝ) * Real.pi / 2 = 2 * Real.pi * ((1 : ℤ) : ℝ) := by push_cast; ring
    rw [h4_eq, twistedFloor_collapse_integer_flux (M := 4) 1]
    ring

/-! ### Fourier Coarse-Graining Tower, Doubly-Stochastic Relaxation & Two-Scale Threshold -/

/-- Spectral Fourier mode-truncation projection onto frequency subset `K ⊆ ZMod M`. -/
def fourierTrunc (K : Finset (ZMod M)) (ψ : ZMod M → ℂ) (k : ZMod M) : ℂ :=
  (1 / (M : ℂ)) * ∑ r ∈ K, dft ψ r * fourierChar M r k

/-- Spectral Fourier unresolved residual `ψ - fourierTrunc K ψ`. -/
def fourierResidual (K : Finset (ZMod M)) (ψ : ZMod M → ℂ) (k : ZMod M) : ℂ :=
  (1 / (M : ℂ)) * ∑ r ∈ Kᶜ, dft ψ r * fourierChar M r k

/-- Pointwise spectral reconstruction: `fourierTrunc K ψ k + fourierResidual K ψ k = ψ k`. -/
theorem fourierTrunc_add_residual (K : Finset (ZMod M)) (ψ : ZMod M → ℂ) (k : ZMod M) :
    fourierTrunc K ψ k + fourierResidual K ψ k = ψ k := by
  unfold fourierTrunc fourierResidual
  rw [← mul_add, Finset.sum_add_sum_compl]
  exact dft_inversion ψ k

/-- Exact DFT of a Fourier-truncated field: `dft (fourierTrunc K ψ) r = if r ∈ K then dft ψ r else 0`. -/
theorem dft_fourierTrunc (K : Finset (ZMod M)) (ψ : ZMod M → ℂ) (r : ZMod M) :
    dft (fourierTrunc K ψ) r = if r ∈ K then dft ψ r else 0 := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  conv_lhs => unfold dft fourierTrunc
  have hswap :
      (∑ k : ZMod M, star (fourierChar M r k) *
          ((1 / (M : ℂ)) * ∑ s ∈ K, dft ψ s * fourierChar M s k)) =
        (1 / (M : ℂ)) * ∑ s ∈ K, dft ψ s * (∑ k : ZMod M, fourierChar M (s - r) k) := by
    have h1 : ∀ k : ZMod M,
        star (fourierChar M r k) * ((1 / (M : ℂ)) * ∑ s ∈ K, dft ψ s * fourierChar M s k) =
          (1 / (M : ℂ)) * ∑ s ∈ K, dft ψ s * fourierChar M (s - r) k := by
      intro k
      rw [← mul_assoc, mul_comm (star (fourierChar M r k)), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [star_fourierChar, mul_left_comm, ← fourierChar_add_left, neg_add_eq_sub]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  by_cases hr : r ∈ K
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single r]
    · rw [sub_self, sum_fourierChar]; simp only [↓reduceIte]; field_simp [hM]
    · intro s _ hsr
      rw [sum_fourierChar]
      have hne : s - r ≠ 0 := sub_ne_zero.mpr hsr
      simp [hne]
    · intro h; exact absurd hr h
  · simp only [hr, ↓reduceIte]
    have hzero : (∑ s ∈ K, dft ψ s * ∑ k : ZMod M, fourierChar M (s - r) k) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [sum_fourierChar]
      have hne : s - r ≠ 0 := sub_ne_zero.mpr (fun h => hr (h ▸ hs))
      simp [hne]
    rw [hzero, mul_zero]

/-- Exact DFT of the Fourier residual: `dft (fourierResidual K ψ) r = if r ∈ Kᶜ then dft ψ r else 0`. -/
theorem dft_fourierResidual (K : Finset (ZMod M)) (ψ : ZMod M → ℂ) (r : ZMod M) :
    dft (fourierResidual K ψ) r = if r ∈ Kᶜ then dft ψ r else 0 :=
  dft_fourierTrunc Kᶜ ψ r

/-- Exact Parseval energy and twisted Dirichlet energy splittings under Fourier coarse-graining. -/
theorem fourierTrunc_energy_and_dirichlet_split (θ : ℝ) (K : Finset (ZMod M)) (ψ : ZMod M → ℂ) :
    totalMass ψ = totalMass (fourierTrunc K ψ) + totalMass (fourierResidual K ψ) ∧
      twistedDirichletEnergy M θ ψ =
        twistedDirichletEnergy M θ (fourierTrunc K ψ) +
          twistedDirichletEnergy M θ (fourierResidual K ψ) := by
  constructor
  · rw [dft_parseval ψ, dft_parseval (fourierTrunc K ψ), dft_parseval (fourierResidual K ψ),
      ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [dft_fourierTrunc, dft_fourierResidual]
    by_cases hr : r ∈ K <;> simp [hr]
  · rw [twistedDirichletEnergy_eq_dft_sum θ ψ,
      twistedDirichletEnergy_eq_dft_sum θ (fourierTrunc K ψ),
      twistedDirichletEnergy_eq_dft_sum θ (fourierResidual K ψ),
      ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [dft_fourierTrunc, dft_fourierResidual]
    by_cases hr : r ∈ K <;> simp [hr]

/-- Exact Majorana circulating-current splitting under Fourier coarse-graining:
`cyclicMadelungCurrent ψ = cyclicMadelungCurrent (fourierTrunc K ψ) + cyclicMadelungCurrent (fourierResidual K ψ)`. -/
theorem fourierTrunc_cyclicMadelungCurrent_split (K : Finset (ZMod M)) (ψ : ZMod M → ℂ) :
    cyclicMadelungCurrent ψ =
      cyclicMadelungCurrent (fourierTrunc K ψ) + cyclicMadelungCurrent (fourierResidual K ψ) := by
  have hq := (twistedDirichletEnergy_quarter_turn ψ).1
  have hqT := (twistedDirichletEnergy_quarter_turn (fourierTrunc K ψ)).1
  have hqR := (twistedDirichletEnergy_quarter_turn (fourierResidual K ψ)).1
  have hsp := fourierTrunc_energy_and_dirichlet_split ((M : ℝ) * Real.pi / 2) K ψ
  linarith

/-- Effective twisted floor restricted to retained coarse frequency set `K ⊆ ZMod M`. -/
def coarseTwistedFloor (M : ℕ) [NeZero M] (θ : ℝ) (K : Finset (ZMod M)) (hK : K.Nonempty) : ℝ :=
  K.inf' hK (twistedEigenvalue M θ)

/-- **Coarse twisted-floor Rayleigh inequality and tower monotonicity**:
1. On any retained frequency set `K`, `coarseTwistedFloor M θ K hK * totalMass (fourierTrunc K ψ) ≤ twistedDirichletEnergy M θ (fourierTrunc K ψ)`.
2. Along any nested tower `K₁ ⊆ K₂`, restricting modes monotonically RAISES the effective
   twisted floor: `twistedFloor M θ ≤ coarseTwistedFloor M θ K₂ hK₂ ≤ coarseTwistedFloor M θ K₁ hK₁`,
   and monotonically lowers resolved twisted Dirichlet energy while raising residual twisted
   dissipation. -/
theorem coarseTwistedFloor_tower_properties (θ : ℝ)
    {K₁ K₂ : Finset (ZMod M)} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hsub : K₁ ⊆ K₂) (ψ : ZMod M → ℂ) :
    (twistedFloor M θ ≤ coarseTwistedFloor M θ K₂ hK₂ ∧
      coarseTwistedFloor M θ K₂ hK₂ ≤ coarseTwistedFloor M θ K₁ hK₁) ∧
    (coarseTwistedFloor M θ K₁ hK₁ * totalMass (fourierTrunc K₁ ψ) ≤
      twistedDirichletEnergy M θ (fourierTrunc K₁ ψ)) ∧
    (twistedDirichletEnergy M θ (fourierTrunc K₁ ψ) ≤
      twistedDirichletEnergy M θ (fourierTrunc K₂ ψ) ∧
      twistedDirichletEnergy M θ (fourierResidual K₂ ψ) ≤
        twistedDirichletEnergy M θ (fourierResidual K₁ ψ)) := by
  have hM_nn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  have hfloor1 : twistedFloor M θ ≤ coarseTwistedFloor M θ K₂ hK₂ := by
    unfold twistedFloor coarseTwistedFloor
    exact Finset.le_inf' _ _ fun r _ => Finset.inf'_le _ (Finset.mem_univ r)
  have hfloor2 : coarseTwistedFloor M θ K₂ hK₂ ≤ coarseTwistedFloor M θ K₁ hK₁ := by
    unfold coarseTwistedFloor
    exact Finset.le_inf' _ _ fun r hr => Finset.inf'_le _ (hsub hr)
  have hray : coarseTwistedFloor M θ K₁ hK₁ * totalMass (fourierTrunc K₁ ψ) ≤
      twistedDirichletEnergy M θ (fourierTrunc K₁ ψ) := by
    rw [dft_parseval, twistedDirichletEnergy_eq_dft_sum, mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) hM_nn
    rw [dft_fourierTrunc]
    by_cases hr : r ∈ K₁
    · simp only [hr, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right
        (Finset.inf'_le (twistedEigenvalue M θ) hr) (sq_nonneg _)
    · simp [hr]
  have hmono : twistedDirichletEnergy M θ (fourierTrunc K₁ ψ) ≤
      twistedDirichletEnergy M θ (fourierTrunc K₂ ψ) := by
    rw [twistedDirichletEnergy_eq_dft_sum, twistedDirichletEnergy_eq_dft_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) hM_nn
    rw [dft_fourierTrunc, dft_fourierTrunc]
    by_cases h1 : r ∈ K₁
    · simp [h1, hsub h1]
    · by_cases h2 : r ∈ K₂
      · simp only [h1, h2, ↓reduceIte, norm_zero, sq, mul_zero]
        exact mul_nonneg (twistedEigenvalue_bounds θ r).1 (mul_self_nonneg _)
      · simp [h1, h2]
  have hsp1 := (fourierTrunc_energy_and_dirichlet_split θ K₁ ψ).2
  have hsp2 := (fourierTrunc_energy_and_dirichlet_split θ K₂ ψ).2
  exact ⟨⟨hfloor1, hfloor2⟩, hray, ⟨hmono, by linarith⟩⟩

/-- **Exact doubly-stochastic relaxation `(1 - α)²` contraction of twisted Dirichlet energy,
cyclic Majorana current, and residual dissipation defect on `ZMod M`**:
for any zero-mean wavefunction (`∑ k, ψ k = 0`) and relaxation strength `α ∈ [0, 1]`:
- `totalMass (R_α ψ) = (1 - α)² * totalMass ψ`,
- `twistedDirichletEnergy M θ (R_α ψ) = (1 - α)² * twistedDirichletEnergy M θ ψ`,
- `cyclicMadelungCurrent (R_α ψ) = (1 - α)² * cyclicMadelungCurrent ψ`,
- `coarseEnergyDefect (R_α) ψ = α * (2 - α) * totalMass ψ ≥ 0`,
with strict survival for `α < 1` and complete collapse to `0` at `α = 1`. -/
theorem relaxationKernel_zmod_twisted_and_current_exact (θ : ℝ) {α : ℝ}
    (_h0 : 0 ≤ α) (h1 : α ≤ 1) (ψ : ZMod M → ℂ) (hmean : ∑ k : ZMod M, ψ k = 0) :
    let ψα := dsApplyComplex (relaxationKernel (ZMod M) α) ψ
    totalMass ψα = (1 - α) ^ 2 * totalMass ψ ∧
    twistedDirichletEnergy M θ ψα = (1 - α) ^ 2 * twistedDirichletEnergy M θ ψ ∧
    cyclicMadelungCurrent ψα = (1 - α) ^ 2 * cyclicMadelungCurrent ψ ∧
    coarseEnergyDefect (relaxationKernel (ZMod M) α) ψ = α * (2 - α) * totalMass ψ := by
  intro ψα
  have hact : ∀ k : ZMod M, ψα k = ((1 - α : ℝ) : ℂ) * ψ k := by
    intro k
    dsimp only [ψα]
    rw [dsApplyComplex_relaxationKernel, hmean, mul_zero, add_zero]
  have hnn : 0 ≤ 1 - α := sub_nonneg.mpr h1
  have hmass : totalMass ψα = (1 - α) ^ 2 * totalMass ψ := by
    unfold totalMass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hact k, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hdir : twistedDirichletEnergy M θ ψα = (1 - α) ^ 2 * twistedDirichletEnergy M θ ψ := by
    unfold twistedDirichletEnergy twistedGrad
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hact (k + 1), hact k]
    have hfac : peierlsPhase M θ * (((1 - α : ℝ) : ℂ) * ψ (k + 1)) -
        ((1 - α : ℝ) : ℂ) * ψ k =
        ((1 - α : ℝ) : ℂ) * (peierlsPhase M θ * ψ (k + 1) - ψ k) := by ring
    rw [hfac, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hcurr : cyclicMadelungCurrent ψα = (1 - α) ^ 2 * cyclicMadelungCurrent ψ := by
    unfold cyclicMadelungCurrent edgeCurrent
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hact k, hact (k + 1)]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hdef : coarseEnergyDefect (relaxationKernel (ZMod M) α) ψ = α * (2 - α) * totalMass ψ := by
    unfold coarseEnergyDefect
    change totalMass ψ - totalMass ψα = _
    rw [hmass]
    ring
  exact ⟨hmass, hdir, hcurr, hdef⟩

/-- **Two-scale coarse-graining twisted-floor gap threshold** directly consuming
`Navier.Analysis.CutGap.two_scale_gap`:
under intra-cluster spectral floor `twistedFloor M θ`, coarse cluster gap `g_c`, and
inter-cluster leakage `ε`, the effective gap is `twoScaleTwistedGap M θ g_c ε = min (twistedFloor M θ - ε) g_c`.
It survives strictly iff `ε < twistedFloor M θ ∧ 0 < g_c` and collapses (`≤ 0`) at or above
the critical leakage threshold `ε_crit = twistedFloor M θ`. -/
def twoScaleTwistedGap (M : ℕ) [NeZero M] (θ g_c ε : ℝ) : ℝ :=
  min (twistedFloor M θ - ε) g_c

theorem twoScaleTwistedGap_survival_collapse (θ g_c ε : ℝ) :
    (0 < twoScaleTwistedGap M θ g_c ε ↔ ε < twistedFloor M θ ∧ 0 < g_c) ∧
    (twistedFloor M θ ≤ ε → twoScaleTwistedGap M θ g_c ε ≤ 0) ∧
    (∀ {E_intra E_inter V_intra V_coarse : ℝ},
      0 ≤ V_intra → 0 ≤ V_coarse →
      twistedFloor M θ * V_intra ≤ E_intra →
      g_c * V_coarse - ε * V_intra ≤ E_inter →
      twoScaleTwistedGap M θ g_c ε * (V_intra + V_coarse) ≤ E_intra + E_inter) := by
  unfold twoScaleTwistedGap
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_min_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  · intro hle
    exact (min_le_left _ _).trans (by linarith)
  · intro E_intra E_inter V_intra V_coarse hVi hVc hEintra hEinter
    exact two_scale_gap hVi hVc hEintra hEinter

end TwistedFloorFourier

/-! ## Section 4: Unified Coarse-Graining Majorana-Current Twisted-Floor Wedge -/

section UnifiedWedge

/-- **Unified Coarse-Graining Majorana-Current Twisted-Floor Wedge**:
simultaneously pins on arbitrary modulus `ZMod M` (`M ≥ 1`), twist `θ ∈ (0, π]`,
parity weights `|s k| ≤ 1`, retained Fourier mode tower `K₁ ⊆ K₂`, doubly-stochastic
relaxation `α ∈ [0, 1]`, seam permutation `σ : Equiv.Perm (Fin m)` with conductance quantum
`G₀ = eCharge² / planck`, and two-scale coarse gap `(g_c, ε)`:

1. **Majorana parity-charge & Landauer seam-current envelope**:
   `|majoranaParityCharge s ψ| ≤ totalMass ψ` and
   `|majoranaSeamCurrent σ eCharge planck left right| ≤ 2 * m * G₀ * |left - right|`.
2. **Twisted-floor spectral sandwich & survival**:
   `0 < twistedFloor M θ = 4 * sin²(θ / (2M)) ≤ twistedFloor M π`,
   `twistedFloor M θ * totalMass ψ ≤ twistedDirichletEnergy M θ ψ ≤ twistedCeiling M θ * totalMass ψ`.
3. **Exact twisted-floor–Majorana current duality & Bloch derivative**:
   `|cyclicMadelungCurrent ψ| ≤ (2 - twistedFloor M (M * π / 2)) * totalMass ψ` and
   `HasDerivAt (fun φ => twistedDirichletEnergy M φ ψ) (cyclicMadelungCurrent ψ / M) 0`.
4. **Fourier truncation tower monotonicity & splitting**:
   `twistedFloor M θ ≤ coarseTwistedFloor M θ K₂ hK₂ ≤ coarseTwistedFloor M θ K₁ hK₁`,
   `totalMass ψ = totalMass (fourierTrunc K₁ ψ) + totalMass (fourierResidual K₁ ψ)`,
   `twistedDirichletEnergy M θ (fourierResidual K₂ ψ) ≤ twistedDirichletEnergy M θ (fourierResidual K₁ ψ)`,
   `cyclicMadelungCurrent ψ = cyclicMadelungCurrent (fourierTrunc K₁ ψ) + cyclicMadelungCurrent (fourierResidual K₁ ψ)`.
5. **Doubly-stochastic coarse-graining contraction & residual dissipation**:
   `relaxationKernel (ZMod M) α ∈ doublyStochastic ℝ (ZMod M)`,
   `0 ≤ coarseEnergyDefect (relaxationKernel (ZMod M) α) ψ`,
   and for zero-mean `ψ`, exact `(1 - α)²` contraction of both `twistedDirichletEnergy` and
   `cyclicMadelungCurrent`.
6. **Two-scale leakage threshold**:
   `0 < twoScaleTwistedGap M θ g_c ε ↔ ε < twistedFloor M θ ∧ 0 < g_c`. -/
theorem unified_majorana_current_coarse_twisted_floor_wedge
    {M m : ℕ} [NeZero M] {θ α g_c ε eCharge planck left right : ℝ}
    (hθ_pos : 0 < θ) (hθ_pi : θ ≤ Real.pi)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (he : eCharge ≠ 0) (hh : 0 < planck)
    (σ : Equiv.Perm (Fin m))
    {s : ZMod M → ℝ} (hs : ∀ k, |s k| ≤ 1)
    {K₁ K₂ : Finset (ZMod M)} (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) (hsub : K₁ ⊆ K₂)
    (ψ : ZMod M → ℂ) :
    (|majoranaParityCharge s ψ| ≤ totalMass ψ ∧
      |majoranaSeamCurrent σ eCharge planck left right| ≤
        2 * (m : ℝ) * conductanceQuantum eCharge planck * |left - right|) ∧
    (0 < twistedFloor M θ ∧
      twistedFloor M θ = 4 * Real.sin (θ / (2 * (M : ℝ))) ^ 2 ∧
      twistedFloor M θ * totalMass ψ ≤ twistedDirichletEnergy M θ ψ ∧
      twistedDirichletEnergy M θ ψ ≤ twistedCeiling M θ * totalMass ψ) ∧
    (|cyclicMadelungCurrent ψ| ≤
        (2 - twistedFloor M ((M : ℝ) * Real.pi / 2)) * totalMass ψ ∧
      HasDerivAt (fun φ : ℝ => twistedDirichletEnergy M φ ψ)
        (cyclicMadelungCurrent ψ / (M : ℝ)) 0) ∧
    (twistedFloor M θ ≤ coarseTwistedFloor M θ K₂ hK₂ ∧
      coarseTwistedFloor M θ K₂ hK₂ ≤ coarseTwistedFloor M θ K₁ hK₁ ∧
      totalMass ψ = totalMass (fourierTrunc K₁ ψ) + totalMass (fourierResidual K₁ ψ) ∧
      twistedDirichletEnergy M θ (fourierResidual K₂ ψ) ≤
        twistedDirichletEnergy M θ (fourierResidual K₁ ψ) ∧
      cyclicMadelungCurrent ψ =
        cyclicMadelungCurrent (fourierTrunc K₁ ψ) +
          cyclicMadelungCurrent (fourierResidual K₁ ψ)) ∧
    (relaxationKernel (ZMod M) α ∈ doublyStochastic ℝ (ZMod M) ∧
      0 ≤ coarseEnergyDefect (relaxationKernel (ZMod M) α) ψ ∧
      ((∑ k : ZMod M, ψ k = 0) →
        twistedDirichletEnergy M θ (dsApplyComplex (relaxationKernel (ZMod M) α) ψ) =
          (1 - α) ^ 2 * twistedDirichletEnergy M θ ψ ∧
        cyclicMadelungCurrent (dsApplyComplex (relaxationKernel (ZMod M) α) ψ) =
          (1 - α) ^ 2 * cyclicMadelungCurrent ψ)) ∧
    (0 < twoScaleTwistedGap M θ g_c ε ↔ ε < twistedFloor M θ ∧ 0 < g_c) := by
  have hds := relaxationKernel_mem_doublyStochastic (ι := ZMod M) hα0 hα1
  have hsurv := twistedFloor_survival_and_pi_max (M := M) hθ_pos hθ_pi
  have hclosed := twistedFloor_eq_closed_form (M := M) hθ_pos.le hθ_pi
  have hray := twistedDirichletEnergy_two_sided (M := M) θ ψ
  have hdual := (cyclicMadelungCurrent_twistedFloor_duality (M := M)).1 ψ
  have hderiv := hasDerivAt_twistedDirichletEnergy_zero (M := M) ψ
  have hft := coarseTwistedFloor_tower_properties (M := M) θ hK₁ hK₂ hsub ψ
  have hsp := fourierTrunc_energy_and_dirichlet_split (M := M) θ K₁ ψ
  have hcurr_sp := fourierTrunc_cyclicMadelungCurrent_split (M := M) K₁ ψ
  have hts := (twoScaleTwistedGap_survival_collapse (M := M) θ g_c ε).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨abs_majoranaParityCharge_le hs ψ,
      (majoranaSeamCurrent_two_sided σ he hh left right).1.2⟩
  · exact ⟨hsurv.1, hclosed, hray.1, hray.2⟩
  · exact ⟨hdual, hderiv⟩
  · exact ⟨hft.1.1, hft.1.2, hsp.1, hft.2.2.2, hcurr_sp⟩
  · refine ⟨hds, coarseEnergyDefect_nonneg hds ψ, fun hmean => ?_⟩
    have hrel := relaxationKernel_zmod_twisted_and_current_exact (M := M) θ hα0 hα1 ψ hmean
    exact ⟨hrel.2.1, hrel.2.2.1⟩
  · exact hts

end UnifiedWedge

end Navier.Analysis.MajoranaCurrentCoarseWedge


