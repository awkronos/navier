import Navier.Analysis.ObstructionDissolutionBypass

/-!
# Consumer Verification for `ObstructionDissolutionBypass`

Exercises every public theorem of `Navier.Analysis.ObstructionDissolutionBypass` on
concrete witnesses (Beltrami alignment & damped projection, orthogonal helical mode
suppression at `p = 1/4` and balanced `p = 1/2`, unit-Frobenius Betchov extremal
`diag(1, 1, -2) / √6`, DeWitt extremal `diag(2, -1, -1) / √6`, Lions critical
hyperviscosity `α = 5/4` vs classical `α = 1`, and Taylor--Green spectral-gap lift
`k_min = 2`, `K = 10⁶`, `ν = 10⁻⁴`, `t = 10`) and emits `#check` and `#print axioms`
for every public theorem.
-/

set_option autoImplicit false

noncomputable section

open Matrix Finset
open scoped BigOperators Matrix

namespace Navier.Analysis.ObstructionDissolutionBypassConsumer

open Navier
open Navier.Analysis.CriticalMildSeries
open Navier.Analysis.ComplexLerayNorm
open Navier.Analysis.VorticityStretchingDeWitt
open Navier.Analysis.HodgeLeraySpectralPhaseTransition
open Navier.Analysis.SuperextremalFuzzSharpBounds
open Navier.Analysis.ObstructionDissolutionBypass

/-- Concrete Beltrami alignment, damped projection, and helical suppression witness:
1. `u = (1, 0, 0)`, `ω = 3 • u` has vanishing Lamb vector `u ×₃ ω = 0`;
2. Projecting orthogonal `ω = (0, 2, 0)` onto `u = (1, 0, 0)` at `β = 1` kills `u ×₃ ω_1 = 0`;
3. Helical polarization `p = 1/4` (`σ = -1/2`) attains exact Lamb suppression ratio
   `4 * (1/4) * (3/4) = 3/4 = 1 - (-1/2)²`, and no tighter `C = 7/10 < 3/4` holds. -/
theorem consumer_beltrami_and_helical_witness :
    let u0 : Space := ![1, 0, 0]
    let ω0 : Space := ![0, 2, 0]
    (u0 ⨯₃ ((3 : ℝ) • u0) = 0) ∧
    (u0 ⨯₃ beltramiDampedProject 1 u0 ω0 = 0) ∧
    (euclidSq (u0 ⨯₃ beltramiDampedProject (1 / 2) u0 ω0) = (1 / 4 : ℝ) * euclidSq (u0 ⨯₃ ω0)) ∧
    (∃ up un : Space,
      0 < euclidSq up + euclidSq un ∧
      euclidSq up / (euclidSq up + euclidSq un) = 1 / 4 ∧
      (7 / 10 : ℝ) < euclidSq ((up + un) ⨯₃ ((2 : ℝ) • (up - un))) /
        ((2 : ℝ) ^ 2 * (euclidSq up + euclidSq un) ^ 2)) := by
  intro u0 ω0
  have hu0 : 0 < euclidSq u0 := by
    simp [u0, euclidSq, dotProduct, Fin.sum_univ_three]
  have hbel := beltrami_pointwise_lamb_dissolution u0 ((3 : ℝ) • u0) 3 rfl
  have hproj := beltrami_projection_lamb_dissolution u0 ω0 hu0 (1 / 2)
  dsimp only at hproj
  rcases hproj with ⟨_, _, _, _, _, ⟨_, hsq⟩, hkill, _, _⟩
  have hhel := (helical_suppression_attained_and_failing_tighten
    (p := 1 / 4) (k := 2) (by norm_num) (by norm_num) (by norm_num)).2 (7 / 10) (by norm_num)
  refine ⟨hbel.1, hkill, ?_, hhel⟩
  have hcoeff : (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
  rwa [hcoeff] at hsq

/-- Concrete Betchov unit extremal `diag(1, 1, -2) / √6` and DeWitt extremal
`diag(2, -1, -1) / √6` strain-eigenframe dissolution witness:
certifies exact Betchov attainment `|det S_B| = 1 / (3 √6)`, negative contracting
stretching along `(0, 0, 1)`, and nonpositive stretching after orthogonalizing
`ω = (3, 4, 5)` against the maximal stretching eigenvector `e₀` of `S_D`. -/
theorem consumer_betchov_and_eigenframe_dissolution :
    |Matrix.det betchovUnitExtremalStrain| =
      (1 / (3 * Real.sqrt 6)) * (Real.sqrt (frobSq betchovUnitExtremalStrain)) ^ 3 ∧
    (![(0 : ℝ), 0, 1] : Space) ⬝ᵥ betchovUnitExtremalStrain.mulVec ![(0 : ℝ), 0, 1] < 0 ∧
    (![(0 : ℝ), 4, 5] : Space) ⬝ᵥ dewittUnitExtremalStrain.mulVec ![(0 : ℝ), 4, 5] ≤ 0 ∧
    strainEigenframeSuppress betchovUnitExtremalStrain
      betchov_unit_extremal_and_contracting_dissolution.1.1 0 ![(3 : ℝ), 4, 5] ⬝ᵥ
      betchovUnitExtremalStrain.mulVec
        (strainEigenframeSuppress betchovUnitExtremalStrain
          betchov_unit_extremal_and_contracting_dissolution.1.1 0 ![(3 : ℝ), 4, 5]) ≤ 0 := by
  have hbet := betchov_unit_extremal_and_contracting_dissolution
  dsimp only at hbet
  rcases hbet with ⟨⟨hbet_sym, _, _, _, hbet_det⟩, _, _, hbet_strict⟩
  have hdew := dewitt_extremal_orthogonalization_dissolution ![(3 : ℝ), 4, 5]
  dsimp only at hdew
  rcases hdew with ⟨_, _, _, _, _, hdew_np⟩
  have hdew_np' :
      (![(0 : ℝ), 4, 5] : Space) ⬝ᵥ dewittUnitExtremalStrain.mulVec ![(0 : ℝ), 4, 5] ≤ 0 := by
    simpa using hdew_np
  rcases strain_eigenframe_orthogonalization_dissolution
    betchovUnitExtremalStrain hbet_sym ![(3 : ℝ), 4, 5] (η := 0) le_rfl (by norm_num) with
    ⟨_, _, _, _, ⟨_, hstr_zero, _⟩⟩
  exact ⟨hbet_det, hbet_strict 1 one_ne_zero, hdew_np', hstr_zero⟩

/-- Concrete Lions critical hyperviscosity (`α = 5/4`) and Taylor--Green phonon-plucking
spectral-gap (`k_min = 2`, `K = 10⁶`, `ν = 10⁻⁴`, `t = 10`) consumer instantiation:
exercises the unified crown theorem and verifies exact spectral-gap lift `4 √2 > 5.65`,
subcritical obstruction at classical `α = 1 < 5/4`, and global exponential decay envelope. -/
theorem consumer_lions_hyperviscous_spectral_gap_crown :
    let k_min : ℕ := 2
    let K : ℕ := 10 ^ 6
    let ν : ℝ := (1 : ℝ) / (10 : ℝ) ^ 4
    let α : ℝ := 5 / 4
    let t : ℝ := 10
    let S : Finset LatticeMode := {shellMode k_min, shellMode K}
    let uSol : LatticeMode → ComplexE3 := fun _ => complexE3Basis 1
    (hyperviscousEigenvalue α (shellMode k_min) = 4 * Real.sqrt 2 ∧
     (565 / 100 : ℝ) < 4 * Real.sqrt 2) ∧
    (∃ k : ℝ, 1 < k ∧ ν * k ^ (2 * (1 : ℝ)) < 1 * k ^ (5 / 2 : ℝ)) ∧
    (ν * (k_min : ℝ) ^ (2 * α) * fourierEnergy S uSol ≤
       hyperviscousDissipation ν α S uSol ∧
     hyperviscousDissipation ν α S uSol ≤
       ν * (K : ℝ) ^ (2 * α) * fourierEnergy S uSol) ∧
    (ν * torus2PiEnstrophy S uSol ≤ hyperviscousDissipation ν α S uSol) ∧
    (fourierEnergy S uSol * Real.exp (-2 * ν * (K : ℝ) ^ (2 * α) * t) ≤
       fourierEnergy S (hyperviscousHeatEvolve ν α t uSol) ∧
     fourierEnergy S (hyperviscousHeatEvolve ν α t uSol) ≤
       fourierEnergy S uSol * Real.exp (-2 * ν * (k_min : ℝ) ^ (2 * α) * t)) := by
  intro k_min K ν α t S uSol
  have hkmin : 1 ≤ k_min := by decide
  have hleK : k_min ≤ K := by
    dsimp [k_min, K]
    norm_num
  have hsq_le : k_min ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hleK 2
  have hS : ∀ k ∈ S, k_min ^ 2 ≤ modeNormSq k ∧ modeNormSq k ≤ K ^ 2 := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk2
    · rw [modeNormSq_shellMode]; exact ⟨le_rfl, hsq_le⟩
    · rw [Finset.mem_singleton.mp hk2, modeNormSq_shellMode]; exact ⟨hsq_le, le_rfl⟩
  have hu : 0 < euclidSq ![(1 : ℝ), 0, 0] := by
    simp [euclidSq, dotProduct, Fin.sum_univ_three]
  rcases obstruction_dissolution_bypass_crown
    ![(1 : ℝ), 0, 0] ![(0 : ℝ), 1, 0] hu
    betchovUnitExtremalStrain betchov_unit_extremal_and_contracting_dissolution.1.1
    (η := 0) le_rfl (by norm_num)
    (ν := ν) (α := α) (t := t) (by dsimp [ν]; positivity) (by dsimp [α]; norm_num)
    (by dsimp [t]; norm_num) hkmin hleK S uSol hS with
    ⟨_, _, ⟨_, hfail, hD, hZ, henv, _⟩⟩
  rcases taylor_green_phonon_plucking_spectral_gap_lift with ⟨_, ⟨hsh2, _, hlo, _⟩⟩
  exact ⟨⟨hsh2, hlo⟩, hfail 1 (by norm_num), hD, hZ, henv⟩

/-! ### Type Checks (`#check`) -/

#check @lagrange_cross_identity
#check @beltrami_pointwise_lamb_dissolution
#check @beltrami_field_lamb_dissolution
#check @beltrami_projection_lamb_dissolution
#check @helical_mode_stretching_suppression_two_sided
#check @helical_suppression_attained_and_failing_tighten
#check @betchov_unit_extremal_and_contracting_dissolution
#check @symm_spectral_quadratic_form
#check @traceless_strain_has_contracting_and_stretching_eig
#check @strain_nonpos_eigenvector_dissolves_stretching
#check @strain_eigenframe_orthogonalization_dissolution
#check @dewitt_extremal_orthogonalization_dissolution
#check @hyperviscousEigenvalue_eq_norm_rpow
#check @hyperviscousEigenvalue_one
#check @norm_sq_hyperviscousHeatEvolve
#check @hyperviscous_dominates_classical_pointwise
#check @lions_critical_threshold_five_fourths_dissolution
#check @hyperviscousHeat_energy_hasDerivAt
#check @hyperviscousEigenvalue_shellMode
#check @hyperviscous_spectral_gap_two_sided_decay
#check @taylor_green_phonon_plucking_spectral_gap_lift
#check @obstruction_dissolution_bypass_crown
#check @consumer_beltrami_and_helical_witness
#check @consumer_betchov_and_eigenframe_dissolution
#check @consumer_lions_hyperviscous_spectral_gap_crown

/-! ### Axiom Audit (`#print axioms`) -/

#print axioms lagrange_cross_identity
#print axioms beltrami_pointwise_lamb_dissolution
#print axioms beltrami_field_lamb_dissolution
#print axioms beltrami_projection_lamb_dissolution
#print axioms helical_mode_stretching_suppression_two_sided
#print axioms helical_suppression_attained_and_failing_tighten
#print axioms betchov_unit_extremal_and_contracting_dissolution
#print axioms symm_spectral_quadratic_form
#print axioms traceless_strain_has_contracting_and_stretching_eig
#print axioms strain_nonpos_eigenvector_dissolves_stretching
#print axioms strain_eigenframe_orthogonalization_dissolution
#print axioms dewitt_extremal_orthogonalization_dissolution
#print axioms hyperviscousEigenvalue_eq_norm_rpow
#print axioms hyperviscousEigenvalue_one
#print axioms norm_sq_hyperviscousHeatEvolve
#print axioms hyperviscous_dominates_classical_pointwise
#print axioms lions_critical_threshold_five_fourths_dissolution
#print axioms hyperviscousHeat_energy_hasDerivAt
#print axioms hyperviscousEigenvalue_shellMode
#print axioms hyperviscous_spectral_gap_two_sided_decay
#print axioms taylor_green_phonon_plucking_spectral_gap_lift
#print axioms obstruction_dissolution_bypass_crown
#print axioms consumer_beltrami_and_helical_witness
#print axioms consumer_betchov_and_eigenframe_dissolution
#print axioms consumer_lions_hyperviscous_spectral_gap_crown

end Navier.Analysis.ObstructionDissolutionBypassConsumer
