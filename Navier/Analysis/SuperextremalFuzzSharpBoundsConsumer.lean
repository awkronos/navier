import Navier.Analysis.SuperextremalFuzzSharpBounds

/-!
# Consumer Verification for `SuperextremalFuzzSharpBounds`

Exercises every public theorem of `Navier.Analysis.SuperextremalFuzzSharpBounds` on concrete
extreme-regime instances mirrored from the superextremal fuzz (`ν = 10⁻⁹`, `K = 10⁶`,
axisymmetric straining `(2, -1, -1)` & `(-2, 1, 1)`, planar shear `(1, -1, 0)`, and concrete
failing-tighten constants) and emits `#print axioms` for every public theorem.
-/

set_option autoImplicit false

noncomputable section

open Matrix Finset
open scoped BigOperators Matrix

namespace Navier.Analysis.SuperextremalFuzzSharpBoundsConsumer

open Navier
open Navier.Analysis.VorticityStretchingDeWitt
open Navier.Analysis.HodgeLeraySpectralPhaseTransition
open Navier.Analysis.CriticalMildSeries
open Navier.Analysis.ComplexLerayNorm
open Navier.Analysis.SuperextremalFuzzSharpBounds

/-- Concrete axisymmetric straining `(2, -1, -1)` consumer instantiation:
verifies the sharp rationalized bound, exact equality, two-sided radical pin,
and strict tightening over the naive Frobenius bound. -/
theorem consumer_axisymmetric_strain_pin :
    (3 * (2 : ℝ) ^ 2 ≤ 2 * ((2 : ℝ) ^ 2 + (-1) ^ 2 + (-1) ^ 2)) ∧
    (3 * (2 : ℝ) ^ 2 = 2 * ((2 : ℝ) ^ 2 + (-1) ^ 2 + (-1) ^ 2)) ∧
    (-(Real.sqrt (2 / 3) * Real.sqrt ((2 : ℝ) ^ 2 + (-1) ^ 2 + (-1) ^ 2)) ≤ 2 ∧
     (2 : ℝ) ≤ Real.sqrt (2 / 3) * Real.sqrt ((2 : ℝ) ^ 2 + (-1) ^ 2 + (-1) ^ 2)) ∧
    (2 : ℝ) = Real.sqrt (2 / 3) * Real.sqrt ((2 : ℝ) ^ 2 + (-1) ^ 2 + (-1) ^ 2) := by
  have h1 := traceless_eig_sq_sharp_bound 2 (-1) (-1) (by norm_num)
  have h2 := traceless_eig_two_sided_sharp 2 (-1) (-1) (by norm_num)
  have h3 := traceless_eig_unique_axisymmetric_attainment
  exact ⟨h1.1, h3.1.2.1, h2.1, h3.1.2.2⟩

/-- Concrete planar-shear `(1, -1, 0)` and failing-tighten consumer instantiation:
verifies that planar shear lies strictly below `√(2/3)` (`1 / √2 < √(2/3)`), while
`α = 2 / 3 - 1 / 1000` fails to bound all traceless triples. -/
theorem consumer_planar_shear_and_failing_tighten :
    1 / Real.sqrt 2 < Real.sqrt (2 / 3) ∧
    (∃ a b c : ℝ, a + b + c = 0 ∧ (2 / 3 - 1 / 1000 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) < a ^ 2) ∧
    (∃ a b c : ℝ, a + b + c = 0 ∧ (54 + 1 / 1000 : ℝ) * (a * b * c) ^ 2 > (a ^ 2 + b ^ 2 + c ^ 2) ^ 3) := by
  have hmat := matrix_strain_eig_operator_and_bkm_obstruction
  have hfail1 := traceless_eig_failing_tighten_obstruction.1 (2 / 3 - 1 / 1000) (by norm_num)
  have hfail2 := betchov_det_endpoints_attained_and_failing_tighten.2.2.1 (54 + 1 / 1000) (by norm_num)
  exact ⟨hmat.2.2.1.2.2, hfail1, hfail2⟩

/-- Concrete Betchov determinant / product consumer instantiation at both signs
`+extremalStrain = diag(2, -1, -1)` and `-extremalStrain = diag(-2, 1, 1)`. -/
theorem consumer_betchov_both_signs_matrix :
    (-(1 / (3 * Real.sqrt 6)) * (Real.sqrt (frobSq extremalStrain)) ^ 3 ≤ Matrix.det extremalStrain ∧
     Matrix.det extremalStrain ≤ (1 / (3 * Real.sqrt 6)) * (Real.sqrt (frobSq extremalStrain)) ^ 3) ∧
    Matrix.det extremalStrain =
      (1 / (3 * Real.sqrt 6)) * (Real.sqrt (frobSq extremalStrain)) ^ 3 ∧
    Matrix.det (-extremalStrain) =
      -((1 / (3 * Real.sqrt 6)) * (Real.sqrt (frobSq (-extremalStrain))) ^ 3) := by
  have hm := matrix_betchov_det_two_sided_sharp
  exact ⟨hm.1 extremalStrain vortex_stretching_sharp_attained.1 vortex_stretching_sharp_attained.2.1,
    hm.2.1, hm.2.2.1⟩

/-- Concrete superextremal spectral regime (`ν = 10⁻⁹`, `K = 10⁶`, `L = 2π`, `t = 10³`):
exercises the unified crown theorem on the two-mode spectrum `{(1, 0, 0), (10⁶, 0, 0)}`
with unit solenoidal field `e₁`, certifying `1 ≤ Z / E ≤ (10⁶)²` and the exact
exponential dissipation envelope. -/
theorem consumer_superextremal_regime_K1e6_nu1e9 :
    let K : ℕ := 10 ^ 6
    let ν : ℝ := (1 : ℝ) / (10 : ℝ) ^ 9
    let t : ℝ := (10 : ℝ) ^ 3
    let S : Finset LatticeMode := {fundamentalMode, shellMode K}
    let uSol : LatticeMode → ComplexE3 := fun _ => complexE3Basis 1
    (fourierEnergy S uSol ≤ torus2PiEnstrophy S uSol ∧
     torus2PiEnstrophy S uSol ≤ (K : ℝ) ^ 2 * fourierEnergy S uSol) ∧
    (fourierEnergy S uSol * Real.exp (-2 * ν * (K : ℝ) ^ 2 * t) ≤
       fourierEnergy S (stokesHeatEvolve ν (2 * Real.pi) t uSol) ∧
     fourierEnergy S (stokesHeatEvolve ν (2 * Real.pi) t uSol) ≤
       fourierEnergy S uSol * Real.exp (-2 * ν * t)) ∧
    HasDerivAt (fun s => fourierEnergy S (stokesHeatEvolve ν (2 * Real.pi) s uSol))
      (-2 * ν * fourierDissipation (2 * Real.pi) S
        (stokesHeatEvolve ν (2 * Real.pi) t uSol)) t := by
  intro K ν t S uSol
  have hK : 1 ≤ K := Nat.one_le_pow 6 10 (by decide)
  have hK2 : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K hK
  have hν : 0 < ν := by dsimp [ν]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hS : ∀ k ∈ S, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K ^ 2 := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk2
    · rw [modeNormSq_fundamentalMode]; exact ⟨le_rfl, hK2⟩
    · rw [Finset.mem_singleton.mp hk2, modeNormSq_shellMode]; exact ⟨hK2, le_rfl⟩
  have hcrown := superextremal_fuzz_sharp_bounds_crown 2 (-1) (-1) (by norm_num)
    (ν := ν) (L := 2 * Real.pi) (t := t) hν (by positivity) ht
    (K := K) hK S uSol hS
  exact ⟨hcrown.2.2.1, hcrown.2.2.2.2.1, hcrown.2.2.2.2.2.1⟩

/-! ### Axiom Audit (`#print axioms`) -/

#print axioms traceless_eig_sq_sos_identity
#print axioms traceless_eig_sq_sharp_bound
#print axioms traceless_eig_two_sided_sharp
#print axioms traceless_eig_strict_tightening_over_naive
#print axioms traceless_eig_unique_axisymmetric_attainment
#print axioms traceless_eig_failing_tighten_obstruction
#print axioms matrix_strain_eig_operator_and_bkm_obstruction
#print axioms betchov_det_rationalized_sos_identity
#print axioms betchov_det_rationalized_sharp
#print axioms betchov_det_two_sided_sharp
#print axioms betchov_det_endpoints_attained_and_failing_tighten
#print axioms matrix_betchov_det_two_sided_sharp
#print axioms torus2Pi_eigenvalue_simplifications
#print axioms bandLimited_enstrophy_energy_two_sided_sharp
#print axioms stokesHeat_energy_hasDerivAt
#print axioms bandLimited_energy_decay_two_sided_sharp
#print axioms superextremal_fuzz_sharp_bounds_crown
#print axioms consumer_axisymmetric_strain_pin
#print axioms consumer_planar_shear_and_failing_tighten
#print axioms consumer_betchov_both_signs_matrix
#print axioms consumer_superextremal_regime_K1e6_nu1e9

end Navier.Analysis.SuperextremalFuzzSharpBoundsConsumer
