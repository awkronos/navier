import Navier.Analysis.ConfinementTwistedFloorHorizonAllDims

/-!
# Downstream Consumer: Cross-Dimensional Confinement, Twisted Floor, and Black-Hole Horizon

Concrete firing witnesses, explicit `#check @...` signatures, and raw `#print axioms`
verifying `Navier.Analysis.ConfinementTwistedFloorHorizonAllDims` across `D = 4`, `D = 5`,
and `D = 10` (Tangherlini, multi-charge RN-Tangherlini, multi-plane Myers--Perry),
transverse-momentum Regge confinement, `TwistedStarStrain` + `UnifiedDimCriticalityBridge`
optimal `√((d - 1)/d)` strain coupling, Majorana twisted-floor survival at `T_H = 0`,
`SpinorMadelungYangMillsBridge` core lift, and twisted Stokes-Laplacian dissipation on `𝕋_L³`.
-/

set_option autoImplicit false

noncomputable section

namespace Navier.Analysis.ConfinementTwistedFloorHorizonAllDimsConsumer

open Navier
open Navier.Analysis.ConfinementTwistedFloorHorizonAllDims
open Navier.Analysis.SpinorMadelungYangMillsBridge
open Navier.Analysis.MadelungDecoderCurlObstruction
open Navier.Analysis.Vorticity
open Navier.Analysis.TwistedStarStrain
open Navier.Analysis.UnifiedDimCriticalityBridge
open Navier.Analysis.HodgeLeraySpectralPhaseTransition
open Navier.Analysis.ComplexLerayNorm
open Navier.Analysis.CriticalMildSeries

/-- Concrete 4D Schwarzschild & extremal RN witness (`D = 4`, `M = 1`, `L = 1`, `θ = 1/2`):
neutral `T_H = 1 / (8 π)`, extremal `T_H = 0`, Majorana twisted-floor survival
`totalHorizonGapD = π > 0`, and untwisted extremal collapse `= 0`. -/
theorem certified_4d_extremal_majorana_witness :
    hawkingTempD 4 1 (0 : Fin 1 → ℝ) (0 : Fin 2 → ℝ) = 1 / (8 * Real.pi) ∧
    hawkingTempD 4 1 (0 : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) = 0 ∧
    totalHorizonGapD 4 1 (0 : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) 1 (1 / 2) = Real.pi ∧
    0 < totalHorizonGapD 4 1 (0 : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) 1 (1 / 2) ∧
    totalHorizonGapD 4 1 (0 : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) 1 0 = 0 := by
  have hsub0 : multiAsq (0 : Fin 1 → ℝ) + multiQsq (0 : Fin 2 → ℝ) ≤ (1 : ℝ) ^ 2 := by
    simp [multiAsq_zero, multiQsq_zero]
  have hsubE : multiAsq (0 : Fin 1 → ℝ) + multiQsq (![1] : Fin 1 → ℝ) = (1 : ℝ) ^ 2 := by
    simp [multiAsq_zero, multiQsq, Fin.sum_univ_one]
  have hT0 := hawkingTempD_two_sided (by decide : 4 ≤ 4) zero_lt_one
    (0 : Fin 1 → ℝ) (0 : Fin 2 → ℝ) hsub0
  have hS := twisted_floor_survives_extremal_horizon_all_dims (by decide : 4 ≤ 4)
    zero_lt_one zero_lt_one (0 : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) (le_of_eq hsubE)
    (theta := (1 / 2 : ℝ))
  have h4 := neutralHawkingTempD_four zero_lt_one
  have hT_neut : hawkingTempD 4 1 (0 : Fin 1 → ℝ) (0 : Fin 2 → ℝ) = 1 / (8 * Real.pi) := by
    rw [hT0.2.2.1, h4]; ring
  have htf : twistedFloor 1 (1 / 2) = Real.pi := by
    rw [twistedFloor_majorana_half, div_one]
  refine ⟨hT_neut, hT0.2.2.2, ?_, ?_, hS.2.2.2.2.2 hsubE⟩
  · rw [(hS.2.1 hsubE).2.1, htf]
  · rw [(hS.2.1 hsubE).2.1, htf]; exact Real.pi_pos

/-- Concrete 5D two-spin Myers--Perry & 10D four-spin Myers--Perry witness verifying
both endpoints (single-plane lower floor and equal-spin AM-GM ceiling) plus superextremal
no-horizon obstruction (`M = 1, a = ![1, 1]`). -/
theorem certified_5d_10d_myersPerry_and_superextremal_witness :
    let a5_single : Fin (spinPlaneRank 5) → ℝ := fun j => if j.val = 0 then 2 else 0
    let a5_equal : Fin (spinPlaneRank 5) → ℝ := fun _ => 1
    let a10_equal : Fin (spinPlaneRank 10) → ℝ := fun _ => 1
    myersPerryLHS 5 a5_single 2 = (2 : ℝ) ^ 4 + (2 : ℝ) ^ 2 * multiAsq a5_single ∧
    myersPerryLHS 5 a5_equal 2 =
      (2 : ℝ) ^ (5 - 2 * spinPlaneRank 5 - 1) *
        ((2 : ℝ) ^ 2 + multiAsq a5_equal / (spinPlaneRank 5 : ℝ)) ^ (spinPlaneRank 5) ∧
    myersPerryLHS 10 a10_equal 2 =
      (2 : ℝ) ^ (10 - 2 * spinPlaneRank 10 - 1) *
        ((2 : ℝ) ^ 2 + multiAsq a10_equal / (spinPlaneRank 10 : ℝ)) ^ (spinPlaneRank 10) ∧
    (∀ x : ℝ, 0 < x ^ 2 - 2 * 1 * x + (multiAsq (![1, 1] : Fin 2 → ℝ) + multiQsq (0 : Fin 1 → ℝ))) := by
  have h5s := (myersPerry_two_sided_all_dims (by decide : 4 ≤ 5) (0 : Fin (spinPlaneRank 5) → ℝ)
    (by norm_num : (0 : ℝ) < 2)).2.2.1 2
  have h5e := (myersPerry_two_sided_all_dims (by decide : 4 ≤ 5) (0 : Fin (spinPlaneRank 5) → ℝ)
    (by norm_num : (0 : ℝ) < 2)).2.2.2.1 1
  have h10e := (myersPerry_two_sided_all_dims (by decide : 4 ≤ 10) (0 : Fin (spinPlaneRank 10) → ℝ)
    (by norm_num : (0 : ℝ) < 2)).2.2.2.1 1
  have hsuper : (1 : ℝ) ^ 2 < multiAsq (![1, 1] : Fin 2 → ℝ) + multiQsq (0 : Fin 1 → ℝ) := by
    simp [multiAsq, multiQsq_zero, Fin.sum_univ_two]
    norm_num
  exact ⟨h5s, h5e, h10e, superextremal_no_horizon_obstruction (![1, 1] : Fin 2 → ℝ) (0 : Fin 1 → ℝ) hsuper⟩

/-- Concrete 3D transverse-momentum Regge confinement, `TwistedStarStrain` skew
cancellation, optimal `√(2/3)` stretching attainment, Majorana spinor Madelung core lift,
and twisted-floor Stokes zero-mode dissipation witness. -/
theorem certified_confinement_madelung_twisted_stokes_witness :
    let theta3 : Fin 3 → ℝ := fun _ => (1 / 2 : ℝ)
    let u0 : LatticeMode → ComplexE3 := fun _ => complexE3Basis ⟨0, by decide⟩
    -- 1. Confinement Regge + BH-string threshold at σ = 1/(2π)
    (reggeCeiling (1 / (2 * Real.pi)) 2 = 4) ∧
    -- 2. Optimal 3D traceless strain attainment (c_3 = √(2/3))
    (extremalVecD 3 ⬝ᵥ (extremalStrainD 3).mulVec (extremalVecD 3) =
      Real.sqrt (((3 : ℝ) - 1) / (3 : ℝ)) *
        Real.sqrt (frobSqD (extremalStrainD 3)) * pPerpSq (extremalVecD 3)) ∧
    -- 3. Majorana spinor core lift at λ = twistedFloor 1 (1/2) = π
    (staticCurl (spinorFieldLam (twistedFloor 1 (1 / 2))) 0 2 =
      spinorCurvatureAtOrigin (twistedFloor 1 (1 / 2)) ∧
     spinorKineticDensity (twistedFloor 1 (1 / 2))
       ![1 / Real.sqrt (twistedFloor 1 (1 / 2)), 0, 0] = Real.pi / 4) ∧
    -- 4. Twisted Stokes zero-mode gap (3 π² > 0) vs untwisted zero-mode collapse (0)
    (twistedFourierDissipation 1 theta3 {zeroLatticeMode} u0 = 3 * Real.pi ^ 2 ∧
     0 < twistedFourierDissipation 1 theta3 {zeroLatticeMode} u0 ∧
     twistedFourierDissipation 1 0 {zeroLatticeMode} u0 = 0) := by
  intro theta3 u0
  have hreg : reggeCeiling (1 / (2 * Real.pi)) 2 = 4 := by
    unfold reggeCeiling
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  have hstr := (transverse_strain_confinement_two_sided (by decide : 2 ≤ 3)
    zero_lt_one (0 : Matrix (Fin 3) (Fin 3) ℝ) (by simp) (0 : Fin 3 → ℝ)).2.2.1
  simp only [one_mul] at hstr
  have hlift := twisted_floor_spinor_core_lift zero_lt_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hkin : spinorKineticDensity (twistedFloor 1 (1 / 2))
      ![1 / Real.sqrt (twistedFloor 1 (1 / 2)), 0, 0] = Real.pi / 4 := by
    have h := hlift.2.2.2.2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
    linarith
  have hθ3 : ∀ j : Fin 3, |theta3 j| ≤ 1 / 2 := fun _ => by
    dsimp [theta3]; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hstokes := twisted_stokes_dissipation_heat_two_sided zero_lt_one zero_le_one zero_le_one
    theta3 hθ3 1 {zeroLatticeMode}
    (by intro k hk; simp only [Finset.mem_singleton] at hk; subst hk; simp [zeroLatticeMode]) u0
  have hfloor3 : stackedTwistedFloorSq (fun _ : Fin 3 => (1 : ℝ)) theta3 = 3 * Real.pi ^ 2 := by
    unfold stackedTwistedFloorSq
    rw [Fin.sum_univ_three]
    simp only [theta3, twistedFloor_majorana_half, div_one]
    ring
  have hdiss_eq : twistedFourierDissipation 1 theta3 {zeroLatticeMode} u0 = 3 * Real.pi ^ 2 := by
    rw [hstokes.2.2.2.1.2.1, hfloor3]
  refine ⟨hreg, hstr, ⟨hlift.2.1.2.2.2.2.1, hkin⟩,
    ⟨hdiss_eq, by rw [hdiss_eq]; positivity, hstokes.2.2.2.1.2.2⟩⟩

/-- Concrete firing of the apex crown theorem `confinement_twisted_floor_horizon_all_dims_crown`
in `D = 5` spacetime dimensions, `d_tr = 3` transverse dimensions, `N_q = 2` U(1) charges,
string tension `σ = 1`, cavity length `L = 1`, and Majorana half-twist `θ = 1/2`. -/
theorem certified_crown_5d_firing :
    let a : Fin (spinPlaneRank 5) → ℝ := ![1 / 2, 1 / 2]
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let p_perp : Fin 3 → ℝ := ![1 / 2, 0, 0]
    (0 < tangherliniExp 5 ∧ 0 < nWeyl 5 ∧ 0 < nGraviton 5 ∧ 1 ≤ spinPlaneRank 5) ∧
    (0 ≤ hawkingTempD 5 2 a q ∧ hawkingTempD 5 2 a q ≤ neutralHawkingTempD 5 2) ∧
    (twistedFloor 1 (1 / 2) ≤ totalHorizonGapD 5 2 a q 1 (1 / 2) ∧
     totalHorizonGapD 5 2 a q 1 (1 / 2) ≤ neutralHawkingTempD 5 2 + twistedFloor 1 (1 / 2)) ∧
    (staticCurl (spinorFieldLam (twistedFloor 1 (1 / 2))) 0 2 =
       spinorCurvatureAtOrigin (twistedFloor 1 (1 / 2))) := by
  intro a q p_perp
  have hsub : multiAsq a + multiQsq q ≤ (2 : ℝ) ^ 2 := by
    unfold multiAsq multiQsq
    change (∑ j : Fin 2, (a j) ^ 2) + (∑ j : Fin 2, (q j) ^ 2) ≤ (2 : ℝ) ^ 2
    simp [a, q, Fin.sum_univ_two]
    norm_num
  have hregge : 2 * Real.pi * (1 : ℝ) * |(0 : ℝ)| + pPerpSq p_perp ≤ (2 : ℝ) ^ 2 := by
    simp [p_perp, pPerpSq, euclidSqD, Fin.sum_univ_three]
    norm_num
  have hcrown := confinement_twisted_floor_horizon_all_dims_crown
    (by decide : 4 ≤ 5) (by decide : 2 ≤ 3)
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2)
    zero_lt_one zero_lt_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
    a q hsub p_perp 0 hregge (0 : Matrix (Fin 3) (Fin 3) ℝ) (by simp)
  exact ⟨hcrown.1, hcrown.2.1.2.1, hcrown.2.2.2.1, hcrown.2.2.2.2.2.2.1⟩

end Navier.Analysis.ConfinementTwistedFloorHorizonAllDimsConsumer

#check @Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.dim_criticality_horizon_bridge
#check @Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.horizonPowerPlus_two_sided
#check @Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.horizonRadius_entropy_two_sided
#check @Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.hawkingTempD_two_sided
#check @Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.myersPerry_two_sided_all_dims
#check @Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.confDispersion_two_sided
#check @Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.regge_envelope_transverse_and_bh_correspondence
#check @Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.twistedStarStrain_energy_coupling_bridge
#check @Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.transverse_strain_confinement_two_sided
#check @Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.twisted_floor_survives_extremal_horizon_all_dims
#check @Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.spinor_madelung_quantum_pressure_two_sided
#check @Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.twisted_floor_spinor_core_lift
#check @Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.twisted_stokes_dissipation_heat_two_sided
#check @Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.confinement_twisted_floor_horizon_all_dims_crown

#print axioms Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.dim_criticality_horizon_bridge
#print axioms Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.horizonRadius_entropy_two_sided
#print axioms Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.hawkingTempD_two_sided
#print axioms Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.myersPerry_two_sided_all_dims
#print axioms Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.regge_envelope_transverse_and_bh_correspondence
#print axioms Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.transverse_strain_confinement_two_sided
#print axioms Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.twisted_floor_survives_extremal_horizon_all_dims
#print axioms Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.spinor_madelung_quantum_pressure_two_sided
#print axioms Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.twisted_floor_spinor_core_lift
#print axioms Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.twisted_stokes_dissipation_heat_two_sided
#print axioms Navier.Analysis.ConfinementTwistedFloorHorizonAllDims.confinement_twisted_floor_horizon_all_dims_crown
#print axioms Navier.Analysis.ConfinementTwistedFloorHorizonAllDimsConsumer.certified_4d_extremal_majorana_witness
#print axioms Navier.Analysis.ConfinementTwistedFloorHorizonAllDimsConsumer.certified_5d_10d_myersPerry_and_superextremal_witness
#print axioms Navier.Analysis.ConfinementTwistedFloorHorizonAllDimsConsumer.certified_confinement_madelung_twisted_stokes_witness
#print axioms Navier.Analysis.ConfinementTwistedFloorHorizonAllDimsConsumer.certified_crown_5d_firing
