import Navier.Analysis.MajoranaCurrentCoarseWedge

/-!
# Concrete Consumer & Axiom Audit for `MajoranaCurrentCoarseWedge`

Exercises the theorems of `Navier.Analysis.MajoranaCurrentCoarseWedge` on concrete finite
Majorana rings (`ZMod 4`, `ZMod 3`, `ZMod 2`), explicit parity-charge and Landauer–Majorana
contact configurations, nested Fourier mode-truncation towers, doubly-stochastic relaxation
channels, and two-scale coarse-graining leakage thresholds, followed by `#check` and
`#print axioms` audits confirming strict kernel soundness (`<= {propext, Classical.choice, Quot.sound}`).
-/

set_option autoImplicit false

noncomputable section

open Navier.Analysis.MajoranaCurrentCoarseWedge
open Navier.Analysis.HodgeMadelungPrimeArityBoundary

namespace Navier.Analysis.MajoranaCurrentCoarseWedgeConsumer

/-- Concrete 4-site quarter-turn Majorana chiral wave `ψ₄(k) = i^k` on `ZMod 4`. -/
def chiralWave4 : ZMod 4 → ℂ := fun k =>
  match k.val with
  | 0 => 1
  | 1 => Complex.I
  | 2 => -1
  | _ => -Complex.I

/-- `chiralWave4` has zero mean, total mass `4`, and saturates the exact Majorana
circulating-current bound `cyclicMadelungCurrent chiralWave4 = 8 = 2 * totalMass chiralWave4`. -/
theorem chiralWave4_saturates_majorana_current :
    (∑ k : ZMod 4, chiralWave4 k) = 0 ∧
    totalMass chiralWave4 = 4 ∧
    cyclicMadelungCurrent chiralWave4 = 8 ∧
    cyclicMadelungCurrent chiralWave4 =
      (2 - twistedFloor 4 ((4 : ℝ) * Real.pi / 2)) * totalMass chiralWave4 := by
  have h0 : chiralWave4 0 = 1 := rfl
  have h1 : chiralWave4 1 = Complex.I := rfl
  have h2 : chiralWave4 2 = -1 := rfl
  have h3 : chiralWave4 3 = -Complex.I := rfl
  have hmean : (∑ k : ZMod 4, chiralWave4 k) = 0 := by
    rw [Fin.sum_univ_four]
    change chiralWave4 0 + chiralWave4 1 + chiralWave4 2 + chiralWave4 3 = 0
    rw [h0, h1, h2, h3]
    ring
  have hmass : totalMass chiralWave4 = 4 := by
    unfold totalMass
    rw [Fin.sum_univ_four]
    change ‖chiralWave4 0‖ ^ 2 + ‖chiralWave4 1‖ ^ 2 + ‖chiralWave4 2‖ ^ 2 + ‖chiralWave4 3‖ ^ 2 = 4
    rw [h0, h1, h2, h3]
    simp only [norm_one, Complex.norm_I, norm_neg]
    norm_num
  have hcurr : cyclicMadelungCurrent chiralWave4 = 8 := by
    unfold cyclicMadelungCurrent edgeCurrent
    rw [Fin.sum_univ_four]
    change 2 * ((chiralWave4 0).re * (chiralWave4 (0 + 1)).im -
                (chiralWave4 0).im * (chiralWave4 (0 + 1)).re) +
           2 * ((chiralWave4 1).re * (chiralWave4 (1 + 1)).im -
                (chiralWave4 1).im * (chiralWave4 (1 + 1)).re) +
           2 * ((chiralWave4 2).re * (chiralWave4 (2 + 1)).im -
                (chiralWave4 2).im * (chiralWave4 (2 + 1)).re) +
           2 * ((chiralWave4 3).re * (chiralWave4 (3 + 1)).im -
                (chiralWave4 3).im * (chiralWave4 (3 + 1)).re) = 8
    have h01 : (0 : ZMod 4) + 1 = 1 := by decide
    have h12 : (1 : ZMod 4) + 1 = 2 := by decide
    have h23 : (2 : ZMod 4) + 1 = 3 := by decide
    have h30 : (3 : ZMod 4) + 1 = 0 := by decide
    rw [h01, h12, h23, h30, h0, h1, h2, h3]
    simp [Complex.I_re, Complex.I_im]
    norm_num
  have hc4 := cyclicMadelungCurrent_exact_constants_1_2_3_4.2.2.2
  refine ⟨hmean, hmass, hcurr, ?_⟩
  rw [hc4, hmass, hcurr]
  norm_num

/-- Concrete `ZMod 4` doubly-stochastic relaxation at `α = 1/2` (survival at 1/4 current)
and `α = 1` (total collapse to `0` current and full energy defect `4`). -/
theorem chiralWave4_relaxation_survival_and_collapse :
    cyclicMadelungCurrent (dsApplyComplex (relaxationKernel (ZMod 4) (1 / 2)) chiralWave4) = 2 ∧
    coarseEnergyDefect (relaxationKernel (ZMod 4) (1 / 2)) chiralWave4 = 3 ∧
    cyclicMadelungCurrent (dsApplyComplex (relaxationKernel (ZMod 4) 1) chiralWave4) = 0 ∧
    coarseEnergyDefect (relaxationKernel (ZMod 4) 1) chiralWave4 = 4 := by
  have hw := chiralWave4_saturates_majorana_current
  have hhalf := relaxationKernel_zmod_twisted_and_current_exact (M := 4) Real.pi
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) chiralWave4 hw.1
  have hone := relaxationKernel_zmod_twisted_and_current_exact (M := 4) Real.pi
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1) chiralWave4 hw.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hhalf.2.2.1, hw.2.2.1]; norm_num
  · rw [hhalf.2.2.2, hw.2.1]; norm_num
  · rw [hone.2.2.1, hw.2.2.1]; norm_num
  · rw [hone.2.2.2, hw.2.1]; norm_num

/-- Concrete `ZMod 3` triangular Majorana current ceiling `√3` and `ZMod 2` topological
cancellation `0`, directly consuming `cyclicMadelungCurrent_twistedFloor_duality` and
`cyclicMadelungCurrent_exact_constants_1_2_3_4`. -/
theorem consumer_zmod3_sqrt3_and_zmod2_zero :
    (∀ ψ : ZMod 3 → ℂ, |cyclicMadelungCurrent ψ| ≤ Real.sqrt 3 * totalMass ψ) ∧
    (∀ ψ : ZMod 2 → ℂ, cyclicMadelungCurrent ψ = 0) := by
  have hconst := cyclicMadelungCurrent_exact_constants_1_2_3_4
  constructor
  · intro ψ
    have h := (cyclicMadelungCurrent_twistedFloor_duality (M := 3)).1 ψ
    rwa [hconst.2.2.1] at h
  · intro ψ
    have h := (cyclicMadelungCurrent_twistedFloor_duality (M := 2)).1 ψ
    rw [hconst.2.1, zero_mul] at h
    exact abs_nonpos_iff.mp h

/-- Concrete unified-wedge instantiation on `ZMod 4` at antiperiodic π-flux (`θ = π`),
relaxation `α = 1/2`, odd 3-sheet Ramond seam `R 3`, nested Fourier tower `{1} ⊆ {1, 3}`,
and subcritical leakage `ε = 1/2` (strictly below `twistedFloor 4 π = 2 - √2 > 0.585`). -/
theorem consumer_unified_wedge_zmod4_pi_flux :
    let K₁ : Finset (ZMod 4) := {1}
    let K₂ : Finset (ZMod 4) := {1, 3}
    let s : ZMod 4 → ℝ := fun k => if k = 0 ∨ k = 2 then 1 else -1
    (|majoranaParityCharge s chiralWave4| ≤ totalMass chiralWave4 ∧
      |majoranaSeamCurrent (R 3) 1 1 1 0| = 2) ∧
    (0 < twistedFloor 4 Real.pi ∧
      twistedFloor 4 Real.pi = 4 * Real.sin (Real.pi / 8) ^ 2) ∧
    (0 < twoScaleTwistedGap 4 Real.pi 1 (1 / 4) ∧
      twoScaleTwistedGap 4 Real.pi 1 (twistedFloor 4 Real.pi) ≤ 0) := by
  intro K₁ K₂ s
  have hK₁ : K₁.Nonempty := ⟨1, by simp [K₁]⟩
  have hK₂ : K₂.Nonempty := ⟨1, by simp [K₂]⟩
  have hsub : K₁ ⊆ K₂ := by
    intro x hx
    simp only [K₁, K₂, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
    exact Or.inl hx
  have hs : ∀ k : ZMod 4, |s k| ≤ 1 := by
    intro k
    dsimp only [s]
    split_ifs <;> norm_num
  have hwedge := unified_majorana_current_coarse_twisted_floor_wedge
    (M := 4) (m := 3) (θ := Real.pi) (α := 1 / 2) (g_c := 1) (ε := 1 / 4)
    (eCharge := 1) (planck := 1) (left := 1) (right := 0)
    Real.pi_pos le_rfl (by norm_num) (by norm_num) one_ne_zero zero_lt_one
    (R 3) hs hK₁ hK₂ hsub chiralWave4
  have hR3 := (majoranaSeamCurrent_sector_extremes (eCharge := 1) (planck := 1)
    one_ne_zero zero_lt_one 1 0).1 1
  have hfloor4 : twistedFloor 4 Real.pi = 4 * Real.sin (Real.pi / 8) ^ 2 := by
    rw [hwedge.2.1.2.1]
    simp only [Nat.cast_ofNat]
    have harg : Real.pi / (2 * (4 : ℝ)) = Real.pi / 8 := by ring
    rw [harg]
  have hfloor_gt : (1 / 4 : ℝ) < twistedFloor 4 Real.pi := by
    rw [hfloor4]
    have hcos : Real.cos (Real.pi / 4) = 1 - 2 * Real.sin (Real.pi / 8) ^ 2 := by
      have h1 : Real.pi / 4 = 2 * (Real.pi / 8) := by ring
      rw [h1, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
    rw [Real.cos_pi_div_four] at hcos
    have hsq2 : Real.sqrt 2 < 3 / 2 := by
      have : (Real.sqrt 2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hts_crit := (twoScaleTwistedGap_survival_collapse (M := 4) Real.pi 1
    (twistedFloor 4 Real.pi)).2.1 le_rfl
  refine ⟨⟨hwedge.1.1, ?_⟩, ⟨hwedge.2.1.1, hfloor4⟩, ?_, hts_crit⟩
  · have hR : |majoranaSeamCurrent (R 3) 1 1 1 0| =
        2 * conductanceQuantum 1 1 * |(1 : ℝ) - 0| := hR3.1
    unfold conductanceQuantum at hR
    norm_num at hR
    exact hR
  · exact hwedge.2.2.2.2.2.mpr ⟨hfloor_gt, zero_lt_one⟩

end Navier.Analysis.MajoranaCurrentCoarseWedgeConsumer

-- Signature checks and strict axiom audits (no doc-comments before #check / #print axioms)
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.majoranaParityCharge_two_sided
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.majoranaParityCharge_attainment_witnesses
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.majoranaParityCharge_no_tighter_factor
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.cutCurrentCapacity_le_degree_energy
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.abs_cutCurrent_enstrophyFlux_le
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.majoranaCutCurrent_attainment_and_no_tighter
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.majoranaSeamCurrent_two_sided
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.majoranaSeamCurrent_active_two_sided
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.majoranaSeamCurrent_sector_extremes
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.landauerHeat_two_sided_d9
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.landauer_majorana_current_sq_le
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.landauer_majorana_current_attained
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.dissipative_flow_landauer_energy_bridge
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.modeTrunc_tower_monotone
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.cutCurrentCapacity_modeTrunc_tower
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.abs_cutCurrent_modeTrunc_defect
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.signed_cutCurrent_not_monotone_under_modeTrunc
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.ds_l2_contraction
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.ds_totalMass_contraction
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.coarseEnergyDefect_tower_monotone
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.dobrushin_oscillation_contraction
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.relaxationKernel_zeroMean_majoranaCurrent_exact
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.non_doublyStochastic_l2_increase_obstruction
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.twistedDirichletEnergy_eq_dft_sum
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.twistedDirichletEnergy_two_sided
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.twistedFloor_ceiling_attained
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.twistedFloor_eq_closed_form
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.twistedFloor_collapse_integer_flux
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.twistedFloor_survival_and_pi_max
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.hasDerivAt_twistedDirichletEnergy_zero
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.cyclicMadelungCurrent_twistedFloor_duality
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.cyclicMadelungCurrent_no_tighter
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.cyclicMadelungCurrent_exact_constants_1_2_3_4
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.coarseTwistedFloor_tower_properties
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.relaxationKernel_zmod_twisted_and_current_exact
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.twoScaleTwistedGap_survival_collapse
#check @Navier.Analysis.MajoranaCurrentCoarseWedge.unified_majorana_current_coarse_twisted_floor_wedge
#check @Navier.Analysis.MajoranaCurrentCoarseWedgeConsumer.chiralWave4_saturates_majorana_current
#check @Navier.Analysis.MajoranaCurrentCoarseWedgeConsumer.chiralWave4_relaxation_survival_and_collapse
#check @Navier.Analysis.MajoranaCurrentCoarseWedgeConsumer.consumer_zmod3_sqrt3_and_zmod2_zero
#check @Navier.Analysis.MajoranaCurrentCoarseWedgeConsumer.consumer_unified_wedge_zmod4_pi_flux

#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.majoranaParityCharge_two_sided
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.majoranaCutCurrent_attainment_and_no_tighter
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.majoranaSeamCurrent_two_sided
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.landauer_majorana_current_attained
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.dissipative_flow_landauer_energy_bridge
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.signed_cutCurrent_not_monotone_under_modeTrunc
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.dobrushin_oscillation_contraction
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.non_doublyStochastic_l2_increase_obstruction
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.twistedDirichletEnergy_eq_dft_sum
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.twistedFloor_eq_closed_form
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.hasDerivAt_twistedDirichletEnergy_zero
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.cyclicMadelungCurrent_twistedFloor_duality
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.cyclicMadelungCurrent_exact_constants_1_2_3_4
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.coarseTwistedFloor_tower_properties
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.twoScaleTwistedGap_survival_collapse
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedge.unified_majorana_current_coarse_twisted_floor_wedge
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedgeConsumer.chiralWave4_saturates_majorana_current
#print axioms Navier.Analysis.MajoranaCurrentCoarseWedgeConsumer.consumer_unified_wedge_zmod4_pi_flux
