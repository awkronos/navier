import Navier.Analysis.ShearPinHodgeCompassWedge

/-!
# Downstream Consumer: Unified Shear-Pin, 4D Hodge Compass Wedge, and Ghost Defect

This module is the named downstream consumer of
`Navier.Analysis.ShearPinHodgeCompassWedge`. It exercises all four pillars
jointly:

1. 2×2 and 3×3 velocity-gradient shear–vorticity Pythagorean split, sharp
   two-sided wedge pin, incompressible attainment at pure strain, pure rotation,
   and simple-shear equipartition, and the pointwise bridge to
   `Navier.Analysis.VorticityStretchingDeWitt.velocityGrad`.
2. 4D Hodge-Star self-dual / anti-self-dual wedge pin (`-energy x ≤ wedge x ≤ energy x`),
   exact iff endpoint characterizations, attainment witnesses, and the exact
   off-diagonal 3×3 gradient-to-`Form4D` transpose = Hodge-star identification.
3. Artin shear-pin rigidity (`shearA a ∘ splitLower b ∘ shearA a = splitLower b ∘ shearA a ∘ splitLower b ↔ a * b = -1`)
   in function, pointwise, and incompressible `det = 1` `SL₂` Couette-matrix
   forms, Weyl quarter-turn involution, and biaxial shear wedge rigidity.
4. Discrete Hodge–Helmholtz orthogonal ghost defect (`‖u‖² = ‖g‖² + ‖c‖² + ‖h‖²`,
   `h = 0 ↔ ‖u‖² = ‖g‖² + ‖c‖²`), operator bridge to
   `Navier.Analysis.HodgeMadelungPrimeArityBoundary`, and concrete `E3`
   closure/ghost/midpoint attainment witnesses.

All public theorems are audited with raw `#print axioms`, verified strictly
within `{propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace Matrix

namespace Navier.Analysis.ShearPinHodgeCompassWedgeConsumer

open Navier.Analysis.LerayProjection
open Navier.Analysis.HodgeMadelungPrimeArityBoundary
open Navier.Analysis.VorticityStretchingDeWitt
open Navier.Analysis.ShearPinHodgeCompassWedge

/-- Certified joint Navier velocity-gradient, 4D Hodge-star off-diagonal, and
Artin `SL₂` Couette shear summary for any real shear rate `γ ≠ 0` and any
3×3 velocity field `u` at point `x`. -/
theorem certified_shear_hodge4D_artin_pipeline
    (u : Navier.VelocityField) (x : Navier.Space) (γ : ℝ) (hγ : γ ≠ 0) :
    -- (a) 3×3 pointwise velocity-gradient Pythagorean split + two-sided wedge pin
    (frobSq (velocityGrad u x) = frobSq (strainAt u x) + frobSq (vorticityTensorAt u x) ∧
      -frobSq (velocityGrad u x) ≤ frobSq (strainAt u x) - frobSq (vorticityTensorAt u x) ∧
      frobSq (strainAt u x) - frobSq (vorticityTensorAt u x) ≤ frobSq (velocityGrad u x)) ∧
    -- (a') 2×2 simple shear exact equipartition + pure-strain / pure-rotation endpoints
    (frobSqMat (strainMat (simpleShear2D γ)) = γ ^ 2 / 2 ∧
      frobSqMat (vorticityMat (simpleShear2D γ)) = γ ^ 2 / 2 ∧
      strainVorticityWedge (pureStrain2D γ) = frobSqMat (pureStrain2D γ) ∧
      strainVorticityWedge (pureRotation2D γ) = -frobSqMat (pureRotation2D γ)) ∧
    -- (b) 4D Hodge-star wedge pin on the off-diagonal velocity gradient + simple-shear bridge
    (-energy (offDiagForm4D (velocityGrad u x)) ≤ wedge (offDiagForm4D (velocityGrad u x)) ∧
      wedge (offDiagForm4D (velocityGrad u x)) ≤ energy (offDiagForm4D (velocityGrad u x)) ∧
      star (offDiagForm4D (velocityGrad u x)) = offDiagForm4D (velocityGrad u x)ᵀ ∧
      wedge (offDiagForm4D (simpleShear3D γ)) = 0) ∧
    -- (c) Artin shear-pin rigidity for incompressible det = 1 Couette shear at b = -γ⁻¹
    (Matrix.det (couetteShearMat γ) = 1 ∧
      Matrix.det (transverseShearMat (-γ⁻¹)) = 1 ∧
      shearA γ ∘ splitLower (-γ⁻¹) ∘ shearA γ =
        splitLower (-γ⁻¹) ∘ shearA γ ∘ splitLower (-γ⁻¹) ∧
      strainVorticityWedge (biaxialShear2D γ (-γ⁻¹)) = -2 ∧
      2 ≤ frobSqMat (biaxialShear2D γ (-γ⁻¹))) := by
  have hdew := dewitt_velocityGrad_wedge_pin u x
  have hsh2 := simpleShear2D_equipartition γ
  have hst2 := pureStrain2D_attains_upper γ
  have hrot2 := pureRotation2D_attains_lower γ
  have hpin4 := hodge4D_wedge_pin (offDiagForm4D (velocityGrad u x))
  have hstar4 := star_offDiagForm4D (velocityGrad u x)
  have hsh3 := offDiagForm4D_simpleShear3D γ
  have h4wit := hodge4D_witnesses_attain γ γ
  have hprod : γ * (-γ⁻¹) = -1 := by
    rw [mul_neg, mul_inv_cancel₀ hγ]
  have hartin := (artin_shear_pin_iff γ (-γ⁻¹) (Or.inl hγ)).mpr hprod
  have hbiax := artin_pin_biaxial_wedge_rigidity hprod
  refine ⟨⟨hdew.1, hdew.2.1, hdew.2.2.1⟩,
    ⟨hsh2.2.2.1, hsh2.2.2.2.1, hst2.2.2.2, hrot2.2.2.2⟩,
    ⟨hpin4.1, hpin4.2, hstar4, ?_⟩,
    ⟨det_couetteShearMat γ, det_transverseShearMat (-γ⁻¹), hartin, hbiax.1, hbiax.2.1⟩⟩
  rw [hsh3]
  exact h4wit.2.2.2.2.2

/-- Certified downstream consumer of the discrete Hodge–Helmholtz orthogonal
ghost defect on any finite-dimensional complex `E0 --d--> E1 --e--> E2` with
`e ∘L d = 0`, paired with concrete `E3` exact-closure, pure-ghost, and
equipartition attainment witnesses. -/
theorem certified_hodge_ghost_defect_consumer
    {E0 E1 E2 : Type*}
    [NormedAddCommGroup E0] [InnerProductSpace ℝ E0] [FiniteDimensional ℝ E0]
    [NormedAddCommGroup E1] [InnerProductSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [InnerProductSpace ℝ E2] [FiniteDimensional ℝ E2]
    (d : E0 →L[ℝ] E1) (e : E1 →L[ℝ] E2) (hde : e ∘L d = 0) (u : E1) :
    (‖u‖ ^ 2 =
      ‖gradientProjection d u‖ ^ 2 + ‖coexactProjection e u‖ ^ 2 +
        ‖harmonicProjection d e u‖ ^ 2) ∧
    (harmonicProjection d e u = 0 ↔
      ‖u‖ ^ 2 = ‖gradientProjection d u‖ ^ 2 + ‖coexactProjection e u‖ ^ 2) ∧
    (ghostDefect (e3_0 + e3_1 + (0 : E3)) e3_0 e3_1 = 0) ∧
    (ghostDefect ((0 : E3) + 0 + e3_2) 0 0 = ‖(0 : E3) + 0 + e3_2‖ ^ 2) ∧
    (hodgeClosureWedge e3_0 (0 : E3) e3_2 = 0) := by
  have hcomp := hodgeComplex_ghost_defect_closure d e hde u
  have hcl := threeMode_exact_closure_witness
  have hgh := threeMode_pure_ghost_witness
  have hbal := threeMode_balanced_ghost_witness
  exact ⟨hcomp.1, hcomp.2.2.1, hcl.2.2.2.2.1, hgh.2.2.1, hbal.2.2.2.2.2⟩

/-- Certified 4D Hodge-star self-dual / anti-self-dual extremal consumer:
combines the general two-sided pin and iff endpoint characterizations with
concrete attainment on `selfDualWitness`, `antiSelfDualWitness`, and
`nullWedgeWitness`. -/
theorem certified_hodge4D_extremal_consumer (x : Form4D) (s γ : ℝ) :
    (-energy x ≤ wedge x ∧ wedge x ≤ energy x) ∧
    (wedge x = energy x ↔ minus x = 0) ∧
    (wedge x = -energy x ↔ plus x = 0) ∧
    (wedge (selfDualWitness s) = energy (selfDualWitness s)) ∧
    (wedge (antiSelfDualWitness s) = -energy (antiSelfDualWitness s)) ∧
    (wedge (nullWedgeWitness γ) = 0) := by
  have hpin := hodge4D_wedge_pin x
  have hup := hodge4D_wedge_eq_energy_iff x
  have hlo := hodge4D_wedge_eq_neg_energy_iff x
  have hw := hodge4D_witnesses_attain s γ
  exact ⟨hpin, hup, hlo, hw.1.2.2, hw.2.1.2.2, hw.2.2.2.2.2⟩

/-- Certified Artin shear-pin rigidity consumer exercising function-composition,
pointwise, `SL₂` matrix, Weyl quarter-turn, and unit pure-rotation forms. -/
theorem certified_artin_shear_pin_consumer {K : Type*} [Field K] (a b : K) (ha : a ≠ 0) :
    ((shearA a ∘ splitLower b ∘ shearA a = splitLower b ∘ shearA a ∘ splitLower b) ↔
      a * b = -1) ∧
    ((∀ v : K × K,
      shearA a (splitLower b (shearA a v)) = splitLower b (shearA a (splitLower b v))) ↔
      a * b = -1) ∧
    ((couetteShearMat a * transverseShearMat b * couetteShearMat a =
      transverseShearMat b * couetteShearMat a * transverseShearMat b) ↔
      a * b = -1) ∧
    (couetteShearMat (1 : ℝ) * transverseShearMat (-1 : ℝ) * couetteShearMat (1 : ℝ) =
      pureRotation2D (-1)) := by
  exact ⟨artin_shear_pin_iff a b (Or.inl ha),
    artin_shear_pin_pointwise_iff a b ha,
    artin_shear_pin_matrix_iff a b (Or.inl ha),
    unit_artin_half_twist_is_pureRotation.1⟩

end Navier.Analysis.ShearPinHodgeCompassWedgeConsumer

/-! ## Raw Axiom Audit (`⊆ {propext, Classical.choice, Quot.sound}`) -/

#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.orthogonal_wedge_pin_master
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.frobInnerMat_strain_vorticity
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.frobSqMat_split
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.trace_sq_eq_strainVorticityWedge
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.strainVorticityWedge_pin
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.strainVorticityWedge_eq_upper_iff
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.strainVorticityWedge_eq_lower_iff
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.strainVorticityWedge_eq_zero_iff
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.dewitt_velocityGrad_wedge_pin
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.pureStrain2D_attains_upper
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.pureRotation2D_attains_lower
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.simpleShear2D_equipartition
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.pureStrain3D_attains_upper
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.pureRotation3D_attains_lower
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.simpleShear3D_equipartition
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.hodge4D_wedge_pin
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.hodge4D_wedge_eq_energy_iff
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.hodge4D_wedge_eq_neg_energy_iff
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.hodge4D_wedge_eq_zero_iff
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.hodge4D_witnesses_attain
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.star_offDiagForm4D
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.plus_offDiagForm4D
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.minus_offDiagForm4D
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.energy_minus_offDiagForm4D_eq_enstrophy
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.frobSq_and_wedge_via_offDiagForm4D
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.artin_shear_pin_iff_unconditional
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.artin_shear_pin_iff
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.artin_shear_pin_pointwise_iff
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.artin_shear_pin_matrix_iff
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.artin_half_twist_weyl_quarter_turn
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.artin_pin_biaxial_wedge_rigidity
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.unit_artin_half_twist_is_pureRotation
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.hodgeHelmholtz_norm_sq
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.ghostDefect_eq_harmonic_norm_sq
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.harmonic_eq_zero_iff_norm_sq
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.ghostDefect_two_sided_pin
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.hodgeClosureWedge_pin
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.hodgeComplex_ghost_defect_closure
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.threeMode_exact_closure_witness
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.threeMode_pure_ghost_witness
#print axioms Navier.Analysis.ShearPinHodgeCompassWedge.threeMode_balanced_ghost_witness
#print axioms Navier.Analysis.ShearPinHodgeCompassWedgeConsumer.certified_shear_hodge4D_artin_pipeline
#print axioms Navier.Analysis.ShearPinHodgeCompassWedgeConsumer.certified_hodge_ghost_defect_consumer
#print axioms Navier.Analysis.ShearPinHodgeCompassWedgeConsumer.certified_hodge4D_extremal_consumer
#print axioms Navier.Analysis.ShearPinHodgeCompassWedgeConsumer.certified_artin_shear_pin_consumer
