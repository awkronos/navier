import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! Exact local axial-strain model. These are local velocity-jet and
material-transport identities, not periodic Euler/Navier–Stokes solution
construction, an arbitrary-vorticity alignment law, or reconnection. -/
namespace Navier.Analysis.AxialVortexMaterialFlux

open Matrix
open scoped Matrix BigOperators

noncomputable def axialJet (s r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-s/2,-r,0; r,-s/2,0; 0,0,s]

private def curlJet (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![G 2 1-G 1 2, G 0 2-G 2 0, G 1 0-G 0 1]

theorem axial_trace_zero (s r : ℝ) : Matrix.trace (axialJet s r) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_succ, axialJet]
  ring

theorem axial_curl (s r : ℝ) : curlJet (axialJet s r) = ![0,0,2*r] := by
  ext i
  fin_cases i <;> simp [curlJet, axialJet]; ring

theorem axial_stretch (s r : ℝ) :
    curlJet (axialJet s r) ⬝ᵥ (axialJet s r).mulVec (curlJet (axialJet s r)) = 4*r^2*s := by
  rw [axial_curl]
  simp [mulVec, dotProduct, Fin.sum_univ_succ, axialJet]
  ring

/-- Rotation terms do not contribute. For positive axial strain the
sign is gated by alignment, not the size of the vector alone. -/
theorem axial_directional (s r : ℝ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (axialJet s r).mulVec v =
      s*(3*(v 2)^2-((v 0)^2+(v 1)^2+(v 2)^2))/2 := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, axialJet]
  ring

theorem axial_directional_positive {s : ℝ} (hs : 0 < s) (r : ℝ) (v : Fin 3 → ℝ) :
    0 < v ⬝ᵥ (axialJet s r).mulVec v ↔
      (v 0)^2+(v 1)^2+(v 2)^2 < 3*(v 2)^2 := by
  rw [axial_directional, div_pos_iff_of_pos_right (by norm_num),
    mul_pos_iff_of_pos_left hs, sub_pos]

noncomputable def axisLength (s L t : ℝ) : ℝ := L*Real.exp (s*t)
noncomputable def crossArea (s A t : ℝ) : ℝ := A*Real.exp (-s*t)
noncomputable def axisVorticity (s ω t : ℝ) : ℝ := ω*Real.exp (s*t)

noncomputable def deformation (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![Real.exp (-s*t/2), Real.exp (-s*t/2), Real.exp (s*t)]

theorem material_det_one (s t : ℝ) : (deformation s t).det = 1 := by
  rw [deformation, Matrix.det_diagonal]
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.prod_univ_zero]
  simp only [mul_one, ← Real.exp_add]
  rw [show -s*t/2 + (-s*t/2+s*t) = 0 by ring, Real.exp_zero]

theorem material_axis_pushforward (s t ω : ℝ) :
    (deformation s t).mulVec ![0,0,ω] = ![0,0,axisVorticity s ω t] := by
  ext i
  fin_cases i <;>
    simp [deformation, mulVec, dotProduct, Fin.sum_univ_succ, axisVorticity, mul_comm]

theorem material_volume_constant (s L A t : ℝ) :
    axisLength s L t * crossArea s A t = L*A := by
  unfold axisLength crossArea
  rw [show L * Real.exp (s*t) * (A * Real.exp (-s*t)) =
    (L*A)*(Real.exp (s*t)*Real.exp (-s*t)) by ring, ← Real.exp_add,
    show s*t + -s*t = 0 by ring, Real.exp_zero, mul_one]

theorem material_vorticity_flux_constant (s ω A t : ℝ) :
    axisVorticity s ω t * crossArea s A t = ω*A :=
  material_volume_constant s ω A t

theorem material_vorticity_jet (s ω t : ℝ) :
    HasDerivAt (axisVorticity s ω) (s * axisVorticity s ω t) t := by
  have h := (((hasDerivAt_id t).const_mul s).exp).const_mul ω
  convert h using 1
  · rfl
  · change s*(ω*Real.exp (s*t)) = ω*(Real.exp (s*t)*(s*1))
    ring

end Navier.Analysis.AxialVortexMaterialFlux

#print axioms Navier.Analysis.AxialVortexMaterialFlux.axial_trace_zero
#print axioms Navier.Analysis.AxialVortexMaterialFlux.axial_curl
#print axioms Navier.Analysis.AxialVortexMaterialFlux.axial_stretch
#print axioms Navier.Analysis.AxialVortexMaterialFlux.axial_directional
#print axioms Navier.Analysis.AxialVortexMaterialFlux.material_volume_constant
#print axioms Navier.Analysis.AxialVortexMaterialFlux.material_vorticity_flux_constant
#print axioms Navier.Analysis.AxialVortexMaterialFlux.material_vorticity_jet

#print axioms Navier.Analysis.AxialVortexMaterialFlux.axial_directional_positive

#print axioms Navier.Analysis.AxialVortexMaterialFlux.material_det_one
#print axioms Navier.Analysis.AxialVortexMaterialFlux.material_axis_pushforward
