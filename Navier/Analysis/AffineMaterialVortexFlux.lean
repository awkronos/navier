import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An axial affine flow in the whole space. It is a material-flux fixture,
not a finite-energy or periodic Navier solution. The planar rotation
doubles to axial vorticity; area loss compensates vortex stretching. -/

namespace Navier.Analysis.AffineMaterialVortexFlux

open scoped Matrix

abbrev M := Matrix (Fin 3) (Fin 3) ℝ

noncomputable def velocityGradient (a r : ℝ) : M :=
  !![-a/2,-r,0; r,-a/2,0; 0,0,a]

def gradientRate (q : ℝ) : M := !![0,-q,0; q,0,0; 0,0,0]

theorem incompressible (a r : ℝ) :
    Matrix.trace (velocityGradient a r) = 0 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, velocityGradient]

/-- At r'=a*r the affine acceleration is a gradient, with no
antisymmetric residue despite nonzero and changing vorticity. -/
theorem affine_acceleration (a r : ℝ) :
    gradientRate (a*r) + velocityGradient a r * velocityGradient a r =
      Matrix.diagonal ![a^2/4-r^2,a^2/4-r^2,a^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gradientRate, velocityGradient, Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.sum_univ_three] <;> ring

noncomputable def axial (a r t : ℝ) : ℝ := 2*r*Real.exp (a*t)

noncomputable def crossArea (a area t : ℝ) : ℝ := area*Real.exp (-a*t)

theorem axial_derivative (a r t : ℝ) :
    HasDerivAt (axial a r) (a*axial a r t) t := by
  have h : HasDerivAt (fun s : ℝ => a*s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  unfold axial
  convert h.exp.const_mul (2*r) using 1
  ring

theorem area_derivative (a area t : ℝ) :
    HasDerivAt (crossArea a area) (-a*crossArea a area t) t := by
  have h : HasDerivAt (fun s : ℝ => -a*s) (-a) t := by
    simpa using (hasDerivAt_id t).const_mul (-a)
  unfold crossArea
  convert h.exp.const_mul area using 1
  ring

theorem material_flux_constant (a r area t : ℝ) :
    axial a r t * crossArea a area t = (2*r)*area := by
  unfold axial crossArea
  calc
    _ = (2*r)*area*(Real.exp (a*t)*Real.exp (-a*t)) := by ring
    _ = _ := by rw [← Real.exp_add, show a*t + -a*t = 0 by ring, Real.exp_zero, mul_one]

theorem stretch_positive (a r t : ℝ) (ha : 0 < a) (hr : 0 < r) :
    0 < a * axial a r t := by
  unfold axial
  positivity

end Navier.Analysis.AffineMaterialVortexFlux

#print axioms Navier.Analysis.AffineMaterialVortexFlux.incompressible
#print axioms Navier.Analysis.AffineMaterialVortexFlux.affine_acceleration
#print axioms Navier.Analysis.AffineMaterialVortexFlux.axial_derivative
#print axioms Navier.Analysis.AffineMaterialVortexFlux.area_derivative
#print axioms Navier.Analysis.AffineMaterialVortexFlux.material_flux_constant
#print axioms Navier.Analysis.AffineMaterialVortexFlux.stretch_positive
