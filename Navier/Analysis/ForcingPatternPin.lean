import Mathlib

/-! Algebraic pattern tests for periodic Fourier forcing. Integer wavevectors
specialize these identities. Common factors such as i and 2π are omitted.
The results constrain convolution coefficients; they are not PDE existence. -/
namespace Navier.Analysis.ForcingPatternPin

abbrev Mode2 := ℝ × ℝ

def shell (k : Mode2) : ℝ := k.1^2+k.2^2
def area (k l : Mode2) : ℝ := k.1*l.2-k.2*l.1

/-- Sum the two orders in the convection convolution and take the component
transverse to its output mode, using stream-function polarizations Jk,Jl.
This is the vorticity numerator; at the zero output no division is used. -/
def pairCurl (k l : Mode2) : ℝ :=
  let c := ((-k.2)*l.1+k.1*l.2)
  let d := ((-l.2)*k.1+l.1*k.2)
  (k.1+l.1)*(c*l.1+d*k.1) + (k.2+l.2)*(c*l.2+d*k.2)

theorem pairCurl_factor (k l : Mode2) :
    pairCurl k l = area k l * (shell l-shell k) := by
  unfold pairCurl area shell
  ring

/-- Exact two independent reasons to eliminate a signed, paired transfer. -/
theorem pairCurl_zero_iff (k l : Mode2) :
    pairCurl k l = 0 ↔ area k l = 0 ∨ shell l = shell k := by
  rw [pairCurl_factor, mul_eq_zero, sub_eq_zero]

theorem pairCurl_near_shell (k l : Mode2) {δ : ℝ}
    (h : |shell l-shell k| ≤ δ) :
    |pairCurl k l| ≤ |area k l| * δ := by
  rw [pairCurl_factor, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- Restrict u to (U(y),0,W(x,y)), with no z-dependence.
The horizontal coefficient at x-frequency kx vanishes unless kx=0.
Hence advection of every horizontal output term is zero, without requiring
the vertical advection U(y)∂x W to vanish. This holds pairwise before any
infinite sum. -/
theorem triangular_shear_pair {kx lx ax az bx bz : ℝ}
    (ha : kx*ax = 0) (hb : lx*bx = 0) :
    (ax*lx)*bx+(bx*kx)*ax = 0 ∧
      (ax*lx)*bz+(bx*kx)*az = ax*(lx*bz)+bx*(kx*az) := by
  constructor
  · linear_combination ax*hb+bx*ha
  · ring

/-- Odd-parity input support can generate an even nonzero output. -/
theorem noncollinear_unequal_shell_survives :
    pairCurl (1,0) (1,2) = 8 := by
  norm_num [pairCurl_factor, area, shell]

end Navier.Analysis.ForcingPatternPin

#print axioms Navier.Analysis.ForcingPatternPin.pairCurl_factor
#print axioms Navier.Analysis.ForcingPatternPin.pairCurl_zero_iff
#print axioms Navier.Analysis.ForcingPatternPin.pairCurl_near_shell
#print axioms Navier.Analysis.ForcingPatternPin.triangular_shear_pair
#print axioms Navier.Analysis.ForcingPatternPin.noncollinear_unequal_shell_survives
