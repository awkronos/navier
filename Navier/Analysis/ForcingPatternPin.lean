import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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

/-- Exact cancellation extends to the entire countable convolution when
every pair vanishes (for instance on one common line of modes). The arbitrary
multi-index weight includes the output-mode selector and mode amplitudes. -/
theorem countable_pairs_vanish (m : ℕ → Mode2) (w : ℕ × ℕ → ℝ)
    (h : ∀ i j, area (m i) (m j) = 0 ∨ shell (m j) = shell (m i)) :
    (∑' ij : ℕ × ℕ, w ij * pairCurl (m ij.1) (m ij.2)) = 0 := by
  have hz (ij : ℕ × ℕ) : pairCurl (m ij.1) (m ij.2) = 0 :=
    (pairCurl_zero_iff _ _).2 (h ij.1 ij.2)
  simp [hz]

/-- Geometric sampling tails use an independently certified majorant.
The result bounds the discarded head-to-infinity error, not just the
change between two finite windows. -/
theorem geometric_tail_budget {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : ℕ → ℝ) (N : ℕ) (h : ∀ j, |f (N+j)| ≤ C*r^(N+j)) :
    (Summable (fun j => |f (N+j)|)) ∧
    (∑' j : ℕ, |f (N+j)|) ≤ C*r^N/(1-r) := by
  have hm : Summable (fun j : ℕ => (C*r^N)*r^j) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hle (j : ℕ) : |f (N+j)| ≤ (C*r^N)*r^j := by
    simpa [pow_add,mul_assoc] using h j
  have hf : Summable (fun j : ℕ => |f (N+j)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hm
  refine ⟨hf, (hf.tsum_le_tsum hle hm).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

end Navier.Analysis.ForcingPatternPin

#print axioms Navier.Analysis.ForcingPatternPin.pairCurl_factor
#print axioms Navier.Analysis.ForcingPatternPin.pairCurl_zero_iff
#print axioms Navier.Analysis.ForcingPatternPin.pairCurl_near_shell
#print axioms Navier.Analysis.ForcingPatternPin.triangular_shear_pair
#print axioms Navier.Analysis.ForcingPatternPin.noncollinear_unequal_shell_survives

#print axioms Navier.Analysis.ForcingPatternPin.countable_pairs_vanish
#print axioms Navier.Analysis.ForcingPatternPin.geometric_tail_budget
