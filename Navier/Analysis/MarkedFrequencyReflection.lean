import Navier.Analysis.ComplexFrequencyHeatLeray
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Marked reflection of the heat–Leray and curl symbols

Reflect the first coordinate of both the real wave vector and the complex
polarization. The nonnegative diffusion symbol is even; the signed curl
symbol is odd. This is frequencywise algebra, not a claim about an
unmarked Galerkin truncation or nonlinear/continuum evolution.
-/

set_option autoImplicit false
noncomputable section

namespace Navier.Analysis.MarkedFrequencyReflection

open Navier Matrix
open Navier.Analysis.OfficialABEncoding
open Navier.Analysis.LerayProjection
open Navier.Analysis.ComplexLerayProjection
open Navier.Analysis.FrequencyHeatLeray
open Navier.Analysis.ComplexFrequencyHeatLeray

/-- The marked orientation-reversing change of Cartesian frame. -/
def mirror {K : Type*} [Neg K] (v : Fin 3 → K) : Fin 3 → K :=
  ![-v 0, v 1, v 2]

theorem mirror_involutive {K : Type*} [AddGroup K] (v : Fin 3 → K) :
    mirror (mirror v) = v := by
  ext i
  fin_cases i <;> simp [mirror]

/-- Curl symbol at wave vector q, in the convention ∂ ↦ i q. -/
def markedCurl (q : Space) (z : ComplexSpace) : ComplexSpace :=
  Complex.I • ((fun i => (q i : ℂ)) ⨯₃ z)

theorem markedCurl_mirror (q : Space) (z : ComplexSpace) :
    markedCurl (mirror q) (mirror z) = -mirror (markedCurl q z) := by
  ext i
  fin_cases i <;>
    simp [markedCurl, mirror, cross_apply, smul_eq_mul] <;> ring

/-- Pure polarization fixture: equal wave number, opposite curl eigenvalues.
The frequency-only heat weight cannot serve as a signed helicity sensor. -/
theorem axisCurl_modes :
    markedCurl ![1, 0, 0] ![0, 1, Complex.I] = ![0, 1, Complex.I] ∧
    markedCurl ![1, 0, 0] ![0, 1, -Complex.I] = -(![0, 1, -Complex.I] : ComplexSpace) := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [markedCurl, cross_apply, smul_eq_mul, ← pow_two]

theorem markedCurl_sq (q : Space) (z : ComplexSpace) (i : Fin 3) :
    markedCurl q (markedCurl q z) i =
      ((q ⬝ᵥ q : ℝ) : ℂ) * z i - (q i : ℂ) * (∑ j, (q j : ℂ) * z j) := by
  fin_cases i <;>
    simp [markedCurl, cross_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three]
  · linear_combination (norm := ring) Complex.I_sq *
      ((q 0 : ℂ) * (q 1 : ℂ) * z 1 + (q 0 : ℂ) * (q 2 : ℂ) * z 2 -
        ((q 1 : ℂ)^2 + (q 2 : ℂ)^2) * z 0)
  · linear_combination (norm := ring) Complex.I_sq *
      ((q 1 : ℂ) * (q 0 : ℂ) * z 0 + (q 1 : ℂ) * (q 2 : ℂ) * z 2 -
        ((q 0 : ℂ)^2 + (q 2 : ℂ)^2) * z 1)
  · linear_combination (norm := ring) Complex.I_sq *
      ((q 2 : ℂ) * (q 0 : ℂ) * z 0 + (q 2 : ℂ) * (q 1 : ℂ) * z 1 -
        ((q 0 : ℂ)^2 + (q 1 : ℂ)^2) * z 2)

theorem heatLeray_mirror (ν t : ℝ) (q : Space) (z : ComplexSpace) :
    complexFrequencyHeatLeray ν t (mirror q) (mirror z) =
      mirror (complexFrequencyHeatLeray ν t q z) := by
  have hn : mirror q ⬝ᵥ mirror q = q ⬝ᵥ q := by
    simp [dotProduct, Fin.sum_univ_three, mirror]
  have hb : (∑ j, ((mirror q) j : ℂ) * (mirror z) j) = ∑ j, (q j : ℂ) * z j := by
    simp [Fin.sum_univ_three, mirror]
  have hd : complexHeatDecay ν t (mirror q) = complexHeatDecay ν t q := by
    simp only [complexHeatDecay, heatDecay, officialPoint_norm_sq_eq_dotProduct, hn]
  ext i
  fin_cases i <;>
    rw [complexFrequencyHeatLeray_coordinate_formula, hd, hb, hn] <;>
    simp [mirror, complexFrequencyHeatLeray_coordinate_formula] <;> ring

/-- An even quantity recovered without losing the odd curl marker. -/
theorem markedCurl_sq_mirror (q : Space) (z : ComplexSpace) :
    markedCurl (mirror q) (markedCurl (mirror q) (mirror z)) =
      mirror (markedCurl q (markedCurl q z)) := by
  have hn (v : ComplexSpace) : markedCurl (mirror q) (-v) = -markedCurl (mirror q) v := by
    ext i
    fin_cases i <;> simp [markedCurl, cross_apply, smul_eq_mul] <;> ring
  rw [markedCurl_mirror, hn, markedCurl_mirror, neg_neg]

end Navier.Analysis.MarkedFrequencyReflection

#print axioms Navier.Analysis.MarkedFrequencyReflection.mirror_involutive
#print axioms Navier.Analysis.MarkedFrequencyReflection.markedCurl_mirror
#print axioms Navier.Analysis.MarkedFrequencyReflection.axisCurl_modes
#print axioms Navier.Analysis.MarkedFrequencyReflection.markedCurl_sq
#print axioms Navier.Analysis.MarkedFrequencyReflection.heatLeray_mirror
#print axioms Navier.Analysis.MarkedFrequencyReflection.markedCurl_sq_mirror
