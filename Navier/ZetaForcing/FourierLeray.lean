import Navier.Analysis.ComplexLerayProjection

/-!
# The Leray projector on Fourier coefficients of the periodic torus

On `T³ = ℝ³/(2πℤ)³` a velocity field is a family of Fourier coefficients
`û : ℤ³ → ℂ³`, and the derivative `∂ⱼ` acts as multiplication by `i kⱼ`.
The Leray projector is the Hodge projection of `L²` vector fields onto the
divergence-free ones; on coefficients it is the frequencywise symbol
`P(k) = I - k kᵀ / |k|²`.

This file does not define that symbol again.  It reuses
`Navier.Analysis.ComplexLerayProjection.complexLeray`, the complex-linear
extension of the checked real Euclidean orthogonal projection
`Navier.Analysis.LerayProjection.euclideanLeray`, and adds the facts the
Fourier-Galerkin files in this directory consume:

* the closed formula `P(k) z = z - ((z · k)/|k|²) k`;
* `P(k)` kills Fourier gradients `c k` (`i k p̂` is the pressure gradient);
* `P(k)` is symmetric for the bilinear pairing `z · w = Σ zᵢ wᵢ`;
* `P(k)` fixes transverse (divergence-free) coefficients;
* `P(k)` commutes with every Fourier multiplier `m(k)`, in particular the
  Laplacian symbol `-|k|²` and the heat symbol `exp(-ν|k|²t)`;
* the pressure part of a coefficient is exactly `(I - P(k))` of it, and the
  splitting into a transverse part and a gradient part is unique.

Idempotence, transversality and conjugation are already in
`ComplexLerayProjection` (`complexLeray_idempotent`, `complexLeray_transverse`,
`complexLeray_conjugate`) and are imported, not restated.
-/

set_option autoImplicit false

noncomputable section

namespace Navier.ZetaForcing

open Navier
open Navier.Routes.R7
open Navier.Analysis.ComplexLerayProjection

/-- Bilinear (non-conjugated) pairing of complex 3-vectors. -/
def bdot (z w : ComplexSpace) : ℂ :=
  ∑ i, z i * w i

/-- A real frequency as a complex 3-vector. -/
def freqC (q : Space) : ComplexSpace :=
  complexOfReal q

@[simp] theorem freqC_apply (q : Space) (i : Fin 3) :
    freqC q i = (q i : ℂ) := by
  simp [freqC, complexOfReal, complexOfParts]

theorem bdot_comm (z w : ComplexSpace) : bdot z w = bdot w z := by
  simp [bdot, mul_comm]

theorem bdot_add_left (z z' w : ComplexSpace) :
    bdot (z + z') w = bdot z w + bdot z' w := by
  simp [bdot, add_mul, Finset.sum_add_distrib]

theorem bdot_smul_left (c : ℂ) (z w : ComplexSpace) :
    bdot (c • z) w = c * bdot z w := by
  simp [bdot, Finset.mul_sum, mul_assoc]

theorem bdot_sub_left (z z' w : ComplexSpace) :
    bdot (z - z') w = bdot z w - bdot z' w := by
  simp [bdot, sub_mul, Finset.sum_sub_distrib]

/-- `|q|²` seen in `ℂ`. -/
theorem bdot_freqC_self (q : Space) :
    bdot (freqC q) (freqC q) = ((q ⬝ᵥ q : ℝ) : ℂ) := by
  simp [bdot, dotProduct]

theorem dot_self_ne_zero {q : Space} (hq : q ≠ 0) : q ⬝ᵥ q ≠ 0 := by
  intro h
  apply hq
  have h' : ∑ i, q i * q i = 0 := h
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_self_nonneg (q i))).1 h'
  funext i
  simpa using mul_self_eq_zero.1 (hall i (Finset.mem_univ i))

/-- Closed formula of the Fourier Leray symbol on complex coefficients. -/
theorem complexLeray_formula (q : Space) (z : ComplexSpace) :
    complexLeray q z =
      z - (bdot z (freqC q) / ((q ⬝ᵥ q : ℝ) : ℂ)) • freqC q := by
  ext i
  have hre : (bdot z (freqC q)).re = Analysis.ComplexLerayProjection.realPart z ⬝ᵥ q := by
    simp [bdot, dotProduct, Complex.re_sum, Analysis.ComplexLerayProjection.realPart, Complex.mul_re]
  have him : (bdot z (freqC q)).im = Analysis.ComplexLerayProjection.imaginaryPart z ⬝ᵥ q := by
    simp [bdot, dotProduct, Complex.im_sum, Analysis.ComplexLerayProjection.imaginaryPart, Complex.mul_im]
  apply Complex.ext
  · simp only [complexLeray, LinearMap.coe_mk, AddHom.coe_mk,
      complexOfParts_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      freqC_apply, normalizedLeraySymbol, Complex.add_re, Complex.mul_re,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.div_ofReal_re, Complex.div_ofReal_im, hre]
    simp [Analysis.ComplexLerayProjection.realPart]
  · simp only [complexLeray, LinearMap.coe_mk, AddHom.coe_mk,
      complexOfParts_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      freqC_apply, normalizedLeraySymbol, Complex.add_im, Complex.mul_im,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.div_ofReal_re, Complex.div_ofReal_im, him]
    simp [Analysis.ComplexLerayProjection.imaginaryPart]

/-- `P(k)` kills every Fourier gradient `c k`, `k ≠ 0`. -/
theorem complexLeray_kills_gradient {q : Space} (hq : q ≠ 0) (c : ℂ) :
    complexLeray q (c • freqC q) = 0 := by
  have hne : ((q ⬝ᵥ q : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast dot_self_ne_zero hq
  rw [complexLeray_formula, bdot_smul_left, bdot_freqC_self,
    mul_div_assoc, div_self hne, mul_one, sub_self]

/-- `P(k)` fixes a transverse coefficient (`k · z = 0`, i.e. `div = 0`). -/
theorem complexLeray_eq_self_of_transverse (q : Space) (z : ComplexSpace)
    (hz : bdot z (freqC q) = 0) :
    complexLeray q z = z := by
  rw [complexLeray_formula, hz]
  simp

/-- `P(k)` is symmetric for the bilinear pairing. -/
theorem complexLeray_symm (q : Space) (z w : ComplexSpace) :
    bdot (complexLeray q z) w = bdot z (complexLeray q w) := by
  rw [complexLeray_formula, complexLeray_formula, bdot_sub_left,
    bdot_smul_left, bdot_comm z (w - _), bdot_sub_left, bdot_smul_left]
  rw [bdot_comm (freqC q) w, bdot_comm w z, bdot_comm (freqC q) z]
  ring

/-- `P(k)` commutes with every scalar Fourier multiplier at the same
frequency; with `m = -|k|²` this is `P Δ = Δ P`, with `m = exp(-ν|k|²t)`
it is `P e^{νtΔ} = e^{νtΔ} P`. -/
theorem complexLeray_comm_multiplier (q : Space) (m : ℂ) (z : ComplexSpace) :
    complexLeray q (m • z) = m • complexLeray q z :=
  map_smul (complexLeray q) m z

/-- Laplacian form of `complexLeray_comm_multiplier`. -/
theorem complexLeray_comm_laplacian (q : Space) (z : ComplexSpace) :
    complexLeray q ((-((q ⬝ᵥ q : ℝ) : ℂ)) • z) =
      (-((q ⬝ᵥ q : ℝ) : ℂ)) • complexLeray q z :=
  complexLeray_comm_multiplier q _ z

/-- The pressure part of a Fourier coefficient is exactly `(I - P(k))` of
it, and it is a Fourier gradient `c k` with the explicit pressure amplitude
`c = (z · k)/|k|²`. -/
theorem pressure_part_eq (q : Space) (z : ComplexSpace) :
    z - complexLeray q z =
      (bdot z (freqC q) / ((q ⬝ᵥ q : ℝ) : ℂ)) • freqC q := by
  rw [complexLeray_formula]
  abel

/-- Uniqueness of the Helmholtz-Hodge splitting at one nonzero frequency:
if `z = w + c k` with `w` transverse, then `w = P(k) z` and `c` is the
pressure amplitude `(z · k)/|k|²`. -/
theorem helmholtz_unique {q : Space} (hq : q ≠ 0) (z w : ComplexSpace)
    (c : ℂ) (hw : bdot w (freqC q) = 0) (hz : z = w + c • freqC q) :
    w = complexLeray q z ∧
      c = bdot z (freqC q) / ((q ⬝ᵥ q : ℝ) : ℂ) := by
  have hne : ((q ⬝ᵥ q : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast dot_self_ne_zero hq
  subst hz
  refine ⟨?_, ?_⟩
  · rw [map_add, complexLeray_kills_gradient hq, add_zero,
      complexLeray_eq_self_of_transverse q w hw]
  · rw [bdot_add_left, hw, zero_add, bdot_smul_left, bdot_freqC_self,
      mul_div_assoc, div_self hne, mul_one]

end Navier.ZetaForcing
