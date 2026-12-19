module

public import Navier.Analysis.TwistedStarStrain
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace Navier.Analysis.SixRayShear

/-- Golden ratio in the six-ray observation layout. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5)/2

/-- Calibrated direction coefficient of the xy+ ray for a pure xy shear.
Off-diagonal strain entries are a/2, so nᵀSn has coefficient φ/(1+φ²). -/
noncomputable def rayGain : ℝ := phi / (1 + phi^2)

noncomputable def leakage (yplus yminus : ℝ) : ℝ :=
  Real.sqrt 5 / 4 * (yplus-yminus)

theorem ray_gain_exact : rayGain = 1/Real.sqrt 5 := by
  have h0 : 0 < Real.sqrt (5:ℝ) := by positivity
  have h : (Real.sqrt (5:ℝ))^2 = 5 := Real.sq_sqrt (by norm_num)
  have hd : 1 + phi^2 ≠ 0 := by positivity
  unfold rayGain
  apply (div_eq_div_iff hd h0.ne').2
  unfold phi
  nlinarith

/-- The antisymmetric ray pair removes a common additive calibration bias. -/
theorem pure_shear_readback (a b : ℝ) :
    leakage (b+rayGain*a) (b-rayGain*a) = a/2 := by
  rw [ray_gain_exact]
  unfold leakage
  have h : Real.sqrt (5:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem calibrated_error_exact (a b ep em : ℝ) :
    leakage (b+rayGain*a+ep) (b-rayGain*a+em) - a/2 =
      Real.sqrt 5 / 4 * (ep-em) := by
  have hb := pure_shear_readback a b
  unfold leakage at hb ⊢
  linear_combination hb

theorem box_noise_guard (a b ep em ε : ℝ)
    (hp : |ep| ≤ ε) (hm : |em| ≤ ε) :
    |leakage (b+rayGain*a+ep) (b-rayGain*a+em) - a/2| ≤
      Real.sqrt 5 / 2 * ε := by
  rw [calibrated_error_exact, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 5 / 4)]
  calc
    Real.sqrt 5 / 4 * |ep-em| ≤ Real.sqrt 5 / 4 * (|ep|+|em|) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [sub_eq_add_neg] using abs_add_le ep (-em)
    _ ≤ Real.sqrt 5 / 4 * (ε + ε) :=
      mul_le_mul_of_nonneg_left (add_le_add hp hm) (by positivity)
    _ = _ := by ring

theorem certified_acceptance (a b ep em ε budget : ℝ)
    (hp : |ep| ≤ ε) (hm : |em| ≤ ε)
    (hs : |leakage (b+rayGain*a+ep) (b-rayGain*a+em)| + Real.sqrt 5 / 2 * ε ≤ budget) :
    |a/2| ≤ budget := by
  have h := box_noise_guard a b ep em ε hp hm
  have hu : |a/2| ≤
      |leakage (b+rayGain*a+ep) (b-rayGain*a+em)| +
      |leakage (b+rayGain*a+ep) (b-rayGain*a+em) - a/2| := by
    simpa [abs_sub_comm, add_comm] using
      (abs_sub_le (a/2) (leakage (b+rayGain*a+ep) (b-rayGain*a+em)) 0)
  linarith

#print axioms ray_gain_exact
#print axioms pure_shear_readback
#print axioms calibrated_error_exact
#print axioms box_noise_guard
#print axioms certified_acceptance
end Navier.Analysis.SixRayShear
