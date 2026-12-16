import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Constant forcing in diagonal linear Stokes modes

In an orthonormal basis diagonalizing a nonnegative Hodge Laplacian, a real
modal coefficient solves `u' = f - ν λ u`. This module certifies its
harmonic response, dissipative response and stationary solvability on the
coefficient carrier. It does not claim that a nonlinear solution has this
uncoupled evolution, or that any given discretization is diagonalizable.
-/

namespace Navier.Analysis.StokesHarmonicForcing

/-- Harmonic mode response. Viscosity drops out; signed forcing accumulates. -/
theorem harmonic_hasDerivAt (u₀ f t : ℝ) :
    HasDerivAt (fun s : ℝ => u₀ + f * s) f t := by
  simpa using ((hasDerivAt_id t).const_mul f).const_add u₀

/-- Response around the stationary coefficient for a nonzero decay rate. -/
noncomputable def relaxing (a f u₀ t : ℝ) : ℝ :=
    f / a + (u₀ - f / a) * Real.exp (-a * t)

theorem relaxing_zero (a f u₀ : ℝ) : relaxing a f u₀ 0 = u₀ := by
  simp [relaxing]

theorem relaxing_hasDerivAt (a f u₀ t : ℝ) (ha : a ≠ 0) :
    HasDerivAt (relaxing a f u₀) (f - a * relaxing a f u₀ t) t := by
  have h := ((hasDerivAt_id t).const_mul (-a)).exp
  have h' := (h.const_mul (u₀ - f / a)).const_add (f / a)
  have he : (u₀ - f / a) * (Real.exp (-a * t) * (-a * 1)) =
      f - a * relaxing a f u₀ t := by
    unfold relaxing
    field_simp
    ring
  rw [← he]
  exact h'

/-- Exact decay of deviations from the selected stationary coefficient. -/
theorem relaxing_residual_exact (a f u₀ t : ℝ) :
    |relaxing a f u₀ t - f / a| = |u₀ - f / a| * Real.exp (-a * t) := by
  unfold relaxing
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]

theorem relaxing_strict_damping (a f u₀ t : ℝ)
    (ha : 0 < a) (ht : 0 < t) (h : u₀ ≠ f / a) :
    |relaxing a f u₀ t - f / a| < |u₀ - f / a| := by
  rw [relaxing_residual_exact]
  apply mul_lt_of_lt_one_right (abs_pos.mpr (sub_ne_zero.mpr h))
  rw [Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos ha) ht

/-- On a diagonal coefficient carrier, stationary data exist exactly when the
forcing vanishes on every zero eigenvalue. No inverse at the zero modes is
implied; each of their stationary coefficients is free. -/
theorem stationary_iff_harmonic_forcing_zero {ι : Type*}
    (ν : ℝ) (hν : 0 < ν) (lam f : ι → ℝ) :
    (∃ u : ι → ℝ, ∀ i, ν * lam i * u i = f i) ↔ (∀ i, lam i = 0 → f i = 0) := by
  classical
  constructor
  · rintro ⟨u, hu⟩ i hi
    simpa [hi] using (hu i).symm
  · intro hf
    refine ⟨fun i => if lam i = 0 then 0 else f i / (ν * lam i), ?_⟩
    intro i
    by_cases hi : lam i = 0
    · simp [hi, hf i hi]
    · simp only [ite_eq_right hi]
      field_simp [mul_ne_zero hν.ne' hi]

#print axioms harmonic_hasDerivAt
#print axioms relaxing_zero
#print axioms relaxing_hasDerivAt
#print axioms relaxing_residual_exact
#print axioms relaxing_strict_damping
#print axioms stationary_iff_harmonic_forcing_zero

end Navier.Analysis.StokesHarmonicForcing
