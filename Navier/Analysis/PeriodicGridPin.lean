import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

namespace Navier.Analysis.PeriodicGridPin

variable {d : Type*} [Fintype d]

noncomputable def gridPoint (N : d → ℕ) (j : d → ℤ) : UnitAddTorus d :=
  fun i => ((j i : ℝ) / (N i : ℝ) : ℝ)

theorem one_factor (N : ℕ) [NeZero N] (k j : ℤ) :
    fourier (T := (1 : ℝ)) k (((j : ℝ) / N : ℝ) : UnitAddCircle) =
      ZMod.stdAddChar (((k * j : ℤ) : ZMod N)) := by
  rw [fourier_coe_apply, ZMod.stdAddChar_coe]
  push_cast
  simp only [div_one]
  ring_nf

/-- The same Mathlib product character used by Navier on the unit torus,
sampled at a rectangular grid of signed rational representatives. -/
theorem periodic_sample_product (N : d → ℕ) [∀ i, NeZero (N i)] (k j : d → ℤ) :
    UnitAddTorus.mFourier k (gridPoint N j) =
      ∏ i, ZMod.stdAddChar (((k i * j i : ℤ) : ZMod (N i))) := by
  change (∏ i, fourier (k i) (((j i : ℝ) / N i : ℝ) : UnitAddCircle)) = _
  exact Finset.prod_congr rfl (fun i _ => one_factor (N i) (k i) (j i))

theorem periodic_sample_axis [DecidableEq d] (N : d → ℕ) [∀ i, NeZero (N i)] (k : d → ℤ) (i : d) :
    UnitAddTorus.mFourier k (gridPoint N (Pi.single i 1)) =
      ZMod.stdAddChar ((k i : ℤ) : ZMod (N i)) := by
  rw [periodic_sample_product]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hne
    simp [Pi.single_eq_of_ne hne, AddChar.map_zero_eq_one]
  · simp

/-- Exact rectangular-grid aliasing is coordinatewise congruence, including
negative Fourier indices. -/
theorem periodic_samples_eq_iff [DecidableEq d] (N : d → ℕ) [∀ i, NeZero (N i)] (k l : d → ℤ) :
    (∀ j, UnitAddTorus.mFourier k (gridPoint N j) =
      UnitAddTorus.mFourier l (gridPoint N j)) ↔
    ∀ i, k i ≡ l i [ZMOD (N i : ℤ)] := by
  constructor
  · intro h i
    have hi := h (Pi.single i 1)
    rw [periodic_sample_axis, periodic_sample_axis] at hi
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (ZMod.injective_stdAddChar hi)
  · intro h j
    rw [periodic_sample_product, periodic_sample_product]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Int.cast_mul, Int.cast_mul, (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h i)]

/-- The centered stencil annihilates a signed mode exactly when the doubled
frequency vanishes in the requested quotient. -/
theorem centered_axis_blind_iff (N : ℕ) [NeZero N] (k : ℤ) :
    ZMod.stdAddChar (k : ZMod N) - ZMod.stdAddChar (- (k : ZMod N)) = 0 ↔
      (N : ℤ) ∣ 2 * k := by
  rw [sub_eq_zero, ZMod.injective_stdAddChar.eq_iff, eq_neg_iff_add_eq_zero, ← two_mul]
  simpa only [Int.cast_mul, Int.cast_ofNat] using (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * k) N)

/-- Even-grid Nyquist is a concrete obstruction to inferring lack of physical
variation from a centered first difference: its second-difference multiplier
is -4 before division by the squared step. -/
theorem period_two_nyquist_stencils :
    ZMod.stdAddChar (1 : ZMod 2) - ZMod.stdAddChar (- (1 : ZMod 2)) = 0 ∧
      ZMod.stdAddChar (1 : ZMod 2) + ZMod.stdAddChar (- (1 : ZMod 2)) - 2 = -4 := by
  have hneg : -(1 : ZMod 2) = 1 := by decide
  rw [hneg]
  have hc : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
    change ZMod.stdAddChar (((1 : ℤ) : ZMod 2)) = -1
    rw [ZMod.stdAddChar_coe]
    convert Complex.exp_pi_mul_I using 2
    push_cast
    ring
  rw [hc]
  constructor <;> norm_num

end Navier.Analysis.PeriodicGridPin

#print axioms Navier.Analysis.PeriodicGridPin.periodic_sample_product
#print axioms Navier.Analysis.PeriodicGridPin.periodic_sample_axis
#print axioms Navier.Analysis.PeriodicGridPin.periodic_samples_eq_iff
#print axioms Navier.Analysis.PeriodicGridPin.centered_axis_blind_iff
#print axioms Navier.Analysis.PeriodicGridPin.period_two_nyquist_stencils

#print axioms Navier.Analysis.PeriodicGridPin.one_factor
