import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-!
# The Aref collapse as a reduced ODE theorem

**Consumer / program position.** Lane NVX-1214-COLLIDE, item (3) of the vortex-collapse program.
Aref's 1979 symmetric four-vortex configuration collapses in finite time; the classical reduction
sends the pair separation to the one-dimensional ODE `ḋ = -c/d` (the reduction is cited as classical,
Aref 1979; what is BUILT here is the reduced model and its exact solution).

**Content (a real-variable theorem about the reduced model).** For `c > 0`, `d₀ > 0`, define
`d(t) = √(d₀² − 2c t)` on the life-span `t < T := d₀² / (2c)`. Then, as a function on `[0, T)`:
  * `d` solves `ḋ = -c/d` (`aref_odesol`);
  * `d(0) = d₀`, `d(t) > 0` for `t < T`, and `d(T) = 0` (collision at the finite time `T`);
  * the speed `|ḋ| = c/d` equals `c/√(2c(T−t))` (`aref_speed_form`) and is **unbounded** near `T`
    (`aref_speed_unbounded`: for every bound there is a time `t < T` exceeding it) — infinite speed
    at a finite point;
  * yet the displacement is bounded: `0 ≤ d(t) ≤ d₀` (`aref_displacement_bounded`), so the collapse
    travels a finite distance `d₀` before reaching the point `T`.

**Honesty of the claim.** This is a complete theorem about the reduced point-vortex ODE, NOT a
Navier–Stokes blowup statement. `aref_domain_exit` records only that `T` is the maximal life-span:
the reduced ODE lives on `d > 0` and `d(T) = 0`, so the solution leaves that domain at `T`. No
continuation past `T`, and no nonuniqueness, is asserted — that is the named consequence.
-/

set_option autoImplicit false
noncomputable section

namespace Navier.Vortex.Aref

/-- Collision time `T = d₀² / (2c)` for the reduced collapse ODE with `c ≠ 0`. -/
def collTime (d₀ c : ℝ) : ℝ := d₀ ^ 2 / (2 * c)

/-- The reduced separation `d(t) = √(d₀² − 2c t)`, defined for all `t` but a genuine (positive)
separation exactly on the life-span `t < collTime d₀ c`. -/
def d (d₀ c : ℝ) (t : ℝ) : ℝ := Real.sqrt (d₀ ^ 2 - 2 * c * t)

theorem arg_eq (d₀ c t : ℝ) (hc : c ≠ 0) :
    d₀ ^ 2 - 2 * c * t = 2 * c * (collTime d₀ c - t) := by
  rw [collTime]; field_simp [hc]

theorem collTime_pos (d₀ c : ℝ) (hc : 0 < c) (hd0 : 0 < d₀) : 0 < collTime d₀ c := by
  rw [collTime]
  exact div_pos (pow_pos hd0 2) (by positivity)

theorem arg_pos (d₀ c t : ℝ) (hc : 0 < c) (hd0 : 0 < d₀) (ht : t < collTime d₀ c) :
    0 < d₀ ^ 2 - 2 * c * t := by
  rw [arg_eq d₀ c t hc.ne']; nlinarith

theorem d_pos (d₀ c t : ℝ) (hc : 0 < c) (hd0 : 0 < d₀) (ht : t < collTime d₀ c) :
    0 < d d₀ c t :=
  Real.sqrt_pos.mpr (arg_pos d₀ c t hc hd0 ht)

/-- Initial condition `d(0) = d₀`. -/
theorem d_zero (d₀ c : ℝ) (hc : 0 < c) (hd0 : 0 < d₀) : d d₀ c 0 = d₀ := by
  have h : d₀ ^ 2 - 2 * c * 0 = d₀ ^ 2 := by ring
  rw [d, h, Real.sqrt_sq (le_of_lt hd0)]

/-- Collision: `d(collTime) = 0`. -/
theorem d_collide (d₀ c : ℝ) (hc : 0 < c) (hd0 : 0 < d₀) : d d₀ c (collTime d₀ c) = 0 := by
  have h : d₀ ^ 2 - 2 * c * collTime d₀ c = 0 := by
    rw [collTime]; field_simp [hc.ne']; ring
  rw [d, h, Real.sqrt_zero]

/-- **The reduced ODE `ḋ = -c/d`.** On the life-span the separation solves `d'(t) = -c / d(t)`. -/
theorem aref_odesol (d₀ c t : ℝ) (hc : 0 < c) (hd0 : 0 < d₀) (ht : t < collTime d₀ c) :
    HasDerivAt (fun s => d d₀ c s) (-c / d d₀ c t) t := by
  have hu : 0 < d₀ ^ 2 - 2 * c * t := arg_pos d₀ c t hc hd0 ht
  have h1 : HasDerivAt (fun s : ℝ => 2 * c * s) (2 * c) t := by
    simpa using HasDerivAt.const_mul (2 * c) (hasDerivAt_id t)
  have hinner : HasDerivAt (fun s : ℝ => d₀ ^ 2 - 2 * c * s) (-2 * c) t := by
    convert HasDerivAt.sub (hasDerivAt_const t (d₀ ^ 2)) h1 using 2
    <;> simp [Pi.sub_apply, sub_eq_add_neg]
    <;> ring
  have hval : (1 / (2 * Real.sqrt (d₀ ^ 2 - 2 * c * t))) * (-2 * c)
      = -c / d d₀ c t := by
    rw [d]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hu), show (2 : ℝ) ≠ 0 by norm_num]
    try ring
  have Hc :
      HasDerivAt (fun s => d d₀ c s)
        ((1 / (2 * Real.sqrt (d₀ ^ 2 - 2 * c * t))) * (-2 * c)) t := by
    convert (Real.hasDerivAt_sqrt (ne_of_gt hu) ).comp t hinner using 2
    <;> simp only [Function.comp_apply, d]
    <;> field_simp [ne_of_gt (Real.sqrt_pos.mpr hu), show (2 : ℝ) ≠ 0 by norm_num]
    <;> ring
  rw [hval] at Hc
  exact Hc

/-- `d(t)² = d₀² − 2c t`: the exact integral of the reduced ODE. -/
theorem d_sq (d₀ c t : ℝ) (hc : 0 < c) (hd0 : 0 < d₀) (ht : t < collTime d₀ c) :
    d d₀ c t ^ 2 = d₀ ^ 2 - 2 * c * t :=
  Real.sq_sqrt (le_of_lt (arg_pos d₀ c t hc hd0 ht))

/-- The speed `c / d(t) = c / √(2c (T − t))`: the finite-point singularity form. -/
theorem aref_speed_form (d₀ c t : ℝ) (hc : 0 < c) (hd0 : 0 < d₀) (ht : t < collTime d₀ c) :
    c / d d₀ c t = c / Real.sqrt (2 * c * (collTime d₀ c - t)) := by
  rw [← arg_eq d₀ c t hc.ne', d]

/-- **Unbounded speed near the finite collision time.** For every bound `N` there is a time
`0 ≤ t < T` at which the speed `c / d(t)` exceeds it: the collapse reaches infinite speed at the
finite point `T`. -/
theorem aref_speed_unbounded (d₀ c : ℝ) (hc : 0 < c) (hd0 : 0 < d₀) :
    ∀ N : ℝ, ∃ t : ℝ, 0 ≤ t ∧ t < collTime d₀ c ∧ N < c / d d₀ c t := by
  intro N
  set T := collTime d₀ c with hTdef
  have hT : 0 < T := collTime_pos d₀ c hc hd0
  set M := |N| + 1 + c / d₀ with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  have hNM : N < M := by
    rw [hMdef]
    have hcd : (0 : ℝ) < c / d₀ := div_pos hc hd0
    linarith [le_abs_self N]
  set ε := min (T / 2) (c / (2 * M ^ 2)) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  have hεT : ε < T := by linarith [min_le_left (T / 2) (c / (2 * M ^ 2))]
  have hεM : ε ≤ c / (2 * M ^ 2) := min_le_right (T / 2) (c / (2 * M ^ 2))
  use T - ε
  refine ⟨by linarith, by linarith, ?_⟩
  have hd : d d₀ c (T - ε) = Real.sqrt (2 * c * ε) := by
    show Real.sqrt (d₀ ^ 2 - 2 * c * (T - ε)) = Real.sqrt (2 * c * ε)
    have harg : d₀ ^ 2 - 2 * c * (T - ε) = 2 * c * ε := by
      rw [arg_eq d₀ c (T - ε) hc.ne', hTdef]
      ring
    rw [harg]
  rw [hd]
  have h2 : 2 * c * ε ≤ c ^ 2 / M ^ 2 := by
    have := mul_le_mul_of_nonneg_left hεM (le_of_lt hc)
    field_simp at this ⊢; nlinarith
  have hsq : Real.sqrt (2 * c * ε) ≤ c / M :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by rw [div_pow]; exact h2⟩
  have hpos : 0 < Real.sqrt (2 * c * ε) := Real.sqrt_pos.mpr (by positivity)
  have hMsq : M * Real.sqrt (2 * c * ε) ≤ M * (c / M) :=
    mul_le_mul_of_nonneg_left hsq (le_of_lt hM)
  have hMc : M * (c / M) = c := by field_simp [hM.ne']; try ring
  have hMsc : M * Real.sqrt (2 * c * ε) ≤ c := by linarith [hMsq, hMc]
  have hMle : M ≤ c / Real.sqrt (2 * c * ε) := by
    have h1 : M * Real.sqrt (2 * c * ε) * (Real.sqrt (2 * c * ε))⁻¹
        ≤ c * (Real.sqrt (2 * c * ε))⁻¹ :=
      mul_le_mul_of_nonneg_right hMsc (by positivity)
    have h2 : M * Real.sqrt (2 * c * ε) * (Real.sqrt (2 * c * ε))⁻¹ = M :=
      by field_simp [hpos.ne']
    have h3 : c * (Real.sqrt (2 * c * ε))⁻¹ = c / Real.sqrt (2 * c * ε) :=
      by rw [div_eq_mul_inv]
    rw [h2, h3] at h1
    exact h1
  linarith [hMle, hNM]

/-- **Finite displacement.** The collapse travels at most `d₀`: `0 ≤ d(t) ≤ d₀` on the life-span. -/
theorem aref_displacement_bounded (d₀ c t : ℝ) (hc : 0 < c) (hd0 : 0 < d₀)
    (ht0 : 0 ≤ t) (ht : t < collTime d₀ c) : 0 ≤ d d₀ c t ∧ d d₀ c t ≤ d₀ := by
  constructor
  · exact le_of_lt (d_pos d₀ c t hc hd0 ht)
  · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    show d₀ ^ 2 - 2 * c * t ≤ d₀ ^ 2
    nlinarith [mul_nonneg (le_of_lt hc) ht0]

/-- Named consequence (NOT a continuation claim): past `T` the reduced separation argument is
negative, so `d` leaves the physical domain `d > 0` at `T`. -/
theorem aref_domain_exit (d₀ c : ℝ) (hc : 0 < c) (hd0 : 0 < d₀) (ε : ℝ) (hε : 0 < ε) :
    ¬ (0 < d₀ ^ 2 - 2 * c * (collTime d₀ c + ε)) := by
  intro h
  have hcol : 2 * c * collTime d₀ c = d₀ ^ 2 := by
    rw [collTime]; field_simp [hc.ne']
  nlinarith

end Navier.Vortex.Aref
