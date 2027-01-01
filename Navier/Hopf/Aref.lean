import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aref's reduced two-filament approach law (Navier/Hopf, part 2)

Lane HOPFNAV-1214B. H. Aref's reduced ODE for a pair of approaching
anti-parallel flux tubes, `ḋ = −c/d` with `c > 0`, integrates to
`d(t)² = d₀² − 2 c t`: the separation reaches zero at the finite time
`T = d₀²/(2c)`, the speed `|ḋ| = c/d` blows up there, while the displacement
stays bounded by `d₀` — Aref's "finite-time infinite speed with bounded
displacement" signature for reconnection.

**Carrier status.** The lane brief cites this reduced ODE as "already in
navier" with a module to cite. Measured: no such module exists —
`git grep -i 'aref'` across navier, hodge, reality, quantum, polya, fermat
returns only "rarefaction"/"reference" substring hits, and
`estate-lean-search.py` finds no point-vortex-pair ODE declaration. This
module is therefore the estate carrier for the law, named
`Navier.Hopf.Aref`, and `Navier/Hopf/Reconnection.lean` consumes it.

Everything here is elementary real calculus over the explicit solution
`sep c d₀ t = √(d₀² − 2ct)`: collision at `T`, positivity before `T`,
the ODE identity `d' = −c/d` on `[0, T)`, unbounded speed, bounded
displacement, and uniqueness of the event time in the window.
-/

set_option autoImplicit false

noncomputable section

namespace Navier.Hopf.Aref

variable {c d₀ : ℝ}

/-- Collision time of the reduced approach law: `T = d₀² / (2c)`. -/
def Tcol (c d₀ : ℝ) : ℝ := d₀ ^ 2 / (2 * c)

/-- Explicit solution of `ḋ = −c/d` with `d(0) = d₀ > 0`:
`d(t) = √(d₀² − 2ct)`, valid (real, positive) for `t < T`. -/
def sep (c d₀ : ℝ) (t : ℝ) : ℝ := Real.sqrt (d₀ ^ 2 - 2 * c * t)

/-- The argument of `sep` is positive exactly before the collision time. -/
theorem arg_pos (hc : (0 : ℝ) < c) (hd₀ : 0 < d₀) {t : ℝ} (ht : t < Tcol c d₀) :
    0 < d₀ ^ 2 - 2 * c * t := by
  have h : t * (2 * c) < d₀ ^ 2 := by
    have h' : t < d₀ ^ 2 / (2 * c) := ht
    exact (lt_div_iff₀ (by positivity)).mp h'
  nlinarith

theorem sep_pos (hc : (0 : ℝ) < c) (hd₀ : 0 < d₀) {t : ℝ} (ht : t < Tcol c d₀) :
    0 < sep c d₀ t := Real.sqrt_pos.mpr (arg_pos hc hd₀ ht)

/-- The integrated law: `d(t)² = d₀² − 2ct` on `[0, T]`. -/
theorem sep_sq (hc : (0 : ℝ) < c) (hd₀ : 0 < d₀) {t : ℝ} (ht : t ≤ Tcol c d₀) :
    sep c d₀ t ^ 2 = d₀ ^ 2 - 2 * c * t := by
  have harg : 0 ≤ d₀ ^ 2 - 2 * c * t := by
    have h' : t ≤ d₀ ^ 2 / (2 * c) := ht
    have := (le_div_iff₀ (by positivity)).mp h'
    nlinarith
  show Real.sqrt (d₀ ^ 2 - 2 * c * t) ^ 2 = d₀ ^ 2 - 2 * c * t
  rw [Real.sq_sqrt harg]

/-- Collision: the separation reaches zero exactly at `T`. -/
theorem sep_collide (hc : (0 : ℝ) < c) (hd₀ : 0 < d₀) : sep c d₀ (Tcol c d₀) = 0 := by
  have harg : d₀ ^ 2 - 2 * c * (d₀ ^ 2 / (2 * c)) = 0 := by
    field_simp [show (2 : ℝ) * c ≠ 0 by linarith]
    ring
  show Real.sqrt (d₀ ^ 2 - 2 * c * (d₀ ^ 2 / (2 * c))) = 0
  rw [harg, Real.sqrt_zero]

/-- **The reduced ODE.** On the open interval `[0, T)` the explicit solution
satisfies Aref's law `ḋ = −c/d`: the speed is finite while the filaments are
apart. -/
theorem hasDerivAt_sep (hc : (0 : ℝ) < c) (hd₀ : 0 < d₀) {t : ℝ} (ht : t < Tcol c d₀) :
    HasDerivAt (sep c d₀) (-c / sep c d₀ t) t := by
  have harg : 0 < d₀ ^ 2 - 2 * c * t := arg_pos hc hd₀ ht
  have h1 : HasDerivAt (fun s : ℝ => 2 * c * s) (2 * c * 1) t :=
    (hasDerivAt_id t).const_mul (2 * c)
  rw [mul_one] at h1
  have hd : HasDerivAt (fun s : ℝ => d₀ ^ 2 - 2 * c * s) (0 - 2 * c) t :=
    ((hasDerivAt_const t (d₀ ^ 2)).sub h1)
  have hsqrt :
      HasDerivAt (sep c d₀) ((0 - 2 * c) / (2 * Real.sqrt (d₀ ^ 2 - 2 * c * t))) t :=
    hd.sqrt (ne_of_gt harg)
  have hev :
      (-c / sep c d₀ t : ℝ) = (0 - 2 * c) / (2 * Real.sqrt (d₀ ^ 2 - 2 * c * t)) := by
    show -c / Real.sqrt (d₀ ^ 2 - 2 * c * t) =
      (0 - 2 * c) / (2 * Real.sqrt (d₀ ^ 2 - 2 * c * t))
    field_simp [ne_of_gt harg]
    ring
  rw [← hev] at hsqrt
  exact hsqrt

/-- **Finite-time infinite speed.** For every bound `M` there is a time
`t < T` where the speed `c/d(t)` exceeds `M`: the approach law accelerates
without bound as `t → T⁻`. -/
theorem speed_unbounded (hc : (0 : ℝ) < c) (hd₀ : 0 < d₀) (M : ℝ) :
    ∃ t < Tcol c d₀, M < c / sep c d₀ t := by
  by_cases hM : M < 0
  · refine ⟨0, ?_, ?_⟩
    · show 0 < d₀ ^ 2 / (2 * c)
      exact div_pos (by nlinarith) (by positivity)
    · have hsep : sep c d₀ 0 = d₀ := by
        show Real.sqrt (d₀ ^ 2 - 2 * c * 0) = d₀
        rw [mul_zero, sub_zero, Real.sqrt_sq (le_of_lt hd₀)]
      have hpos : 0 < c / sep c d₀ 0 := by
        rw [hsep]; positivity
      linarith
  · have hM0 : 0 ≤ M := by linarith
    -- pick the time where d(t)² = (c/(M+1))²/2, strictly inside the window
    have hη : 0 < c / (M + 1) := by positivity
    set η := c / (M + 1) with hηdef
    set t := (d₀ ^ 2 - η ^ 2 / 2) / (2 * c) with htdef
    have h2c : (2 : ℝ) * c ≠ 0 := by linarith
    have hη2 : 0 < η ^ 2 := by nlinarith
    refine ⟨t, ?_, ?_⟩
    · show (d₀ ^ 2 - η ^ 2 / 2) / (2 * c) < d₀ ^ 2 / (2 * c)
      refine (div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_
      nlinarith
    · have hcanon : 2 * c * t = d₀ ^ 2 - η ^ 2 / 2 := by
        rw [htdef, mul_comm (2 * c) _, div_mul_cancel₀ _ h2c]
      have harg : 0 < d₀ ^ 2 - 2 * c * t := by
        rw [hcanon]
        nlinarith [sq_pos_of_ne_zero (show (η : ℝ) ≠ 0 by linarith)]
      have hlt : d₀ ^ 2 - 2 * c * t < η ^ 2 := by
        rw [hcanon]
        nlinarith [sq_pos_of_ne_zero (show (η : ℝ) ≠ 0 by linarith)]
      have hpos : 0 < sep c d₀ t := Real.sqrt_pos.mpr harg
      have hs2 : sep c d₀ t < η := by
        have h2 : Real.sqrt (d₀ ^ 2 - 2 * c * t) < Real.sqrt (η ^ 2) :=
          Real.sqrt_lt_sqrt (by nlinarith) hlt
        rw [Real.sqrt_sq (le_of_lt hη)] at h2
        exact h2
      have hce : c / η = M + 1 := by
        rw [hηdef]
        field_simp
      have hd : c / η < c / sep c d₀ t := by
        refine (div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_
        nlinarith
      linarith

/-- **Bounded displacement.** On the whole window `[0, T]` the separation
never moves further than `d₀` from its start. -/
theorem displacement_bounded (hc : (0 : ℝ) < c) (hd₀ : 0 < d₀) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Tcol c d₀)) :
    |sep c d₀ t - sep c d₀ 0| ≤ d₀ := by
  have h0 : sep c d₀ 0 = d₀ := by
    show Real.sqrt (d₀ ^ 2 - 2 * c * 0) = d₀
    rw [mul_zero, sub_zero, Real.sqrt_sq (le_of_lt hd₀)]
  rw [h0]
  have ht' : t ≤ d₀ ^ 2 / (2 * c) := ht.2
  have htT : t * (2 * c) ≤ d₀ ^ 2 := (le_div_iff₀ (by positivity)).mp ht'
  have hs : 0 ≤ sep c d₀ t := Real.sqrt_nonneg _
  have hs2 : sep c d₀ t ≤ d₀ := by
    have h : Real.sqrt (d₀ ^ 2 - 2 * c * t) ≤ Real.sqrt (d₀ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [ht.1])
    rw [Real.sqrt_sq (le_of_lt hd₀)] at h
    exact h
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- **Unique event time.** Inside the window `[0, T]` the separation vanishes
at exactly one time, `T` itself: the reconnection can be admitted only there,
and that is precisely where `speed_unbounded` puts the infinite speed. -/
theorem event_time_unique (hc : (0 : ℝ) < c) (hd₀ : 0 < d₀) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Tcol c d₀)) : sep c d₀ t = 0 ↔ t = Tcol c d₀ := by
  constructor
  · intro hz
    have harg : d₀ ^ 2 - 2 * c * t ≤ 0 := by
      by_contra hp
      have hp' : 0 < d₀ ^ 2 - 2 * c * t := by linarith
      have h' : 0 < sep c d₀ t := Real.sqrt_pos.mpr hp'
      linarith
    have ht' : t ≤ d₀ ^ 2 / (2 * c) := ht.2
    have htT : t * (2 * c) ≤ d₀ ^ 2 := (le_div_iff₀ (by positivity)).mp ht'
    show t = d₀ ^ 2 / (2 * c)
    have hpos : (0 : ℝ) < 2 * c := by positivity
    refine le_antisymm ?_ ?_
    · exact (le_div_iff₀ hpos).mpr (by nlinarith)
    · exact (div_le_iff₀ hpos).mpr (by nlinarith)
  · intro h
    rw [h]
    exact sep_collide hc hd₀

end Navier.Hopf.Aref
