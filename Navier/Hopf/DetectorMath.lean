import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Exact controls for a vortex detector. The saddle is a phase-zero
kinematic model, not a solution of the fluid equations. -/
namespace Navier.Hopf.DetectorMath

/-- Sharp squared separation of opposite branches of xy=t (t>0). -/
theorem saddle_gap_positive (t x y u v : ℝ)
    (ht : 0 < t) (hx : 0 < x) (hu : 0 < u)
    (hxy : x*y=t) (huv : u*v=t) :
    8*t ≤ (x+u)^2+(y+v)^2 := by
  have hid : (x*u)*((x+u)*(y+v)-4*t) = t*(x-u)^2 := by
    linear_combination (x*u+u^2)*hxy + (x*u+x^2)*huv
  have h : 0 ≤ (x+u)*(y+v)-4*t := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos hx hu)
    rw [hid]
    positivity
  nlinarith [sq_nonneg (x+u-(y+v))]

/-- Reversing y turns the t<0 saddle into the t>0 saddle without altering
squared distances. Here coordinates are the magnitudes of each branch. -/
theorem saddle_gap (t x y u v : ℝ)
    (ht : t ≠ 0) (hx : 0 < x) (hu : 0 < u)
    (hxy : x*y=t) (huv : u*v=t) :
    8*|t| ≤ (x+u)^2+(y+v)^2 := by
  rcases lt_or_gt_of_ne ht with hn | hp
  · rw [abs_of_neg hn]
    have h := saddle_gap_positive (-t) x (-y) u (-v) (neg_pos.mpr hn) hx hu
      (by linear_combination -hxy) (by linear_combination -huv)
    nlinarith
  · rw [abs_of_pos hp]
    exact saddle_gap_positive t x y u v hp hx hu hxy huv

theorem saddle_gap_attained (t : ℝ) (ht : t ≠ 0) :
    ∃ x y : ℝ, 0 < x ∧ x*y=t ∧ (x+x)^2+(y+y)^2=8*|t| := by
  rcases lt_or_gt_of_ne ht with hn | hp
  · have hs := Real.sq_sqrt (le_of_lt (neg_pos.mpr hn))
    refine ⟨Real.sqrt (-t), -Real.sqrt (-t), Real.sqrt_pos.2 (neg_pos.mpr hn), ?_, ?_⟩
    · nlinarith
    · rw [abs_of_neg hn]
      nlinarith
  · have hs := Real.sq_sqrt (le_of_lt hp)
    refine ⟨Real.sqrt t, Real.sqrt t, Real.sqrt_pos.2 hp, ?_, ?_⟩
    · nlinarith
    · rw [abs_of_pos hp]
      nlinarith

/-- A strict sign decision for a signed scalar diagnostic with a certified
total absolute error. Zero or equality with the budget is unresolved. -/
theorem polarity_of_margin (trueValue estimate ε : ℝ)
    (herr : |trueValue-estimate| ≤ ε) :
    (ε < estimate → 0 < trueValue) ∧ (estimate < -ε → trueValue < 0) := by
  rw [abs_le] at herr
  exact ⟨fun h => by linarith [herr.1],fun h => by linarith [herr.2]⟩

/-- Geometry: projected tangency is not a three-dimensional collision.
The projected curve (s,s²-t) crosses the projected x-axis when s²=t,
whereas the two space curves have a constant nonzero z-separation. -/
def liftedAxis (s : ℝ) : ℝ × ℝ × ℝ := (s,0,1)
def parabola (t s : ℝ) : ℝ × ℝ × ℝ := (s,s^2-t,0)
def imagePlane (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (p.1,p.2.1)

theorem lifted_pair_separated (t s r : ℝ) : liftedAxis s ≠ parabola t r := by
  intro h
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  norm_num [liftedAxis,parabola] at hz

theorem projected_crossing_iff (t s r : ℝ) :
    imagePlane (liftedAxis s) = imagePlane (parabola t r) ↔ s=r ∧ r^2=t := by
  simp only [imagePlane, liftedAxis, parabola, Prod.mk.injEq]
  rw [eq_comm (a := (0 : ℝ)), sub_eq_zero]

theorem projection_crossings_created_without_collision (t : ℝ) (ht : 0 < t) :
    (¬ ∃ s r, imagePlane (liftedAxis s) = imagePlane (parabola (-t) r)) ∧
    (∃ l r : ℝ, l < 0 ∧ 0 < r ∧
      imagePlane (liftedAxis l) = imagePlane (parabola t l) ∧
      imagePlane (liftedAxis r) = imagePlane (parabola t r) ∧
      2*l+2*r=0) ∧
    (∀ s r, liftedAxis s ≠ parabola t r) := by
  refine ⟨?_, ?_, lifted_pair_separated t⟩
  · rintro ⟨s,r,h⟩
    have hsq := (projected_crossing_iff (-t) s r).mp h |>.2
    nlinarith [sq_nonneg r]
  · have hs := Real.sq_sqrt ht.le
    refine ⟨-Real.sqrt t,Real.sqrt t,neg_neg_of_pos (Real.sqrt_pos.2 ht),
      Real.sqrt_pos.2 ht,?_,?_,by ring⟩
    · apply (projected_crossing_iff _ _ _).mpr
      exact ⟨rfl, by nlinarith⟩
    · exact (projected_crossing_iff _ _ _).mpr ⟨rfl, hs⟩

/-- Prefix/continuum observation: a summable nonnegative magnitude
envelope controls the actual omitted tail, regardless of cancellation. -/
theorem prefix_tail (f g : ℕ → ℝ) (N : ℕ)
    (hg : Summable g) (hfg : ∀ n, |f n| ≤ g n) :
    |(∑' n, f n) - ∑ n ∈ Finset.range N, f n| ≤ ∑' n, g (n+N) := by
  have hn : Summable fun n => |f n| :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _) hfg hg
  have hf : Summable f := Summable.of_norm (by simpa [Real.norm_eq_abs] using hn)
  rw [← hf.sum_add_tsum_nat_add N]
  simp only [add_sub_cancel_left]
  have hgt : Summable (fun n => g (n+N)) := (summable_nat_add_iff N).2 hg
  simpa only [Real.norm_eq_abs] using
    (tsum_of_norm_bounded hgt.hasSum
      (fun n => show ‖f (n+N)‖ ≤ g (n+N) by simpa [Real.norm_eq_abs] using hfg (n+N)))

/-- Separately bounded finite-estimation and omitted-tail errors give a
strictly sound sign certificate for the absolutely convergent limit. -/
theorem limit_polarity (f g : ℕ → ℝ) (N : ℕ) (estimate ε : ℝ)
    (hg : Summable g) (hfg : ∀ n, |f n| ≤ g n)
    (hdiscrete : |(∑ n ∈ Finset.range N, f n)-estimate| ≤ ε) :
    (ε + (∑' n, g (n+N)) < estimate → 0 < (∑' n, f n)) ∧
    (estimate < -(ε + (∑' n, g (n+N))) → (∑' n, f n) < 0) := by
  apply polarity_of_margin
  have ht := prefix_tail f g N hg hfg
  have he := abs_add_le ((∑' n, f n) - ∑ n ∈ Finset.range N, f n)
    ((∑ n ∈ Finset.range N, f n) - estimate)
  rw [sub_add_sub_cancel] at he
  linarith

open scoped BigOperators in
/-- Perfect blindness under truncated support: unexamined coordinates
can carry any single signed mass, regardless of the observed prefix. -/
theorem arbitrary_hidden_mass (N : ℕ) (c : ℝ) :
    ∃ f : ℕ → ℝ, (∀ n < N, f n = 0) ∧ Summable f ∧ (∑' n, f n) = c := by
  refine ⟨fun n => if n=N then c else 0, ?_, (hasSum_ite_eq N c).summable, ?_⟩
  · intro n hn
    simp [Nat.ne_of_lt hn]
  · simp

#print axioms prefix_tail
#print axioms limit_polarity
#print axioms arbitrary_hidden_mass
#print axioms saddle_gap_positive
#print axioms saddle_gap
#print axioms saddle_gap_attained
#print axioms polarity_of_margin
#print axioms liftedAxis
#print axioms parabola
#print axioms imagePlane
#print axioms lifted_pair_separated
#print axioms projected_crossing_iff
#print axioms projection_crossings_created_without_collision
end Navier.Hopf.DetectorMath
