import Navier.OfficialProblem

/-! # A native classical solution cannot jump at an interior time seam
This checks full reconstructed values in a single physical frame and pressure
gauge. It does not identify changes of detector state with physical jumps or
supply regularity/breakdown witnesses. -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace Navier.Analysis.ClassicalSeamTrace

/-- Joint half-space continuity supplies a full continuous time trace away from
the initial boundary. No smoothness in negative time is needed. -/
theorem slice_continuousAt {X : Type*} [TopologicalSpace X] (U : ℝ → Space → X)
    (h : ContinuousOn (fun z : ℝ × Space => U z.1 z.2)
      (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set Space))) {T : ℝ} (hT : 0 < T) (x : Space) :
    ContinuousAt (fun t => U t x) T := by
  have hs : ContinuousOn (fun t : ℝ => U t x) (Set.Ici 0) :=
    h.comp ((continuous_id.prodMk continuous_const).continuousOn)
      (fun _ ht => ⟨ht,Set.mem_univ _⟩)
  exact (hs T hT.le).continuousAt (Ici_mem_nhds hT)

/-- Both one-sided limits of the same continuous physical trace equal its value. -/
theorem side_limits_eq_value {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℝ → X} {T : ℝ} (h : ContinuousAt f T) {left right : X}
    (hleft : Tendsto f (𝓝[Iio T] T) (𝓝 left))
    (hright : Tendsto f (𝓝[Ioi T] T) (𝓝 right)) :
    left = f T ∧ right = f T := by
  exact ⟨tendsto_nhds_unique' (nhdsWithin_Iio_neBot le_rfl) hleft
      (h.tendsto.mono_left nhdsWithin_le_nhds),
    tendsto_nhds_unique' (nhdsWithin_Ioi_neBot le_rfl) hright
      (h.tendsto.mono_left nhdsWithin_le_nhds)⟩

/-- Values here are reconstructed velocity and pressure at the same spatial point. -/
def PhysicalTrace (u : VelocityEvolution) (p : PressureEvolution) (x : Space)
    (t : ℝ) : Space × ℝ := (u t x,p t x)

/-- The sole required clause is the smoothness shared by all four official carriers. -/
theorem smooth_pair_side_limits {u : VelocityEvolution} {p : PressureEvolution}
    (hu : SmoothVelocityOnNonnegativeTime u) (hp : SmoothPressureOnNonnegativeTime p)
    {T : ℝ} (hT : 0 < T) (x : Space) {left right : Space × ℝ}
    (hleft : Tendsto (PhysicalTrace u p x) (𝓝[Iio T] T) (𝓝 left))
    (hright : Tendsto (PhysicalTrace u p x) (𝓝[Ioi T] T) (𝓝 right)) :
    left = PhysicalTrace u p x T ∧ right = PhysicalTrace u p x T := by
  apply side_limits_eq_value _ hleft hright
  exact (slice_continuousAt u hu.continuousOn hT x).prodMk
    (slice_continuousAt p hp.continuousOn hT x)

/-- A nonzero jump excludes this pair from the whole-space A/C classical carrier,
with no dependence on whether the force is zero. -/
theorem jump_excludes_wholeSpace {ν : ℝ} {f : ForceField} {u₀ : SchwartzVelocity}
    {u : VelocityEvolution} {p : PressureEvolution}
    {T : ℝ} (hT : 0 < T) (x : Space) {left right : Space × ℝ}
    (hleft : Tendsto (PhysicalTrace u p x) (𝓝[Iio T] T) (𝓝 left))
    (hright : Tendsto (PhysicalTrace u p x) (𝓝[Ioi T] T) (𝓝 right))
    (hjump : left ≠ right) : ¬ IsClassicalSolution ν f u₀ u p := by
  intro sol
  obtain ⟨hl,hr⟩ := smooth_pair_side_limits sol.velocity_smooth sol.pressure_smooth hT x hleft hright
  exact hjump (hl.trans hr.symm)

/-- A nonzero jump likewise excludes this pair from the periodic B/D carrier. -/
theorem jump_excludes_periodic {ν : ℝ} {f : ForceField} {u₀ : VelocityField}
    {u : VelocityEvolution} {p : PressureEvolution}
    {T : ℝ} (hT : 0 < T) (x : Space) {left right : Space × ℝ}
    (hleft : Tendsto (PhysicalTrace u p x) (𝓝[Iio T] T) (𝓝 left))
    (hright : Tendsto (PhysicalTrace u p x) (𝓝[Ioi T] T) (𝓝 right))
    (hjump : left ≠ right) : ¬ IsPeriodicClassicalSolution ν f u₀ u p := by
  intro sol
  obtain ⟨hl,hr⟩ := smooth_pair_side_limits sol.velocity_smooth sol.pressure_smooth hT x hleft hright
  exact hjump (hl.trans hr.symm)

end Navier.Analysis.ClassicalSeamTrace
