import Navier.Analysis.RestartPaste

/-! Lift exact local chart compatibility to the physical global overlap
required by the native whole-space, unforced restart theorem. Frame maps are
isometries in the transported metric, not claims of invariance under
arbitrary Euclidean re-projection. The local strip is a separate input. -/

namespace Navier.Analysis.RestartChartAdmissibility

open Navier
open Navier.Breakdown
open Navier.Analysis.CriticalControlDecomposition
open Navier.Analysis.RestartPaste

theorem physical_defect_in_frame (F : Space ≃ₗᵢ[ℝ] Space) (u w : Space) :
    ‖F u - F w‖ = ‖u-w‖ := by
  rw [← map_sub, F.norm_map]

theorem chart_cover_agreement {I : Type*} (charts : I → Set Space)
    (cover : ∀ x, ∃ i, x ∈ charts i)
    (frame : I → Space → Space ≃ₗᵢ[ℝ] Space)
    (u w : VelocityField) (p q : Space → ℝ)
    (h : ∀ i x, x ∈ charts i → frame i x (u x) = frame i x (w x) ∧ p x = q x) :
    u=w ∧ p=q := by
  constructor <;> funext x
  · obtain ⟨i,hi⟩ := cover x
    exact (frame i x).injective (h i x hi).1
  · obtain ⟨i,hi⟩ := cover x
    exact (h i x hi).2

theorem restart_from_exact_charts {I : Type*} (charts : I → Set Space)
    (cover : ∀ x, ∃ i, x ∈ charts i)
    (frame : I → Space → Space ≃ₗᵢ[ℝ] Space)
    {ν T T₀ h : ℝ} {u w : VelocityEvolution} {p q : PressureEvolution}
    (hT₀ : 0 ≤ T₀) (hT₀T : T₀ < T) (hh : 0 < h)
    (hsol : SolvesBefore ν T u p) (hnorm : PressureNormalizedBefore T p)
    (hw : SolvesFrom ν T₀ (T - T₀ + h) w q)
    (hq : ∀ t, T₀ ≤ t → t < T+h → q t 0 = 0)
    (overlap : ∀ t, T₀ ≤ t → t < T → ∀ i x, x ∈ charts i →
      frame i x (u t x) = frame i x (w t x) ∧
      p t x - p t 0 = q t x - q t 0) :
    ∃ u' : VelocityEvolution, ∃ p' : PressureEvolution,
      SolvesBefore ν (T+h) u' p' ∧ PressureNormalizedBefore (T+h) p' ∧
        VelocityAgreesBefore T u u' ∧ PressureAgreesBefore T p p' := by
  have halign (t : ℝ) (ht : T₀ ≤ t) (htT : t < T) : u t = w t ∧ p t = q t := by
    apply chart_cover_agreement charts cover frame
    intro i x hx
    have hobs := overlap t ht htT i x hx
    have hp0 := hnorm t (hT₀.trans ht) htT
    have hq0 := hq t ht (by linarith)
    simpa [hp0,hq0] using hobs
  exact restart_paste hT₀ hT₀T hh hsol hnorm hw hq
    (fun t ht htT => (halign t ht htT).1) (fun t ht htT => (halign t ht htT).2)

end Navier.Analysis.RestartChartAdmissibility

#print axioms Navier.Analysis.RestartChartAdmissibility.physical_defect_in_frame
#print axioms Navier.Analysis.RestartChartAdmissibility.chart_cover_agreement
#print axioms Navier.Analysis.RestartChartAdmissibility.restart_from_exact_charts
