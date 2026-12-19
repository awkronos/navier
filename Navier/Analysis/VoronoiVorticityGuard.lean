import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Exact admission guard for threshold vorticity masks. The carrier supplies
covering radius, a genuine spatial bound, and a measurement error certificate.
No PDE regularity or topological reconnection is inferred. -/
namespace Navier.Analysis.VoronoiVorticityGuard

theorem cell_value_enclosure (exact center observed spatial error : ℝ)
    (hs : |exact-center| ≤ spatial) (he : |center-observed| ≤ error) :
    observed-(spatial+error) ≤ exact ∧ exact ≤ observed+(spatial+error) := by
  rcases abs_le.mp hs with ⟨a,b⟩
  rcases abs_le.mp he with ⟨c,d⟩
  constructor <;> linarith

theorem strict_mask_tags (exact center observed spatial error cut : ℝ)
    (hs : |exact-center| ≤ spatial) (he : |center-observed| ≤ error) :
    (cut < observed-(spatial+error) → cut < exact) ∧
    (observed+(spatial+error) ≤ cut → exact ≤ cut) := by
  obtain ⟨lo,hi⟩ := cell_value_enclosure exact center observed spatial error hs he
  exact ⟨fun h => h.trans_le lo, fun h => hi.trans h⟩

/-- Without further evidence the two extreme values are consistent with the
same center reading and the same independent budgets. -/
theorem endpoint_witnesses (observed spatial error : ℝ)
    (hs : 0 ≤ spatial) (he : 0 ≤ error) :
    |(observed-(spatial+error)) - (observed-error)| = spatial ∧
    |(observed-error) - observed| = error ∧
    |(observed+(spatial+error)) - (observed+error)| = spatial ∧
    |(observed+error) - observed| = error := by
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem refinement_sensor_wall (margin error lipschitz radius : ℝ)
    (hm : margin ≤ error) (hL : 0 ≤ lipschitz) (hr : 0 ≤ radius) :
    ¬ error + lipschitz*radius < margin := by
  have hn := mul_nonneg hL hr
  linarith

theorem certified_exit {before after cut : ℝ} (h₀ : cut < before) (h₁ : after ≤ cut) :
    after < before := h₁.trans_lt h₀

end Navier.Analysis.VoronoiVorticityGuard

#print axioms Navier.Analysis.VoronoiVorticityGuard.cell_value_enclosure
#print axioms Navier.Analysis.VoronoiVorticityGuard.strict_mask_tags
#print axioms Navier.Analysis.VoronoiVorticityGuard.endpoint_witnesses
#print axioms Navier.Analysis.VoronoiVorticityGuard.refinement_sensor_wall
#print axioms Navier.Analysis.VoronoiVorticityGuard.certified_exit
