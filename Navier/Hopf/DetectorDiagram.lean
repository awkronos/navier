import Navier.Hopf.Diagram
import Navier.Hopf.Aref
import Navier.Hopf.DetectorMath

/-! The detector only needs conservation of the *signed sum*. In particular,
creation of a cancelling pair changes the projected list, but not the
observable used in the collision-window argument. -/

namespace Navier.Hopf.DetectorDiagram

open Navier.Hopf

theorem helicity_of_gaussSum_eq (D E : Diagram) (p q : ℤ)
    (h : gaussSum D 0 1 = gaussSum E 0 1) :
    helicity D p q = helicity E p q := by
  unfold helicity linkingNumber
  rw [h]

/-- Append the opposite-sign between-crossing pair produced by a projected
Reidemeister-II event. The order of existing crossings is irrelevant here. -/
def appendCancel (D : Diagram) (s : ℤ) : Diagram :=
  splitUnion D ⟨[⟨0, 1, s⟩, ⟨0, 1, -s⟩]⟩

theorem cancel_gaussSum (D : Diagram) (s : ℤ) :
    gaussSum (appendCancel D s) 0 1 = gaussSum D 0 1 := by
  unfold appendCancel
  rw [gaussSum_splitUnion]
  simp [gaussSum, between]

theorem cancel_helicity (D : Diagram) (s p q : ℤ) :
    helicity (appendCancel D s) p q = helicity D p q :=
  helicity_of_gaussSum_eq _ _ p q (cancel_gaussSum D s)

/-- Strictly weaker pre-collision assumption than stationarity of the raw
crossing list. No additional nonzero-flux assumption is needed. -/
theorem aref_event_of_sum_stationary {c d : ℝ} (D : ℝ → Diagram) (p q : ℤ)
    (hpre : ∀ t ∈ Set.Ico 0 (Aref.Tcol c d), gaussSum (D t) 0 1 = gaussSum (D 0) 0 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Aref.Tcol c d))
    (hne : helicity (D t) p q ≠ helicity (D 0) p q) :
    t = Aref.Tcol c d := by
  rcases lt_or_eq_of_le ht.2 with h | h
  · exact False.elim (hne (helicity_of_gaussSum_eq _ _ p q (hpre t ⟨ht.1, h⟩)))
  · exact h

#print axioms helicity_of_gaussSum_eq
#print axioms appendCancel
#print axioms cancel_gaussSum
#print axioms cancel_helicity
#print axioms aref_event_of_sum_stationary

end Navier.Hopf.DetectorDiagram
