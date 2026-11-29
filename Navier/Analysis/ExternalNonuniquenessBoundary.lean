import Navier.Analysis.RegularUniqueness
import Navier.Analysis.CriticalControlDecomposition

/-!
# External non-uniqueness results cannot enter the crown's regular class

Literature sync 2026-11-28 (see `references/manifest.json`, ids
`HOU_WANG_YANG2025_LH_NONUNIQUENESS`, `ALBRITTON_BRUE_COLOMBO2022`).  Hou, Wang and Yang
(arXiv:2509.25116, preprint, computer-assisted) announce non-uniqueness of Leray-Hopf
solutions to the UNFORCED 3D Navier-Stokes equations from a self-similar, non-Schwartz
datum.  That statement is not encoded here: the repository's datum type is `SchwartzVelocity`
and the cited datum is not Schwartz, so any Lean restatement would be a different theorem.

What is kernel-checked instead is the boundary the crown needs: a route that tried to
transfer a non-uniqueness phenomenon to the crown's regular class `RegularOnCompacts`
(the hidden uniqueness burden (U) of ledger rows F-024/F-027) is refuted, because
strong-strong uniqueness holds there (`RegularUniqueness.uniqueness_R`).  Weak-class
non-uniqueness therefore says nothing against `crown_from_envelopeApriori`'s edge.
-/

set_option autoImplicit false
noncomputable section

namespace Navier.Analysis.ExternalNonuniquenessBoundary

open Navier Navier.Breakdown Navier.Analysis.CriticalControlDecomposition
open Navier.Analysis.ClassDecomposition
open Navier.Analysis.RegularUniqueness

/-- A non-uniqueness witness inside the regular class: two `SolvesBefore` solutions in
`RegularOnCompacts` with the same initial slice that differ at some time before `T`. -/
structure RegularClassNonuniqueness (ν T : ℝ) : Prop where
  exists_pair : ∃ (u v : VelocityEvolution) (p q : PressureEvolution),
    SolvesBefore ν T u p ∧ SolvesBefore ν T v q ∧
    RegularOnCompacts T u p ∧ RegularOnCompacts T v q ∧ u 0 = v 0 ∧
    ∃ t : ℝ, 0 ≤ t ∧ t < T ∧ u t ≠ v t

/-- Kernel-checked falsification of the route "transfer non-uniqueness to the regular
class": no such witness exists. -/
theorem not_regularClassNonuniqueness {ν T : ℝ} (hν : 0 < ν) :
    ¬ RegularClassNonuniqueness ν T := by
  rintro ⟨u, v, p, q, hu, hv, hRu, hRv, h0, t, ht0, htT, hne⟩
  exact hne (uniqueness_R hν hu hv hRu hRv h0 t ht0 htT)

/-- Consumed form: any externally asserted non-uniqueness among regular solutions
(a named premise) is contradictory. -/
theorem false_of_external_regular_nonuniqueness {ν T : ℝ} (hν : 0 < ν)
    (h : RegularClassNonuniqueness ν T) : False :=
  not_regularClassNonuniqueness hν h

end Navier.Analysis.ExternalNonuniquenessBoundary

#print axioms Navier.Analysis.ExternalNonuniquenessBoundary.not_regularClassNonuniqueness
#print axioms Navier.Analysis.ExternalNonuniquenessBoundary.false_of_external_regular_nonuniqueness
