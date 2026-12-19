import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-!
# Finite vortex bookkeeping across an oriented seam

An oriented interface quantity cancels from a regional sum when both incident
cells are included. This applies to an integer-charge update, or to a real
finite-volume update whose shared faces have one consistent integrated flux.
Geometry alone does not supply such a flux or identify it with a continuum
Navier–Stokes circulation law.
-/

set_option autoImplicit false

namespace Navier.Analysis.VortexSeamFlux

open scoped BigOperators

variable {V A : Type*} [DecidableEq V] [AddCommGroup A]

/-- Net outward flux of a region: only edges crossing its cut are visible. -/
def cutFlux (cells region : Finset V) (flux : V → V → A) : A :=
  ∑ i ∈ region, ∑ j ∈ cells \ region, flux i j

/-- An oriented internal face is counted once from each side with opposite signs. -/
theorem internal_flux_cancel (region : Finset V) (flux : V → V → A)
    (hanti : ∀ i j, flux j i = -flux i j)
    (hdiag : ∀ i, flux i i = 0) :
    (∑ i ∈ region, ∑ j ∈ region, flux i j) = 0 := by
  classical
  induction region using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    rw [Finset.sum_add_distrib, ih, hdiag, zero_add, add_zero]
    have h : (∑ i ∈ s, flux i a) = -(∑ i ∈ s, flux a i) := by
      simp_rw [fun i => hanti a i, Finset.sum_neg_distrib]
    rw [h, add_neg_cancel]

/-- Summing the outward flux over cells equals summing once across the cut. -/
theorem sum_flux_eq_cut {cells region : Finset V} (hsub : region ⊆ cells)
    (flux : V → V → A) (hanti : ∀ i j, flux j i = -flux i j)
    (hdiag : ∀ i, flux i i = 0) :
    (∑ i ∈ region, ∑ j ∈ cells, flux i j) = cutFlux cells region flux := by
  have hsplit (i : V) :
      (∑ j ∈ cells, flux i j) =
        (∑ j ∈ cells \ region, flux i j) + ∑ j ∈ region, flux i j :=
    (Finset.sum_sdiff hsub).symm
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, internal_flux_cancel region flux hanti hdiag, add_zero]
  rfl

/-- A regional charge changes only through its cut and genuine local source terms. -/
theorem update_region {cells region : Finset V} (hsub : region ⊆ cells)
    (old next source : V → A) (flux : V → V → A)
    (hanti : ∀ i j, flux j i = -flux i j)
    (hdiag : ∀ i, flux i i = 0)
    (hstep : ∀ i ∈ region, next i = old i + source i - ∑ j ∈ cells, flux i j) :
    (∑ i ∈ region, next i) =
      (∑ i ∈ region, old i) + (∑ i ∈ region, source i) - cutFlux cells region flux := by
  calc
    _ = ∑ i ∈ region, (old i + source i - ∑ j ∈ cells, flux i j) :=
      Finset.sum_congr rfl hstep
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_flux_eq_cut hsub flux hanti hdiag]

/-- With no explicit source, an internal rearrangement cannot change the total. -/
theorem update_closed (cells : Finset V) (old next : V → A) (flux : V → V → A)
    (hanti : ∀ i j, flux j i = -flux i j) (hdiag : ∀ i, flux i i = 0)
    (hstep : ∀ i ∈ cells, next i = old i - ∑ j ∈ cells, flux i j) :
    (∑ i ∈ cells, next i) = ∑ i ∈ cells, old i := by
  simpa [cutFlux] using update_region (show cells ⊆ cells by rfl)
    old next (fun _ => 0) flux hanti hdiag (fun i hi => by simpa using hstep i hi)

/-- An integer-charge model can pop an opposite pair through the internal seam.
The exact signed sum is conserved although the sum of absolute charges drops. -/
theorem opposite_pair_popping :
    ∃ (old next : Fin 2 → ℤ) (flux : Fin 2 → Fin 2 → ℤ),
      (∀ i j, flux j i = -flux i j) ∧ (∀ i, flux i i = 0) ∧
      (∀ i, next i = old i - ∑ j, flux i j) ∧
      (∑ i, old i) = 0 ∧ (∑ i, next i) = 0 ∧
      (∑ i, |old i|) = 2 ∧ (∑ i, |next i|) = 0 := by
  refine ⟨![1, -1], fun _ => 0, fun i j => (if i = 0 then 1 else 0) -
    (if j = 0 then 1 else 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide
  all_goals decide

end Navier.Analysis.VortexSeamFlux
