import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Closed-chain obstruction for discrete exact vorticity

An oriented incidence relates velocity circulation on edges to vorticity flux
on faces. Evaluating curl on a weighted collection of faces sees precisely the
collection's boundary. It cannot detect any closed surface without changing
the model; this is separate from a numerical detector or physical dynamics.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Navier.Analysis.VorticityClosedChain

variable {Face Edge : Type*} [Fintype Face] [Fintype Edge]

/-- Integrate the signed edge data around each face. -/
def curl (incidence : Face → Edge → ℝ) (velocity : Edge → ℝ) : Face → ℝ :=
  fun f => ∑ e, incidence f e * velocity e

/-- The weighted signed boundary of a face chain, before evaluating any velocity. -/
def boundary (incidence : Face → Edge → ℝ) (chain : Face → ℝ) : Edge → ℝ :=
  fun e => ∑ f, chain f * incidence f e

/-- Stokes with actual arbitrary signed incidence coefficients, not an assumed identity. -/
theorem discrete_stokes (incidence : Face → Edge → ℝ) (chain : Face → ℝ)
    (velocity : Edge → ℝ) :
    (∑ f, chain f * curl incidence velocity f) =
      ∑ e, boundary incidence chain e * velocity e := by
  unfold curl boundary
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- An exact curl has no closed-surface flux. -/
theorem exact_curl_closed_flux_zero (incidence : Face → Edge → ℝ) (chain : Face → ℝ)
    (velocity : Edge → ℝ) (hclosed : boundary incidence chain = 0) :
    (∑ f, chain f * curl incidence velocity f) = 0 := by
  rw [discrete_stokes, hclosed]
  simp

/-- A nonzero closed-chain readout certifies that no globally defined edge cochain
on the declared incidence can have this measured face data as its curl. -/
theorem nonzero_closed_flux_not_exact (incidence : Face → Edge → ℝ)
    (chain vorticity : Face → ℝ) (hclosed : boundary incidence chain = 0)
    (hflux : (∑ f, chain f * vorticity f) ≠ 0) :
    ¬ ∃ velocity : Edge → ℝ, curl incidence velocity = vorticity := by
  rintro ⟨velocity,rfl⟩
  exact hflux (exact_curl_closed_flux_zero incidence chain velocity hclosed)

section Periodic
variable {Cell : Type*} [Fintype Cell]

/-- Two periodic shift permutations give the oriented plaquette circulation
u(i)+v(x·i)−u(y·i)−v(i). On a Cartesian torus the shifts commute, so this is a
genuine face. Total cancellation needs only invariance under each shift. -/
def periodicCurl (x y : Equiv.Perm Cell) (u v : Cell → ℝ) (i : Cell) : ℝ :=
  u i + v (x i) - u (y i) - v i

theorem periodic_curl_sum_zero (x y : Equiv.Perm Cell) (u v : Cell → ℝ) :
    (∑ i, periodicCurl x y u v i) = 0 := by
  unfold periodicCurl
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Equiv.sum_comp x v, Equiv.sum_comp y u]
  ring

/-- A one-sided marked-face mask can report nonzero circulation even when the
full periodic signed count is exactly zero. -/
theorem masking_can_hide_cancellation :
    ∃ (x y : Equiv.Perm (Fin 2)) (u v : Fin 2 → ℝ),
      (∑ i, periodicCurl x y u v i) = 0 ∧ periodicCurl x y u v 0 = 1 ∧
        periodicCurl x y u v 1 = -1 := by
  let x := Equiv.swap (0 : Fin 2) 1
  let y := Equiv.refl (Fin 2)
  let u : Fin 2 → ℝ := ![0,0]
  let v : Fin 2 → ℝ := ![0,1]
  refine ⟨x,y,u,v,periodic_curl_sum_zero x y u v,?_⟩
  constructor <;> norm_num [periodicCurl,x,y,u,v,Equiv.swap_apply_def]

end Periodic
end Navier.Analysis.VorticityClosedChain
