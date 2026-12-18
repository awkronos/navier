import Navier.ZetaForcing.FourierLeray

/-!
# Exact triad cancellation for the Fourier-Galerkin Navier-Stokes system

Fourier coefficients on `T³ = ℝ³/(2πℤ)³` are `u : ℤ³ → ℂ³`; a Galerkin
truncation keeps a finite set `S` of modes.  With `∂ⱼ ↔ i kⱼ` the convective
coefficient of `(u·∇)u`, truncated to `S`, is

`N_S(u)(k) = Σ_{p+q=k, p,q ∈ S} i (u_p · q) u_q`.

Main results (all for an arbitrary finite truncation `S`, so uniform in the
truncation level):

* `energy_cancellation`: if `S = -S` and every retained coefficient is
  transverse (`u_k · k = 0`, i.e. `div u = 0`), then
  `Σ_{k ∈ S} N_S(u)(k) · u_{-k} = 0`.  Under the reality condition
  `u_{-k} = conj u_k` this is `⟨(u·∇)u, u⟩_{L²} = 0`.
* `energy_cancellation_leray`: the same with the Leray projector applied to
  the nonlinearity, which is the form the Galerkin system uses.

The proof is the triad symmetry: writing `r = -p-q`, the triad sum
`Σ (u_p·q)(u_q·u_r)` is invariant under `q ↔ r`, and adding the two forms
gives `Σ (u_p·(q+r))(u_q·u_r) = -Σ (u_p·p)(u_q·u_r) = 0`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Navier.ZetaForcing

open Navier
open Navier.Analysis.ComplexLerayProjection

/-- Integer lattice of Fourier modes of `T³`. -/
abbrev Mode := Fin 3 → ℤ

/-- Fourier coefficient field: one complex 3-vector per mode. -/
abbrev Coeffs := Mode → ComplexSpace

/-- A mode as a real frequency. -/
def modeR (k : Mode) : Space := fun i => (k i : ℝ)

/-- `z · k` for a complex coefficient and an integer mode. -/
def kdot (z : ComplexSpace) (k : Mode) : ℂ :=
  ∑ i, z i * (k i : ℂ)

theorem kdot_eq_bdot (z : ComplexSpace) (k : Mode) :
    kdot z k = bdot z (freqC (modeR k)) := by
  simp [kdot, bdot, modeR]

theorem kdot_add (z : ComplexSpace) (k l : Mode) :
    kdot z (k + l) = kdot z k + kdot z l := by
  simp [kdot, mul_add, Finset.sum_add_distrib]

theorem kdot_neg (z : ComplexSpace) (k : Mode) :
    kdot z (-k) = -kdot z k := by
  simp [kdot, Finset.sum_neg_distrib]

/-- `|k|²` for a 3D mode, as a complex number. -/
def normSq3 (k : Mode) : ℂ := ∑ i, (k i : ℂ) ^ 2

theorem normSq3_neg (k : Mode) : normSq3 (-k) = normSq3 k := by
  simp [normSq3]

/-- Truncated convective coefficient `N_S(u)(k)`. -/
def convN (S : Finset Mode) (u : Coeffs) (k : Mode) : ComplexSpace :=
  ∑ q ∈ S, if k - q ∈ S then (Complex.I * kdot (u (k - q)) q) • u q else 0

/-- Every retained coefficient is transverse to its mode (`div u = 0`). -/
def DivFreeOn (S : Finset Mode) (u : Coeffs) : Prop :=
  ∀ k ∈ S, kdot (u k) k = 0

/-- The truncation set is closed under `k ↦ -k`. -/
def Symmetric (S : Finset Mode) : Prop :=
  ∀ k ∈ S, -k ∈ S

/-- Reindex the convolution `k = p + q` (any additive group of modes). -/
theorem sum_triad_reindex {M : Type*} [AddCommGroup M] [DecidableEq M]
    (S : Finset M) (F : M → M → ℂ) :
    (∑ k ∈ S, ∑ q ∈ S, if k - q ∈ S then F (k - q) q else 0) =
      ∑ p ∈ S, ∑ q ∈ S, if p + q ∈ S then F p q else 0 := by
  rw [Finset.sum_comm, Finset.sum_comm (s := S) (t := S)
    (f := fun p q => if p + q ∈ S then F p q else 0)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun k => k - q) (fun p => p + q) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter] at hk ⊢
    exact ⟨hk.2, by simpa using hk.1⟩
  · intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.2, by simpa using hp.1⟩
  · intro k _; simp
  · intro p _; simp
  · intro k _; simp

/-- The single-advector triad cancellation: for a transverse advector `u_p`,
`Σ_{q ∈ S, p+q ∈ S} (u_p·q)(u_q·u_{-p-q}) = 0`. -/
theorem triad_cancel_fixed {S : Finset Mode} (hS : Symmetric S)
    (u : Coeffs) (p : Mode) (hp : kdot (u p) p = 0) :
    (∑ q ∈ S, if p + q ∈ S then
        kdot (u p) q * bdot (u q) (u (-(p + q))) else 0) = 0 := by
  rw [← Finset.sum_filter]
  set T := S.filter (fun q => p + q ∈ S) with hT
  set X : Mode → ℂ := fun q => bdot (u q) (u (-(p + q))) with hX
  have hswap : (∑ q ∈ T, kdot (u p) q * X q) =
      ∑ q ∈ T, kdot (u p) (-(p + q)) * X q := by
    refine Finset.sum_nbij' (fun q => -(p + q)) (fun q => -(p + q))
      ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [hT, Finset.mem_filter] at hq ⊢
      refine ⟨hS _ hq.2, ?_⟩
      have : p + -(p + q) = -q := by abel
      rw [this]; exact hS _ hq.1
    · intro q hq
      simp only [hT, Finset.mem_filter] at hq ⊢
      refine ⟨hS _ hq.2, ?_⟩
      have : p + -(p + q) = -q := by abel
      rw [this]; exact hS _ hq.1
    · intro q _; simp
    · intro q _; simp
    · intro q _
      simp only [hX]
      rw [show -(p + -(p + q)) = q by abel, bdot_comm]
  have h2 : (2 : ℂ) * (∑ q ∈ T, kdot (u p) q * X q) = 0 := by
    calc (2 : ℂ) * (∑ q ∈ T, kdot (u p) q * X q)
        = (∑ q ∈ T, kdot (u p) q * X q) +
            ∑ q ∈ T, kdot (u p) (-(p + q)) * X q := by rw [← hswap]; ring
      _ = ∑ q ∈ T, (kdot (u p) q + kdot (u p) (-(p + q))) * X q := by
            rw [← Finset.sum_add_distrib]; simp [add_mul]
      _ = 0 := by
            refine Finset.sum_eq_zero fun q _ => ?_
            rw [kdot_neg, kdot_add, hp]; ring
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **Energy cancellation** for the Fourier-Galerkin convective term:
`Σ_{k ∈ S} N_S(u)(k) · u_{-k} = 0` for every symmetric finite truncation and
every transverse coefficient field. -/
theorem energy_cancellation {S : Finset Mode} (hS : Symmetric S)
    (u : Coeffs) (hu : DivFreeOn S u) :
    (∑ k ∈ S, bdot (convN S u k) (u (-k))) = 0 := by
  have hexp : ∀ k, bdot (convN S u k) (u (-k)) =
      ∑ q ∈ S, if k - q ∈ S then Complex.I *
        (kdot (u (k - q)) q * bdot (u q) (u (-((k - q) + q)))) else 0 := by
    intro k
    simp only [convN, bdot, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, sub_add_cancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · simp
  simp_rw [hexp]
  rw [sum_triad_reindex S (fun p q => Complex.I *
    (kdot (u p) q * bdot (u q) (u (-(p + q)))))]
  refine Finset.sum_eq_zero fun p hp => ?_
  have := triad_cancel_fixed hS u p (hu p hp)
  calc (∑ q ∈ S, if p + q ∈ S then Complex.I *
          (kdot (u p) q * bdot (u q) (u (-(p + q)))) else 0)
      = Complex.I * ∑ q ∈ S, if p + q ∈ S then
          kdot (u p) q * bdot (u q) (u (-(p + q))) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> simp
    _ = 0 := by rw [this, mul_zero]

/-- A transverse coefficient at `-k` is transverse to `k`. -/
theorem kdot_neg_mode_transverse {S : Finset Mode} {u : Coeffs}
    (hu : DivFreeOn S u) {k : Mode} (hk : -k ∈ S) :
    bdot (u (-k)) (freqC (modeR k)) = 0 := by
  have h := hu (-k) hk
  rw [kdot_neg] at h
  rw [← kdot_eq_bdot]
  simpa using h

/-- **Energy cancellation with the Leray projector**, the form the
Galerkin system `∂ₜ u_k = -ν|k|²u_k - P(k) N_S(u)(k) + P(k) f_k` uses. -/
theorem energy_cancellation_leray {S : Finset Mode} (hS : Symmetric S)
    (u : Coeffs) (hu : DivFreeOn S u) :
    (∑ k ∈ S, bdot (complexLeray (modeR k) (convN S u k)) (u (-k))) = 0 := by
  rw [← energy_cancellation hS u hu]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [complexLeray_symm, complexLeray_eq_self_of_transverse _ _
    (kdot_neg_mode_transverse hu (hS k hk))]

end Navier.ZetaForcing
