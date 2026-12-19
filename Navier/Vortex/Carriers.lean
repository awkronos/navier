import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Point-vortex carriers and the Kirchhoff conserved-quantity core

**Consumer / program position.** Lane NVX-1214-COLLIDE builds the vortex-collapse layer on the
`Navier` trunk `efd60b00`. This module is the *carrier* for the whole layer: it fixes the objects
(the discrete point-vortex configuration, the Kirchhoff velocity field, the logarithmic Hamiltonian)
and proves the one algebraic fact from which energy conservation for **arbitrary** `n` follows — the
velocity/energy pairing cancels by Newton's third law (the planar pairing is antisymmetric under
`j ↔ k`, while the strengths and inverse-squared separations are symmetric). This is Kirchhoff's
1876 first integral; nothing here is a Navier–Stokes claim (the classical vortex results are the
content, cited by name).

The *analytic* lift — that this pairing really is the time-derivative of the energy of a `C¹`
solution — is discharged concretely for `n = 2` in `Navier.Vortex.PairIntegration`, where the
separation is shown constant along a solution. The general-`n` statement below is deliberately the
infinitesimal identity `⟨∇H, X ↦ V(X)⟩ = 0`; the existence/uniqueness of the full Kirchhoff flow
(Picard on the collision-free open set) is a **named gap**, not addressed here.

Sums are written as explicit `Finset.sum` applications: the `∑ x in s, f` binder notation is not
registered in this project's check environment.

Cusp/fold vocabulary is shared with the CATAS-1214-CONNECT bridge
(`Navier/Routes/RH/CatastropheBridge.lean`): the point-vortex flow "collides" exactly where the
collision-free locus is left — the finite-time analogue of reaching a fold of the characteristic
projection — and the reduced collapse ODE of `Navier.Vortex.ArefCollapse` plays the role of the
cusp's one-parameter unfolding `ḋ = -c/d`.
-/

set_option autoImplicit false
noncomputable section

namespace Navier.Vortex

/-! ## The perpendicular, the planar dot product, and their algebra. -/

/-- Rotation by `+90°` — the `⊥` of the Kirchhoff law `ẋᵢ = Σ Γⱼ (xᵢ−xⱼ)⊥ / |xᵢ−xⱼ|²`. -/
def perm (z : ℂ) : ℂ := Complex.I * z

/-- The real dot product on the vortex plane, `⟨z, w⟩ = Re(z̄ w)`. -/
def dotp (z w : ℂ) : ℝ := (star z * w).re

theorem perm_apply (z : ℂ) : perm z = Complex.I * z := rfl

theorem dotp_apply (z w : ℂ) : dotp z w = (star z * w).re := rfl

@[simp] theorem dotp_self_perm (z : ℂ) : dotp z (perm z) = 0 := by
  obtain ⟨a, b⟩ := z
  simp [dotp, perm, Complex.ext_iff]
  try ring

/-- Skew-adjointness of `perm`: `⟨z, w⊥⟩ = −⟨w, z⊥⟩`. -/
theorem dotp_perm_skew (z w : ℂ) : dotp z (perm w) = -dotp w (perm z) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp [dotp, perm, Complex.ext_iff]
  try ring

/-- `perm` preserves the dot product (a rotation). -/
theorem dotp_perm_perm (z w : ℂ) : dotp (perm z) (perm w) = dotp z w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp [dotp, perm, Complex.ext_iff]
  try ring

/-- `perm` preserves norm (an isometry). -/
theorem norm_perm (z : ℂ) : ‖perm z‖ = ‖z‖ := by
  simp [perm, norm_mul, Complex.norm_I]

theorem dotp_symm (z w : ℂ) : dotp z w = dotp w z := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp [dotp, Complex.ext_iff]
  try ring

theorem dotp_add_left (u z w : ℂ) : dotp (u + z) w = dotp u w + dotp z w := by
  simp [dotp, map_add, add_mul]

theorem dotp_add_right (z w u : ℂ) : dotp z (w + u) = dotp z w + dotp z u := by
  simp [dotp, map_add, mul_add]

theorem dotp_smul_left (r : ℝ) (z w : ℂ) : dotp (r • z) w = r * dotp z w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp [dotp, Complex.ext_iff, Complex.smul_re, Complex.smul_im]
  try ring

theorem dotp_smul_right (r : ℝ) (z w : ℂ) : dotp z (r • w) = r * dotp z w := by
  rw [dotp_symm, dotp_smul_left, dotp_symm]

theorem dotp_neg (z w : ℂ) : dotp (-z) w = -dotp z w := by
  have := dotp_smul_left (-1 : ℝ) z w
  simpa using this

theorem dotp_zero_left (w : ℂ) : dotp 0 w = 0 := by
  obtain ⟨c, d⟩ := w
  simp [dotp, Complex.ext_iff]

/-! ## Configurations, the Kirchhoff field, and the logarithmic energy. -/

/-- A point vortex: a plane position and a real circulation strength. -/
structure Vortex where
  position : ℂ
  strength : ℝ

/-- An `n`-vortex configuration is a vector of `n` point vortices (`Fin n → (ℂ, ℝ)`). -/
abbrev Configuration (n : ℕ) := Fin n → Vortex

/-- The position of vortex `i`. -/
def positionOf {n : ℕ} (X : Configuration n) (i : Fin n) : ℂ := (X i).position

/-- The strength of vortex `i`. -/
def strengthOf {n : ℕ} (X : Configuration n) (i : Fin n) : ℝ := (X i).strength

/-- Squared separation `|xᵢ − xⱼ|²`. -/
def sep2 {n : ℕ} (X : Configuration n) (i j : Fin n) : ℝ :=
  ‖positionOf X i - positionOf X j‖ ^ 2

/-- Separation `|xᵢ − xⱼ|`. -/
def sep {n : ℕ} (X : Configuration n) (i j : Fin n) : ℝ :=
  ‖positionOf X i - positionOf X j‖

theorem sep2_eq_sep_sq {n : ℕ} (X : Configuration n) (i j : Fin n) :
    sep2 X i j = sep X i j ^ 2 := rfl

/-- The **collision-free locus**: no two vortices share a position. The Kirchhoff ODE is a smooth
vector field exactly here. -/
def collisionFree {n : ℕ} (X : Configuration n) : Prop :=
  ∀ i j : Fin n, i ≠ j → positionOf X i ≠ positionOf X j

theorem sep_ne_zero {n : ℕ} {X : Configuration n} (hX : collisionFree X) {i j : Fin n}
    (hij : i ≠ j) : sep X i j ≠ 0 := by
  intro h
  simp only [sep] at h
  have : positionOf X i = positionOf X j := by
    rw [← sub_eq_zero]
    exact (norm_eq_zero).mp h
  exact hX i j hij this

theorem sep2_ne_zero {n : ℕ} {X : Configuration n} (hX : collisionFree X) {i j : Fin n}
    (hij : i ≠ j) : sep2 X i j ≠ 0 := by
  intro h
  rw [sep2, sq_eq_zero_iff] at h
  exact sep_ne_zero hX hij h

/-- The other vortices relative to apex `i`. -/
def companions {n : ℕ} (X : Configuration n) (i : Fin n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).erase i

/-- The Kirchhoff velocity of vortex `i`: `ẋᵢ = Σ_{j≠i} Γⱼ (xᵢ − xⱼ)⊥ / |xᵢ − xⱼ|²`. Defined on all
configurations; on the collision-free locus every denominator is nonzero. -/
def velocity {n : ℕ} (X : Configuration n) (i : Fin n) : ℂ :=
  Finset.sum (companions X i) fun j =>
    (strengthOf X j) • perm (positionOf X i - positionOf X j) / sep2 X i j

/-- The logarithmic Hamiltonian `H = −Σ_{i<j} Γᵢ Γⱼ log|xᵢ − xⱼ|`. -/
def energy {n : ℕ} (X : Configuration n) : ℝ :=
  - Finset.sum ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2) fun p =>
      strengthOf X p.1 * strengthOf X p.2 * Real.log (sep X p.1 p.2)

/-! ## The conserved-quantity algebra: an antisymmetric double sum vanishes. -/

/-- The algebraic heart of Newton's third law: a finitely-summed pairing antisymmetric in its two
indices cancels identically (each off-diagonal pair annihilates its transpose, and the diagonal of
an antisymmetric form is zero). -/
theorem sum_antisymm {α : Type} [DecidableEq α] (s : Finset α) (f : α → α → ℝ)
    (hf : ∀ a b, f a b = -f b a) :
    Finset.sum s (fun a => Finset.sum s (fun b => f a b)) = 0 := by
  classical
  have hprod : Finset.sum s (fun a => Finset.sum s (fun b => f a b))
      = Finset.sum (s ×ˢ s) fun p => f p.1 p.2 :=
    (Finset.sum_product (s := s) (t := s) (f := fun p => f p.1 p.2)).symm
  have hflip : (Finset.sum (s ×ˢ s) (fun p => f p.1 p.2))
      = (Finset.sum (s ×ˢ s) (fun p => f p.2 p.1)) := by
    refine Finset.sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have h := Finset.mem_product.mp hp
      rw [Finset.mem_product]; exact ⟨h.2, h.1⟩
    · intro p hp
      have h := Finset.mem_product.mp hp
      rw [Finset.mem_product]; exact ⟨h.2, h.1⟩
    · intro p hp; rfl
    · intro p hp; rfl
    · intro p hp; rfl
  have hneg : (Finset.sum (s ×ˢ s) (fun p => f p.2 p.1))
      = (-Finset.sum (s ×ˢ s) (fun p => f p.1 p.2)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have := hf p.1 p.2
    linarith
  rw [hprod, hflip, hneg]
  linarith

/-- The symmetric weight `Γⱼ / |xᵢ − xⱼ|²` (a real scalar, defined everywhere). -/
def weight {n : ℕ} (X : Configuration n) (i j : Fin n) : ℝ :=
  strengthOf X j * (sep2 X i j)⁻¹

/-- The antisymmetric pairing integrand of the energy rate, at apex `i`: the `j`-gradient of the
energy times the `k`-velocity, reduced to a scalar. -/
def pairingIntegrand {n : ℕ} (X : Configuration n) (i : Fin n)
    (j k : Fin n) : ℝ :=
  weight X i j * weight X i k
    * dotp (positionOf X i - positionOf X j) (perm (positionOf X i - positionOf X k))

/-- The pairing integrand is antisymmetric in `(j, k)`: the weight product is symmetric, the
perpendicular pairing is skew (Newton's third law). -/
theorem pairingIntegrand_antisymm {n : ℕ} (X : Configuration n) (i : Fin n)
    (j k : Fin n) : pairingIntegrand X i j k = -pairingIntegrand X i k j := by
  unfold pairingIntegrand
  rw [dotp_perm_skew]
  ring

/-- **Newton's third law, any `n`.** At every apex `i` the pairing sum cancels identically. -/
theorem pairing_vanishes {n : ℕ} (X : Configuration n) (i : Fin n) :
    (Finset.sum (companions X i) (fun j =>
      Finset.sum (companions X i) (fun k => pairingIntegrand X i j k))) = 0 :=
  sum_antisymm (companions X i) (pairingIntegrand X i) (pairingIntegrand_antisymm X i)

/-- The energy rate along the Kirchhoff field: the strength-weighted sum of the per-apex pairings,
which after expanding bilinearity is exactly `Σᵢ ⟨∇ᵢH, ẋᵢ⟩`. -/
def energyRate {n : ℕ} (X : Configuration n) : ℝ :=
  Finset.sum (Finset.univ : Finset (Fin n)) fun i => - strengthOf X i *
    Finset.sum (companions X i) fun j =>
      Finset.sum (companions X i) fun k => pairingIntegrand X i j k

/-- **Kirchhoff's first integral (algebraic core, any `n`).** The energy rate along the Kirchhoff
velocity field vanishes identically. This is the conserved-quantity computation `dH/dt = 0` reduced
to its exact algebra — Newton's third law cancels every pair. The identification of `energyRate`
with the time-derivative of `energy` along a `C¹` solution is the analytic content, verified for
`n = 2` in `Navier.Vortex.PairIntegration`. -/
theorem energyRate_vanishes {n : ℕ} (X : Configuration n) : energyRate X = 0 := by
  unfold energyRate
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [pairing_vanishes X i]
  ring

/-- A rigid translation of every position leaves separations, hence the energy, invariant. -/
theorem sep_add_translation {n : ℕ} (X : Configuration n) (w : ℂ) (i j : Fin n) :
    (positionOf X i + w) - (positionOf X j + w) = positionOf X i - positionOf X j := by
  ring

/-! ## The collision-free locus is nonempty. -/

/-- A one-vortex configuration is trivially collision-free (the only two indices are equal). -/
theorem collisionFree_one (z : ℂ) (g : ℝ) :
    collisionFree (fun _ : Fin 1 => { position := z, strength := g }) := by
  intro i j hij
  exact absurd (Subsingleton.elim i j) hij

end Navier.Vortex
