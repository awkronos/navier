import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic
import Navier.Analysis.LerayProjection
import Navier.Analysis.VortexSeamFlux

/-!
# Leray–Hodge operators, discrete Madelung seam currents, and prime-arity boundary optimization

This module unifies three finite-dimensional geometric and transport surfaces
inside the `Navier` Lean library, bridging existing `Navier` carriers
(`Navier.Analysis.LerayProjection` and `Navier.Analysis.VortexSeamFlux`) with
the estate's Hodge-Laplacian, Madelung comoving seam current, and prime-arity
boundary conductance calculus:

1. **Finite-dimensional Leray–Hodge orthogonal projection & discrete Hodge
   Laplacian**: for a three-term real finite-dimensional inner-product complex
   `E0 --d--> E1 --e--> E2` with `e ∘L d = 0` and Hodge Laplacian
   `Δ = d ∘ d* + e* ∘ e`, we prove symmetry, the exact sum-of-squares energy
   identity `⟪x, Δ x⟫ = ‖d* x‖² + ‖e x‖²`, `IsHarmonic ↔ e x = 0 ∧ d* x = 0`,
   the full three-way Hodge decomposition `E1 = im d ⊕ im e* ⊕ ker Δ`, the
   Leray–Hodge gradient/solenoidal orthogonal splitting and Parseval energy
   conservation `‖u‖² = ‖P_grad u‖² + ‖P_sol u‖²`, a sharp complex Rayleigh
   two-sided pin `0 ≤ ⟪x, Δ x⟫ ≤ max (‖d‖²) (‖e‖²) * ‖x‖²` (strictly tighter
   than the naive sum bound `(‖d‖² + ‖e‖²) * ‖x‖²`), explicit attainment
   witnesses for both endpoints on 2D/3D complexes, and an exact identification
   with `Navier.Analysis.LerayProjection.euclideanLeray`.

2. **Discrete Madelung comoving seam current calculus**: on a finite graph with
   complex wavefunction `ψ : ι → ℂ` and symmetric kinetic couplings `κ`, we
   define `edgeCurrent`, `madelungFlux`, and `cutCurrent`, identify
   `cutCurrent` with `Navier.Analysis.VortexSeamFlux.cutFlux`, derive the
   discrete Gauss/Stokes boundary identity `∑_{i ∈ S} ∑_j J i j = cutCurrent J S`
   and the finite graph Schrödinger continuity law, certify the exact two-sided
   Madelung flux envelope
   `|cutCurrent (madelungFlux κ ψ) S| ≤ 2 * ∑_{i ∈ S} ∑_{j ∈ Sᶜ} |κ i j| * ‖ψ i‖ * ‖ψ j‖`
   with explicit quarter-turn attainment witnesses for both `+B` and `-B`, and
   prove the density phase-blindness obstruction and sharp minimax error pin.

3. **Prime-arity boundary optimization**: for the residue involutions `r`, `ns`
   and permutations `R`, `NS` on `Fin m` with Landauer seam conductance
   `seamConductance σ = 2 * #{i | σ i = i}`, we certify the exact two-sided
   sandwich `0 ≤ seamConductance σ ≤ 2 * m` with iff endpoint characterizations
   and positive-conductance floor `2`, the complete parity and prime-arity
   classification (`p` odd prime gives `2` and `2`, even `2k` with `k > 0` gives
   `4` and `0`, mixed `R m * NS m` gives `0` for `m > 1`), the exact
   signed-window resolution iff (`m ∣ 2n ↔ n = 0` for `|2n| < m`) and
   half-window non-divisibility (`¬ m ∣ (2n + 1)`), proving that odd-prime
   arity is the unique balanced minimum-positive-conductance prime boundary
   class.

Scope note: these are finite-dimensional linear-algebraic, graph-calculus, and
combinatorial boundary theorems. They do not claim continuum Navier–Stokes
global regularity or resolve the open Millennium problem in `Navier.Problem`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators InnerProductSpace

namespace Navier.Analysis.HodgeMadelungPrimeArityBoundary

/-! ## Section 1: Finite-dimensional Leray–Hodge projection and Hodge Laplacian -/

section HodgeLaplacian

variable {E0 E1 E2 : Type*}
  [NormedAddCommGroup E0] [InnerProductSpace ℝ E0] [FiniteDimensional ℝ E0]
  [NormedAddCommGroup E1] [InnerProductSpace ℝ E1] [FiniteDimensional ℝ E1]
  [NormedAddCommGroup E2] [InnerProductSpace ℝ E2] [FiniteDimensional ℝ E2]

local instance instCompleteSubmodule (U : Submodule ℝ E1) : CompleteSpace U :=
  FiniteDimensional.complete ℝ U

variable (d : E0 →L[ℝ] E1) (e : E1 →L[ℝ] E2)

/-- The discrete Hodge Laplacian on the middle space `E1` of the complex
fragment `E0 --d--> E1 --e--> E2`: `Δ = d ∘ d* + e* ∘ e`. -/
def hodgeLaplacian : E1 →L[ℝ] E1 :=
  d.comp (ContinuousLinearMap.adjoint d) + (ContinuousLinearMap.adjoint e).comp e

@[simp]
theorem hodgeLaplacian_apply (x : E1) :
    hodgeLaplacian d e x =
      d ((ContinuousLinearMap.adjoint d) x) + (ContinuousLinearMap.adjoint e) (e x) := by
  simp [hodgeLaplacian]

/-- Bilinear Hodge energy identity: `⟪Δ x, y⟫ = ⟪d* x, d* y⟫ + ⟪e x, e y⟫`. -/
theorem inner_hodgeLaplacian (x y : E1) :
    ⟪hodgeLaplacian d e x, y⟫_ℝ =
      ⟪(ContinuousLinearMap.adjoint d) x, (ContinuousLinearMap.adjoint d) y⟫_ℝ +
        ⟪e x, e y⟫_ℝ := by
  rw [hodgeLaplacian_apply, inner_add_left]
  congr 1
  · rw [← ContinuousLinearMap.adjoint_inner_right]
  · rw [ContinuousLinearMap.adjoint_inner_left]

/-- The Hodge Laplacian `Δ = d ∘ d* + e* ∘ e` is symmetric (self-adjoint). -/
theorem hodgeLaplacian_isSymmetric :
    (hodgeLaplacian d e : E1 →ₗ[ℝ] E1).IsSymmetric := by
  intro x y
  show ⟪hodgeLaplacian d e x, y⟫_ℝ = ⟪x, hodgeLaplacian d e y⟫_ℝ
  rw [inner_hodgeLaplacian, real_inner_comm (hodgeLaplacian d e y) x,
    inner_hodgeLaplacian,
    real_inner_comm ((ContinuousLinearMap.adjoint d) y) ((ContinuousLinearMap.adjoint d) x),
    real_inner_comm (e y) (e x)]

/-- Exact Hodge energy identity: `⟪x, Δ x⟫ = ‖d* x‖² + ‖e x‖²`. -/
theorem inner_self_hodgeLaplacian (x : E1) :
    ⟪x, hodgeLaplacian d e x⟫_ℝ =
      ‖(ContinuousLinearMap.adjoint d) x‖ ^ 2 + ‖e x‖ ^ 2 := by
  rw [real_inner_comm (hodgeLaplacian d e x) x, inner_hodgeLaplacian,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness of the Hodge Laplacian: `0 ≤ ⟪x, Δ x⟫`. -/
theorem inner_self_hodgeLaplacian_nonneg (x : E1) :
    0 ≤ ⟪x, hodgeLaplacian d e x⟫_ℝ := by
  rw [inner_self_hodgeLaplacian]
  positivity

/-- A middle-degree form is harmonic when annihilated by the Hodge Laplacian. -/
def IsHarmonic (x : E1) : Prop :=
  hodgeLaplacian d e x = 0

/-- Harmonic = closed and coclosed: `IsHarmonic d e x ↔ e x = 0 ∧ d* x = 0`. -/
theorem isHarmonic_iff (x : E1) :
    IsHarmonic d e x ↔ e x = 0 ∧ (ContinuousLinearMap.adjoint d) x = 0 := by
  constructor
  · intro hx
    have h0 : ⟪x, hodgeLaplacian d e x⟫_ℝ = 0 := by rw [hx, inner_zero_right]
    rw [inner_self_hodgeLaplacian] at h0
    have h1 : ‖(ContinuousLinearMap.adjoint d) x‖ ^ 2 = 0 ∧ ‖e x‖ ^ 2 = 0 :=
      (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0
    exact ⟨by simpa using h1.2, by simpa using h1.1⟩
  · rintro ⟨he, hd⟩
    show hodgeLaplacian d e x = 0
    rw [hodgeLaplacian_apply, he, hd]
    simp

/-- Lower Rayleigh endpoint characterization: `⟪x, Δ x⟫ = 0 ↔ IsHarmonic d e x`. -/
theorem inner_self_hodgeLaplacian_eq_zero_iff (x : E1) :
    ⟪x, hodgeLaplacian d e x⟫_ℝ = 0 ↔ IsHarmonic d e x := by
  rw [inner_self_hodgeLaplacian, isHarmonic_iff]
  constructor
  · intro h0
    have h1 : ‖(ContinuousLinearMap.adjoint d) x‖ ^ 2 = 0 ∧ ‖e x‖ ^ 2 = 0 :=
      (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0
    exact ⟨by simpa using h1.2, by simpa using h1.1⟩
  · rintro ⟨he, hd⟩
    simp [he, hd]

/-- Kernel characterization: `ker Δ = ker e ⊓ ker d*`. -/
theorem ker_hodgeLaplacian :
    LinearMap.ker (hodgeLaplacian d e : E1 →ₗ[ℝ] E1) =
      LinearMap.ker (e : E1 →ₗ[ℝ] E2) ⊓
        LinearMap.ker ((ContinuousLinearMap.adjoint d) : E1 →ₗ[ℝ] E0) := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_inf]
  exact isHarmonic_iff d e x

/-! ### Orthogonal Leray–Hodge subspaces and projections -/

/-- Gradient (exact) subspace: `im d`. -/
def exactSubspace : Submodule ℝ E1 :=
  LinearMap.range (d : E0 →ₗ[ℝ] E1)

/-- Coexact (rotational) subspace: `im e*`. -/
def coexactSubspace : Submodule ℝ E1 :=
  LinearMap.range ((ContinuousLinearMap.adjoint e) : E2 →ₗ[ℝ] E1)

/-- Harmonic subspace: `ker Δ`. -/
def harmonicSubspace : Submodule ℝ E1 :=
  LinearMap.ker (hodgeLaplacian d e : E1 →ₗ[ℝ] E1)

/-- Solenoidal (divergence-free) subspace: `(im d)ᗮ`. -/
def solenoidalSubspace : Submodule ℝ E1 :=
  (exactSubspace d)ᗮ

/-- Orthogonality of a vector to `im d` is equivalent to vanishing of the
codifferential `d*`: `(im d)ᗮ = ker d*`. -/
theorem solenoidalSubspace_eq_ker_adjoint :
    solenoidalSubspace d = LinearMap.ker ((ContinuousLinearMap.adjoint d) : E1 →ₗ[ℝ] E0) := by
  ext x
  simp only [solenoidalSubspace, exactSubspace, Submodule.mem_orthogonal, LinearMap.mem_range,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hx
    have hinner : ∀ a : E0, ⟪a, (ContinuousLinearMap.adjoint d) x⟫_ℝ = 0 := by
      intro a
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact hx (d a) ⟨a, rfl⟩
    have hself := hinner ((ContinuousLinearMap.adjoint d) x)
    rw [real_inner_self_eq_norm_sq] at hself
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hself)
  · rintro hx _ ⟨a, rfl⟩
    rw [← ContinuousLinearMap.adjoint_inner_right, hx, inner_zero_right]

/-- Orthogonal projection onto the gradient (exact) subspace `im d`. -/
def gradientProjection : E1 →L[ℝ] E1 :=
  (exactSubspace d).starProjection

/-- Orthogonal projection onto the solenoidal subspace `(im d)ᗮ = ker d*`. -/
def solenoidalProjection : E1 →L[ℝ] E1 :=
  (solenoidalSubspace d).starProjection

/-- Orthogonal projection onto the coexact subspace `im e*`. -/
def coexactProjection : E1 →L[ℝ] E1 :=
  (coexactSubspace e).starProjection

/-- Orthogonal projection onto the harmonic subspace `ker Δ`. -/
def harmonicProjection : E1 →L[ℝ] E1 :=
  (harmonicSubspace d e).starProjection

omit [FiniteDimensional ℝ E0] in
/-- Exact gradient/solenoidal Leray–Hodge splitting: `P_grad u + P_sol u = u`. -/
theorem gradient_add_solenoidal (u : E1) :
    gradientProjection d u + solenoidalProjection d u = u := by
  unfold gradientProjection solenoidalProjection solenoidalSubspace
  rw [Submodule.starProjection_orthogonal_val]
  abel

omit [FiniteDimensional ℝ E0] in
/-- Gradient and solenoidal components are orthogonal: `⟪P_grad u, P_sol u⟫ = 0`. -/
theorem gradient_inner_solenoidal (u : E1) :
    ⟪gradientProjection d u, solenoidalProjection d u⟫_ℝ = 0 := by
  have hg : gradientProjection d u ∈ exactSubspace d :=
    Submodule.starProjection_apply_mem _ u
  have hs : solenoidalProjection d u ∈ (exactSubspace d)ᗮ :=
    Submodule.starProjection_apply_mem _ u
  exact (Submodule.mem_orthogonal (exactSubspace d) _).mp hs _ hg

omit [FiniteDimensional ℝ E0] in
/-- Parseval energy conservation for the Leray–Hodge orthogonal splitting:
`‖u‖² = ‖P_grad u‖² + ‖P_sol u‖²`. -/
theorem lerayHodge_parseval (u : E1) :
    ‖u‖ ^ 2 = ‖gradientProjection d u‖ ^ 2 + ‖solenoidalProjection d u‖ ^ 2 := by
  conv_lhs => rw [← gradient_add_solenoidal d u]
  rw [norm_add_sq_real, gradient_inner_solenoidal d u]
  ring

/-- The solenoidal projection annihilates `d*`: `d* (P_sol u) = 0`. -/
theorem adjoint_solenoidalProjection (u : E1) :
    (ContinuousLinearMap.adjoint d) (solenoidalProjection d u) = 0 := by
  have hs : solenoidalProjection d u ∈ solenoidalSubspace d :=
    Submodule.starProjection_apply_mem _ u
  rw [solenoidalSubspace_eq_ker_adjoint] at hs
  exact hs

/-- The codifferential `d*` depends only on the gradient component:
`d* u = d* (P_grad u)`. -/
theorem adjoint_apply_eq_gradient (u : E1) :
    (ContinuousLinearMap.adjoint d) u =
      (ContinuousLinearMap.adjoint d) (gradientProjection d u) := by
  conv_lhs => rw [← gradient_add_solenoidal d u]
  rw [map_add, adjoint_solenoidalProjection d u, add_zero]

omit [FiniteDimensional ℝ E0] in
/-- Both Leray–Hodge projections are contractions with exact range
orthogonality `P_sol ∘ P_grad = 0`. -/
theorem lerayHodge_projection_properties (u : E1) :
    ‖gradientProjection d u‖ ≤ ‖u‖ ∧
    ‖solenoidalProjection d u‖ ≤ ‖u‖ ∧
    solenoidalProjection d (gradientProjection d u) = 0 ∧
    gradientProjection d (solenoidalProjection d u) = 0 := by
  refine ⟨Submodule.norm_starProjection_apply_le _ u,
    Submodule.norm_starProjection_apply_le _ u, ?_, ?_⟩
  · have hmem : gradientProjection d u ∈ exactSubspace d :=
      Submodule.starProjection_apply_mem _ u
    unfold solenoidalProjection solenoidalSubspace
    rw [Submodule.starProjection_orthogonal_val,
      (Submodule.starProjection_eq_self_iff).2 hmem, sub_self]
  · have hmem : solenoidalProjection d u ∈ (exactSubspace d)ᗮ :=
      Submodule.starProjection_apply_mem _ u
    exact (Submodule.starProjection_apply_eq_zero_iff (exactSubspace d)).2 hmem

/-! ### Full three-way Hodge decomposition under `e ∘L d = 0` -/

omit [FiniteDimensional ℝ E1] in
private theorem orthogonal_sup (p q : Submodule ℝ E1) : (p ⊔ q)ᗮ = pᗮ ⊓ qᗮ := by
  ext z
  simp only [Submodule.mem_orthogonal, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun u hu ↦ h u (Submodule.mem_sup_left hu),
      fun u hu ↦ h u (Submodule.mem_sup_right hu)⟩
  · rintro ⟨hp, hq⟩ u hu
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    rw [inner_add_left, hp a ha, hq b hb, add_zero]

/-- Exact forms are orthogonal to harmonic forms. -/
theorem exact_ortho_harmonic : (exactSubspace d) ⟂ (harmonicSubspace d e) := by
  intro x hx
  obtain ⟨a, rfl⟩ := hx
  apply (Submodule.mem_orthogonal _ _).mpr
  intro u hu
  have hu' := (isHarmonic_iff d e u).mp hu
  show ⟪u, d a⟫_ℝ = 0
  rw [real_inner_comm (d a) u, ← ContinuousLinearMap.adjoint_inner_right, hu'.2,
    inner_zero_right]

/-- Coexact forms are orthogonal to harmonic forms. -/
theorem coexact_ortho_harmonic : (coexactSubspace e) ⟂ (harmonicSubspace d e) := by
  intro x hx
  obtain ⟨b, rfl⟩ := hx
  apply (Submodule.mem_orthogonal _ _).mpr
  intro u hu
  have hu' := (isHarmonic_iff d e u).mp hu
  show ⟪u, (ContinuousLinearMap.adjoint e) b⟫_ℝ = 0
  rw [ContinuousLinearMap.adjoint_inner_right, hu'.1, inner_zero_left]

omit [FiniteDimensional ℝ E0] in
/-- Exact forms are orthogonal to coexact forms whenever `e ∘L d = 0`. -/
theorem exact_ortho_coexact (hde : e ∘L d = 0) :
    (exactSubspace d) ⟂ (coexactSubspace e) := by
  intro x hx
  obtain ⟨a, rfl⟩ := hx
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  obtain ⟨b, rfl⟩ := hv
  show ⟪(ContinuousLinearMap.adjoint e) b, d a⟫_ℝ = 0
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hdea : e (d a) = 0 := by
    rw [← ContinuousLinearMap.comp_apply, hde, zero_apply]
  rw [hdea, inner_zero_right]

/-- The range of `Δ` lies inside `im d ⊔ im e*`. -/
theorem range_hodgeLaplacian_le :
    LinearMap.range (hodgeLaplacian d e : E1 →ₗ[ℝ] E1) ≤
      exactSubspace d ⊔ coexactSubspace e := by
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  show hodgeLaplacian d e x ∈ exactSubspace d ⊔ coexactSubspace e
  rw [hodgeLaplacian_apply]
  exact Submodule.mem_sup.mpr ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩

/-- Finite-dimensional Hodge spanning theorem: `im d ⊔ im e* ⊔ ker Δ = ⊤`. -/
theorem hodge_sup_eq_top :
    exactSubspace d ⊔ coexactSubspace e ⊔ harmonicSubspace d e = ⊤ := by
  have hd2 : Disjoint (exactSubspace d ⊔ coexactSubspace e) (harmonicSubspace d e) :=
    (Submodule.isOrtho_sup_left.mpr
      ⟨exact_ortho_harmonic d e, coexact_ortho_harmonic d e⟩).disjoint
  have hf2 := Submodule.finrank_sup_add_finrank_inf_eq
    (exactSubspace d ⊔ coexactSubspace e) (harmonicSubspace d e)
  rw [hd2.eq_bot, finrank_bot, add_zero] at hf2
  have hrk := LinearMap.finrank_range_add_finrank_ker (hodgeLaplacian d e : E1 →ₗ[ℝ] E1)
  have hle : Module.finrank ℝ (LinearMap.range (hodgeLaplacian d e : E1 →ₗ[ℝ] E1)) ≤
      Module.finrank ℝ ↑(exactSubspace d ⊔ coexactSubspace e) :=
    Submodule.finrank_mono (range_hodgeLaplacian_le d e)
  have hfin : Module.finrank ℝ ↑(exactSubspace d ⊔ coexactSubspace e ⊔ harmonicSubspace d e) =
      Module.finrank ℝ E1 := by
    apply le_antisymm (Submodule.finrank_le _)
    calc
      Module.finrank ℝ E1
          = Module.finrank ℝ (LinearMap.range (hodgeLaplacian d e : E1 →ₗ[ℝ] E1)) +
              Module.finrank ℝ (LinearMap.ker (hodgeLaplacian d e : E1 →ₗ[ℝ] E1)) := hrk.symm
      _ ≤ Module.finrank ℝ ↑(exactSubspace d ⊔ coexactSubspace e) +
            Module.finrank ℝ ↑(harmonicSubspace d e) := Nat.add_le_add hle le_rfl
      _ = Module.finrank ℝ ↑(exactSubspace d ⊔ coexactSubspace e ⊔ harmonicSubspace d e) :=
            hf2.symm
  exact Submodule.eq_top_of_finrank_eq hfin

private theorem proj_residual_mem_orthogonal (U V W : Submodule ℝ E1)
    (hUV : U ⟂ V) (hUW : U ⟂ W) (x : E1) :
    x - (U.starProjection x + V.starProjection x + W.starProjection x) ∈ Uᗮ := by
  apply (Submodule.mem_orthogonal U _).mpr
  intro u hu
  have hUu : ⟪u, U.starProjection x⟫_ℝ = ⟪u, x⟫_ℝ := by
    have h := Submodule.starProjection_inner_eq_zero (K := U) x u hu
    rw [inner_sub_left, sub_eq_zero] at h
    exact (real_inner_comm (U.starProjection x) u).trans
      (h.symm.trans (real_inner_comm x u).symm)
  have hVv : ⟪u, V.starProjection x⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal U (V.starProjection x)).mp
      (hUV.symm (Submodule.starProjection_apply_mem V x)) u hu
  have hWw : ⟪u, W.starProjection x⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal U (W.starProjection x)).mp
      (hUW.symm (Submodule.starProjection_apply_mem W x)) u hu
  simp only [inner_sub_right, inner_add_right]
  rw [hUu, hVv, hWw]
  simp

/-- The three Hodge projections sum to the identity whenever `e ∘L d = 0`. -/
theorem hodge_projections_sum_eq_id (hde : e ∘L d = 0) :
    gradientProjection d + coexactProjection e + harmonicProjection d e =
      ContinuousLinearMap.id ℝ E1 := by
  apply ContinuousLinearMap.ext
  intro x
  have h1 := proj_residual_mem_orthogonal (exactSubspace d) (coexactSubspace e)
    (harmonicSubspace d e) (exact_ortho_coexact d e hde) (exact_ortho_harmonic d e) x
  have h2 : x - ((exactSubspace d).starProjection x + (coexactSubspace e).starProjection x +
      (harmonicSubspace d e).starProjection x) ∈ (coexactSubspace e)ᗮ := by
    have h := proj_residual_mem_orthogonal (coexactSubspace e) (exactSubspace d)
      (harmonicSubspace d e) (exact_ortho_coexact d e hde).symm
      (coexact_ortho_harmonic d e) x
    rwa [add_comm ((coexactSubspace e).starProjection x) ((exactSubspace d).starProjection x)]
      at h
  have h3 : x - ((exactSubspace d).starProjection x + (coexactSubspace e).starProjection x +
      (harmonicSubspace d e).starProjection x) ∈ (harmonicSubspace d e)ᗮ := by
    have h := proj_residual_mem_orthogonal (harmonicSubspace d e) (exactSubspace d)
      (coexactSubspace e) (exact_ortho_harmonic d e).symm (coexact_ortho_harmonic d e).symm x
    rwa [add_comm ((harmonicSubspace d e).starProjection x) ((exactSubspace d).starProjection x),
      add_assoc,
      add_comm ((harmonicSubspace d e).starProjection x) ((coexactSubspace e).starProjection x),
      ← add_assoc] at h
  have hz : x - ((exactSubspace d).starProjection x + (coexactSubspace e).starProjection x +
      (harmonicSubspace d e).starProjection x) ∈
      (exactSubspace d ⊔ coexactSubspace e ⊔ harmonicSubspace d e)ᗮ := by
    rw [orthogonal_sup, orthogonal_sup]
    exact ⟨⟨h1, h2⟩, h3⟩
  rw [hodge_sup_eq_top d e, Submodule.top_orthogonal_eq_bot] at hz
  have hz0 : x - ((exactSubspace d).starProjection x + (coexactSubspace e).starProjection x +
      (harmonicSubspace d e).starProjection x) = 0 := (Submodule.mem_bot ℝ).mp hz
  simp only [add_apply, ContinuousLinearMap.id_apply,
    gradientProjection, coexactProjection, harmonicProjection]
  exact (sub_eq_zero.mp hz0).symm

/-- Under `e ∘L d = 0`, the solenoidal projection splits orthogonally into
coexact plus harmonic parts: `P_sol u = P_coexact u + P_harm u`. -/
theorem solenoidalProjection_eq_coexact_add_harmonic (hde : e ∘L d = 0) (u : E1) :
    solenoidalProjection d u = coexactProjection e u + harmonicProjection d e u := by
  have h1 := gradient_add_solenoidal d u
  have h2 : gradientProjection d u + coexactProjection e u + harmonicProjection d e u = u := by
    simpa [add_apply] using
      congrArg (fun f : E1 →L[ℝ] E1 => f u) (hodge_projections_sum_eq_id d e hde)
  have h3 : gradientProjection d u + solenoidalProjection d u =
      gradientProjection d u + (coexactProjection e u + harmonicProjection d e u) := by
    rw [h1, ← add_assoc, h2]
  exact add_left_cancel h3

/-- Full three-way Hodge Parseval identity under `e ∘L d = 0`:
`‖u‖² = ‖P_grad u‖² + ‖P_coexact u‖² + ‖P_harm u‖²`. -/
theorem hodge_parseval_three_way (hde : e ∘L d = 0) (u : E1) :
    ‖u‖ ^ 2 =
      ‖gradientProjection d u‖ ^ 2 + ‖coexactProjection e u‖ ^ 2 +
        ‖harmonicProjection d e u‖ ^ 2 := by
  have hco_harm : ⟪coexactProjection e u, harmonicProjection d e u⟫_ℝ = 0 := by
    have hc : coexactProjection e u ∈ coexactSubspace e :=
      Submodule.starProjection_apply_mem _ u
    have hh : harmonicProjection d e u ∈ harmonicSubspace d e :=
      Submodule.starProjection_apply_mem _ u
    exact (Submodule.mem_orthogonal (coexactSubspace e) _).mp
      ((coexact_ortho_harmonic d e).symm hh) _ hc
  have hsol : ‖solenoidalProjection d u‖ ^ 2 =
      ‖coexactProjection e u‖ ^ 2 + ‖harmonicProjection d e u‖ ^ 2 := by
    rw [solenoidalProjection_eq_coexact_add_harmonic d e hde u, norm_add_sq_real, hco_harm]
    ring
  rw [lerayHodge_parseval d u, hsol]
  ring

/-- Under `e ∘L d = 0`, `e u` depends only on the coexact component `P_coexact u`. -/
theorem e_apply_eq_coexact (hde : e ∘L d = 0) (u : E1) :
    e u = e (coexactProjection e u) := by
  have hsum : u = gradientProjection d u + coexactProjection e u + harmonicProjection d e u := by
    simpa [add_apply] using
      (congrArg (fun f : E1 →L[ℝ] E1 => f u) (hodge_projections_sum_eq_id d e hde)).symm
  have he_grad : e (gradientProjection d u) = 0 := by
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp (Submodule.starProjection_apply_mem (exactSubspace d) u)
    rw [show gradientProjection d u = d a from ha.symm, ← ContinuousLinearMap.comp_apply, hde]
    simp
  have he_harm : e (harmonicProjection d e u) = 0 :=
    ((isHarmonic_iff d e _).mp (Submodule.starProjection_apply_mem (harmonicSubspace d e) u)).1
  conv_lhs => rw [hsum]
  rw [map_add, map_add, he_grad, he_harm, zero_add, add_zero]

/-! ### Two-sided Rayleigh bounds -/

/-- General two-sided Rayleigh sandwich (valid even without `e ∘L d = 0`):
`0 ≤ ⟪x, Δ x⟫ ≤ (‖d‖² + ‖e‖²) * ‖x‖²`. -/
theorem rayleigh_bounds_general (x : E1) :
    0 ≤ ⟪x, hodgeLaplacian d e x⟫_ℝ ∧
      ⟪x, hodgeLaplacian d e x⟫_ℝ ≤ (‖d‖ ^ 2 + ‖e‖ ^ 2) * ‖x‖ ^ 2 := by
  refine ⟨inner_self_hodgeLaplacian_nonneg d e x, ?_⟩
  rw [inner_self_hodgeLaplacian]
  have hd_norm : ‖ContinuousLinearMap.adjoint d‖ = ‖d‖ :=
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint d
  have h1 : ‖(ContinuousLinearMap.adjoint d) x‖ ^ 2 ≤ ‖d‖ ^ 2 * ‖x‖ ^ 2 := by
    calc
      ‖(ContinuousLinearMap.adjoint d) x‖ ^ 2
          ≤ (‖ContinuousLinearMap.adjoint d‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ x) 2
      _ = ‖d‖ ^ 2 * ‖x‖ ^ 2 := by rw [hd_norm]; ring
  have h2 : ‖e x‖ ^ 2 ≤ ‖e‖ ^ 2 * ‖x‖ ^ 2 := by
    calc
      ‖e x‖ ^ 2 ≤ (‖e‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm e x) 2
      _ = ‖e‖ ^ 2 * ‖x‖ ^ 2 := by ring
  linarith

/-- Sharp two-sided Rayleigh sandwich for a complex (`e ∘L d = 0`): orthogonality
of `im d` and `im e*` cuts the upper constant from `‖d‖² + ‖e‖²` down to
`max (‖d‖²) (‖e‖²)`. -/
theorem rayleigh_bounds_of_complex (hde : e ∘L d = 0) (x : E1) :
    0 ≤ ⟪x, hodgeLaplacian d e x⟫_ℝ ∧
      ⟪x, hodgeLaplacian d e x⟫_ℝ ≤ max (‖d‖ ^ 2) (‖e‖ ^ 2) * ‖x‖ ^ 2 := by
  refine ⟨inner_self_hodgeLaplacian_nonneg d e x, ?_⟩
  rw [inner_self_hodgeLaplacian, adjoint_apply_eq_gradient d x, e_apply_eq_coexact d e hde x]
  have hd_norm : ‖ContinuousLinearMap.adjoint d‖ = ‖d‖ :=
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint d
  have h1 : ‖(ContinuousLinearMap.adjoint d) (gradientProjection d x)‖ ^ 2 ≤
      ‖d‖ ^ 2 * ‖gradientProjection d x‖ ^ 2 := by
    calc
      ‖(ContinuousLinearMap.adjoint d) (gradientProjection d x)‖ ^ 2
          ≤ (‖ContinuousLinearMap.adjoint d‖ * ‖gradientProjection d x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
      _ = ‖d‖ ^ 2 * ‖gradientProjection d x‖ ^ 2 := by rw [hd_norm]; ring
  have h2 : ‖e (coexactProjection e x)‖ ^ 2 ≤
      ‖e‖ ^ 2 * ‖coexactProjection e x‖ ^ 2 := by
    calc
      ‖e (coexactProjection e x)‖ ^ 2
          ≤ (‖e‖ * ‖coexactProjection e x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm e _) 2
      _ = ‖e‖ ^ 2 * ‖coexactProjection e x‖ ^ 2 := by ring
  set M := max (‖d‖ ^ 2) (‖e‖ ^ 2)
  have hM0 : 0 ≤ M := le_trans (sq_nonneg ‖d‖) (le_max_left _ _)
  have h1M : ‖d‖ ^ 2 * ‖gradientProjection d x‖ ^ 2 ≤ M * ‖gradientProjection d x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have h2M : ‖e‖ ^ 2 * ‖coexactProjection e x‖ ^ 2 ≤ M * ‖coexactProjection e x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hpar := hodge_parseval_three_way d e hde x
  have hsum : ‖gradientProjection d x‖ ^ 2 + ‖coexactProjection e x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [sq_nonneg ‖harmonicProjection d e x‖]
  calc
    ‖(ContinuousLinearMap.adjoint d) (gradientProjection d x)‖ ^ 2 +
        ‖e (coexactProjection e x)‖ ^ 2
        ≤ M * ‖gradientProjection d x‖ ^ 2 + M * ‖coexactProjection e x‖ ^ 2 := by linarith
    _ = M * (‖gradientProjection d x‖ ^ 2 + ‖coexactProjection e x‖ ^ 2) := by ring
    _ ≤ M * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hsum hM0

end HodgeLaplacian

/-! ### Explicit Rayleigh attainment witnesses and bridge to `Navier.Analysis.LerayProjection` -/

section HodgeWitnesses

open Navier.Analysis.LerayProjection

/-- Euclidean 2-space for the nondegenerate two-mode spectral Rayleigh witness. -/
abbrev E2Space := EuclideanSpace ℝ (Fin 2)

/-- First standard basis vector in `E2Space`. -/
def e2_0 : E2Space := EuclideanSpace.single 0 1

/-- Second standard basis vector in `E2Space`. -/
def e2_1 : E2Space := EuclideanSpace.single 1 1

/-- Standard basis vectors in `E3 = EuclideanSpace ℝ (Fin 3)`. -/
def e3_0 : E3 := EuclideanSpace.single 0 1
def e3_1 : E3 := EuclideanSpace.single 1 1
def e3_2 : E3 := EuclideanSpace.single 2 1

/-- Coboundary `d : ℝ →L[ℝ] E2Space`, `t ↦ (α * t, 0)`. -/
def twoModeD (α : ℝ) : ℝ →L[ℝ] E2Space :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (α • e2_0)

/-- Coboundary `e : E2Space →L[ℝ] ℝ`, `(x, y) ↦ β * y`. -/
def twoModeE (β : ℝ) : E2Space →L[ℝ] ℝ :=
  β • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)

/-- The two-mode fragment is an exact complex: `e ∘L d = 0`. -/
theorem twoMode_comp_eq_zero (α β : ℝ) :
    (twoModeE β).comp (twoModeD α) = 0 := by
  ext
  simp [twoModeE, twoModeD, e2_0]

/-- Adjoint of `twoModeD α` evaluates to `α * v 0`. -/
theorem twoModeD_adjoint_apply (α : ℝ) (v : E2Space) :
    ContinuousLinearMap.adjoint (twoModeD α) v = α * v 0 := by
  have h := ContinuousLinearMap.adjoint_inner_right (twoModeD α) (1 : ℝ) v
  have h1 : ⟪(1 : ℝ), ContinuousLinearMap.adjoint (twoModeD α) v⟫_ℝ =
      ContinuousLinearMap.adjoint (twoModeD α) v := by simp
  rw [h1] at h
  rw [h]
  simp [twoModeD, e2_0, PiLp.inner_apply]
  ring

/-- Exact quadratic form of the two-mode Hodge Laplacian:
`⟪v, Δ v⟫ = α² (v 0)² + β² (v 1)²`. -/
theorem twoMode_hodge_energy (α β : ℝ) (v : E2Space) :
    ⟪v, hodgeLaplacian (twoModeD α) (twoModeE β) v⟫_ℝ =
      α ^ 2 * (v 0) ^ 2 + β ^ 2 * (v 1) ^ 2 := by
  rw [inner_self_hodgeLaplacian, twoModeD_adjoint_apply]
  have he : twoModeE β v = β * v 1 := by simp [twoModeE]
  rw [he, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- Exact two-sided spectral Rayleigh pin on the two-mode complex for `0 ≤ α ≤ β`,
with explicit unit-norm attainment witnesses for BOTH the lower bound `α²` and
the upper bound `β²`. -/
theorem twoMode_rayleigh_two_sided_attained {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) :
    (∀ v : E2Space,
      α ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, hodgeLaplacian (twoModeD α) (twoModeE β) v⟫_ℝ ∧
      ⟪v, hodgeLaplacian (twoModeD α) (twoModeE β) v⟫_ℝ ≤ β ^ 2 * ‖v‖ ^ 2) ∧
    (‖e2_0‖ = 1 ∧ ⟪e2_0, hodgeLaplacian (twoModeD α) (twoModeE β) e2_0⟫_ℝ = α ^ 2 * ‖e2_0‖ ^ 2) ∧
    (‖e2_1‖ = 1 ∧ ⟪e2_1, hodgeLaplacian (twoModeD α) (twoModeE β) e2_1⟫_ℝ = β ^ 2 * ‖e2_1‖ ^ 2) := by
  have hsq : α ^ 2 ≤ β ^ 2 := by nlinarith
  have he0 : ‖e2_0‖ = 1 := by simp [e2_0]
  have he1 : ‖e2_1‖ = 1 := by simp [e2_1]
  refine ⟨?_, ⟨he0, ?_⟩, ⟨he1, ?_⟩⟩
  · intro v
    have hnorm : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    rw [twoMode_hodge_energy, hnorm]
    constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · rw [twoMode_hodge_energy, he0]
    simp [e2_0]
  · rw [twoMode_hodge_energy, he1]
    simp [e2_1]

/-- Three-mode Hodge complex on `E3`: exact along `e₀`, coexact along `e₁`,
harmonic along `e₂`. -/
def threeModeD : ℝ →L[ℝ] E3 :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e3_0

/-- Outgoing coboundary `e : E3 →L[ℝ] ℝ`, `v ↦ v 1`. -/
def threeModeE : E3 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)

theorem threeMode_comp_eq_zero : threeModeE.comp threeModeD = 0 := by
  ext
  simp [threeModeE, threeModeD, e3_0]

theorem threeModeD_adjoint_apply (v : E3) :
    ContinuousLinearMap.adjoint threeModeD v = v 0 := by
  have h := ContinuousLinearMap.adjoint_inner_right threeModeD (1 : ℝ) v
  have h1 : ⟪(1 : ℝ), ContinuousLinearMap.adjoint threeModeD v⟫_ℝ =
      ContinuousLinearMap.adjoint threeModeD v := by simp
  rw [h1] at h
  rw [h]
  simp [threeModeD, e3_0, PiLp.inner_apply]

theorem threeMode_hodge_energy (v : E3) :
    ⟪v, hodgeLaplacian threeModeD threeModeE v⟫_ℝ = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [inner_self_hodgeLaplacian, threeModeD_adjoint_apply]
  have he : threeModeE v = v 1 := by simp [threeModeE]
  rw [he, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- Sharpness witness for `rayleigh_bounds_of_complex`: on the three-mode
complex `threeModeD`, `threeModeE`, we have `‖d‖ = 1`, `‖e‖ = 1`, the lower
bound `0` is attained by the unit harmonic vector `e3_2`, and the sharp upper
bound `max (‖d‖²) (‖e‖²) = 1` is attained by both `e3_0` (exact) and `e3_1`
(coexact), strictly below the naive sum `‖d‖² + ‖e‖² = 2`. -/
theorem threeMode_rayleigh_sharpness :
    ‖threeModeD‖ = 1 ∧
    ‖threeModeE‖ = 1 ∧
    (‖e3_2‖ = 1 ∧ IsHarmonic threeModeD threeModeE e3_2 ∧
      ⟪e3_2, hodgeLaplacian threeModeD threeModeE e3_2⟫_ℝ = 0) ∧
    (‖e3_0‖ = 1 ∧ ⟪e3_0, hodgeLaplacian threeModeD threeModeE e3_0⟫_ℝ =
      max (‖threeModeD‖ ^ 2) (‖threeModeE‖ ^ 2) * ‖e3_0‖ ^ 2) ∧
    (‖e3_1‖ = 1 ∧ ⟪e3_1, hodgeLaplacian threeModeD threeModeE e3_1⟫_ℝ =
      max (‖threeModeD‖ ^ 2) (‖threeModeE‖ ^ 2) * ‖e3_1‖ ^ 2) := by
  have hnorm0 : ‖e3_0‖ = 1 := by simp [e3_0]
  have hnorm1 : ‖e3_1‖ = 1 := by simp [e3_1]
  have hnorm2 : ‖e3_2‖ = 1 := by simp [e3_2]
  have hnd : ‖threeModeD‖ = 1 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
      simp [threeModeD, norm_smul, hnorm0]
    · calc
        (1 : ℝ) = ‖threeModeD (1 : ℝ)‖ := by simp [threeModeD, hnorm0]
        _ ≤ ‖threeModeD‖ * ‖(1 : ℝ)‖ := ContinuousLinearMap.le_opNorm threeModeD (1 : ℝ)
        _ = ‖threeModeD‖ := by simp
  have hne : ‖threeModeE‖ = 1 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      have hv : |v 1| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (1 : Fin 3)
      simpa [threeModeE, Real.norm_eq_abs] using hv
    · have h := ContinuousLinearMap.le_opNorm threeModeE e3_1
      simpa [threeModeE, e3_1, hnorm1] using h
  refine ⟨hnd, hne, ⟨hnorm2, ?_, ?_⟩, ⟨hnorm0, ?_⟩, ⟨hnorm1, ?_⟩⟩
  · rw [← inner_self_hodgeLaplacian_eq_zero_iff, threeMode_hodge_energy]
    simp [e3_2]
  · rw [threeMode_hodge_energy]
    simp [e3_2]
  · rw [threeMode_hodge_energy, hnd, hne, hnorm0]
    simp [e3_0]
  · rw [threeMode_hodge_energy, hnd, hne, hnorm1]
    simp [e3_1]

/-- Frequencywise gradient operator `t ↦ t • q` on `E3`. -/
def freqGradMap (q : E3) : ℝ →L[ℝ] E3 :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) q

/-- The exact subspace of `freqGradMap q` is the frequency line `ℝ ∙ q`. -/
theorem exactSubspace_freqGradMap (q : E3) :
    exactSubspace (freqGradMap q) = ℝ ∙ q := by
  ext v
  simp only [exactSubspace, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    Submodule.mem_span_singleton, freqGradMap, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self]

/-- Bridge to `Navier.Analysis.LerayProjection`: the abstract Hodge solenoidal
projection for `freqGradMap q` is literally `euclideanLeray q`. -/
theorem solenoidalProjection_freqGradMap_eq_euclideanLeray (q : E3) :
    solenoidalProjection (freqGradMap q) = euclideanLeray q := by
  have hsub : solenoidalSubspace (freqGradMap q) = frequencyPlane q := by
    unfold solenoidalSubspace frequencyPlane
    rw [exactSubspace_freqGradMap]
  apply ContinuousLinearMap.ext
  intro v
  set x := solenoidalProjection (freqGradMap q) v
  set y := euclideanLeray q v
  have hx_mem : x ∈ frequencyPlane q := by
    rw [← hsub]
    exact Submodule.starProjection_apply_mem _ v
  have hy_mem : y ∈ frequencyPlane q :=
    Submodule.starProjection_apply_mem _ v
  have hdiff_mem : x - y ∈ frequencyPlane q :=
    Submodule.sub_mem _ hx_mem hy_mem
  have hx_ortho : ⟪v - x, x - y⟫_ℝ = 0 := by
    have hdiff_u : x - y ∈ solenoidalSubspace (freqGradMap q) := by
      rwa [hsub]
    exact Submodule.starProjection_inner_eq_zero (K := solenoidalSubspace (freqGradMap q))
      v (x - y) hdiff_u
  have hy_ortho : ⟪v - y, x - y⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero (K := frequencyPlane q) v (x - y) hdiff_mem
  have hzero : ⟪x - y, x - y⟫_ℝ = 0 := by
    have hlhs : ⟪x - y, x - y⟫_ℝ = ⟪(v - y) - (v - x), x - y⟫_ℝ := by
      congr 1
      abel
    rw [hlhs, inner_sub_left, hy_ortho, hx_ortho, sub_self]
  rw [real_inner_self_eq_norm_sq] at hzero
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Parseval energy conservation for `Navier.Analysis.LerayProjection.euclideanLeray`. -/
theorem euclideanLeray_parseval (q v : E3) :
    ‖v‖ ^ 2 = ‖gradientProjection (freqGradMap q) v‖ ^ 2 + ‖euclideanLeray q v‖ ^ 2 := by
  rw [← solenoidalProjection_freqGradMap_eq_euclideanLeray q]
  exact lerayHodge_parseval (freqGradMap q) v

end HodgeWitnesses

/-! ## Section 2: Discrete Madelung comoving seam current calculus -/

section MadelungSeamCurrent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Oriented Madelung edge current across an edge with kinetic weight `η` and
complex endpoint amplitudes `a, b : ℂ`:
`edgeCurrent η a b = 2 * η * Im(conj(a) * b) = 2 * η * (a.re * b.im - a.im * b.re)`. -/
def edgeCurrent (η : ℝ) (a b : ℂ) : ℝ :=
  2 * η * (a.re * b.im - a.im * b.re)

/-- Equivalent complex inner-imaginary form `2 * η * (star a * b).im`. -/
theorem edgeCurrent_eq_im_star_mul (η : ℝ) (a b : ℂ) :
    edgeCurrent η a b = 2 * η * (star a * b).im := by
  simp only [edgeCurrent, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Reversing the orientation of an edge negates its Madelung current. -/
theorem edgeCurrent_skew (η : ℝ) (a b : ℂ) :
    edgeCurrent η b a = -edgeCurrent η a b := by
  unfold edgeCurrent
  ring

/-- Diagonal (self-loop) Madelung edge current vanishes identically. -/
@[simp]
theorem edgeCurrent_self (η : ℝ) (a : ℂ) :
    edgeCurrent η a a = 0 := by
  unfold edgeCurrent
  ring

/-- Graph Madelung edge current matrix for coupling `κ` and wavefunction `ψ`. -/
def madelungFlux (κ : ι → ι → ℝ) (ψ : ι → ℂ) (i j : ι) : ℝ :=
  edgeCurrent (κ i j) (ψ i) (ψ j)

omit [Fintype ι] [DecidableEq ι] in
/-- Symmetric couplings yield a skew-symmetric Madelung flux matrix. -/
theorem madelungFlux_skew (κ : ι → ι → ℝ) (ψ : ι → ℂ)
    (hsym : ∀ i j, κ i j = κ j i) (i j : ι) :
    madelungFlux κ ψ j i = -madelungFlux κ ψ i j := by
  simp only [madelungFlux, ← hsym i j]
  exact edgeCurrent_skew (κ i j) (ψ i) (ψ j)

omit [Fintype ι] [DecidableEq ι] in
/-- Diagonal entries of the Madelung flux matrix vanish. -/
@[simp]
theorem madelungFlux_diag (κ : ι → ι → ℝ) (ψ : ι → ℂ) (i : ι) :
    madelungFlux κ ψ i i = 0 :=
  edgeCurrent_self (κ i i) (ψ i)

/-- Oriented cut current leaving a finite region `S ⊆ ι`:
`cutCurrent J S = ∑_{i ∈ S} ∑_{j ∈ Sᶜ} J i j`. -/
def cutCurrent (J : ι → ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, J i j

/-- Exact bridge to `Navier.Analysis.VortexSeamFlux.cutFlux` on `Finset.univ`. -/
theorem cutCurrent_eq_vortexSeamCutFlux (J : ι → ι → ℝ) (S : Finset ι) :
    cutCurrent J S = Navier.Analysis.VortexSeamFlux.cutFlux Finset.univ S J := by
  simp only [cutCurrent, Navier.Analysis.VortexSeamFlux.cutFlux, Finset.compl_eq_univ_sdiff]

/-- Discrete Gauss / Stokes divergence theorem on a finite graph: summing site
divergences over `S` cancels all interior edges and equals `cutCurrent J S`.
Directly delegates to `Navier.Analysis.VortexSeamFlux.sum_flux_eq_cut`. -/
theorem sum_divergence_eq_cutCurrent (J : ι → ι → ℝ)
    (hJ : ∀ i j, J j i = -J i j) (S : Finset ι) :
    (∑ i ∈ S, ∑ j : ι, J i j) = cutCurrent J S := by
  have hdiag : ∀ i, J i i = 0 := fun i => by
    have h := hJ i i
    linarith
  rw [cutCurrent_eq_vortexSeamCutFlux]
  exact Navier.Analysis.VortexSeamFlux.sum_flux_eq_cut (Finset.subset_univ S) J hJ hdiag

/-- Specialization of the discrete Gauss / Stokes theorem to `madelungFlux`. -/
theorem sum_divergence_madelungFlux_eq_cutCurrent (κ : ι → ι → ℝ) (ψ : ι → ℂ)
    (hsym : ∀ i j, κ i j = κ j i) (S : Finset ι) :
    (∑ i ∈ S, ∑ j : ι, madelungFlux κ ψ i j) = cutCurrent (madelungFlux κ ψ) S :=
  sum_divergence_eq_cutCurrent (madelungFlux κ ψ) (madelungFlux_skew κ ψ hsym) S

/-- Reversing the region to its complement negates the oriented cut current. -/
theorem cutCurrent_compl (J : ι → ι → ℝ) (hJ : ∀ i j, J j i = -J i j) (S : Finset ι) :
    cutCurrent J Sᶜ = -cutCurrent J S := by
  unfold cutCurrent
  rw [compl_compl, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => hJ i j

/-- Reindexing (label shear) invariance of `cutCurrent` under any bijection. -/
theorem cutCurrent_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (J : ι → ι → ℝ) (S : Finset ι) :
    cutCurrent (fun i j => J (e.symm i) (e.symm j)) (S.map e.toEmbedding) =
      cutCurrent J S := by
  have hc : (Sᶜ).map e.toEmbedding = (S.map e.toEmbedding)ᶜ := by
    ext j
    obtain ⟨i, rfl⟩ := e.surjective j
    simp
  rw [cutCurrent, ← hc, cutCurrent]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]

/-- Real diagonal potential plus symmetric graph Laplacian Hamiltonian. -/
def graphHamiltonian (κ : ι → ι → ℝ) (V u : ι → ℝ) (i : ι) : ℝ :=
  V i * u i + ∑ j : ι, κ i j * (u i - u j)

omit [DecidableEq ι] in
/-- Local density-rate algebraic identity: the real diagonal potential cancels
and the kinetic coupling yields minus the outgoing Madelung divergence. -/
theorem graphHamiltonian_density_rate (κ : ι → ι → ℝ) (V a b : ι → ℝ) (i : ι) :
    2 * a i * graphHamiltonian κ V b i - 2 * b i * graphHamiltonian κ V a i =
      -(∑ j : ι, madelungFlux κ (fun k => ⟨a k, b k⟩) i j) := by
  unfold graphHamiltonian
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have h : (∑ j : ι, (2 * a i * (κ i j * (b i - b j)) -
        2 * b i * (κ i j * (a i - a j)))) =
      ∑ j : ι, -madelungFlux κ (fun k => ⟨a k, b k⟩) i j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold madelungFlux edgeCurrent
    dsimp
    ring
  rw [← h, Finset.sum_sub_distrib]
  ring

/-- Finite graph Schrödinger continuity law for a comoving cell `S`:
`d/dt (∑_{i ∈ S} ‖ψ_i(t)‖²) = -cutCurrent (madelungFlux κ (ψ(t))) S`. -/
theorem hasDerivAt_wave_mass (κ : ι → ι → ℝ) (V : ι → ℝ) (ψ : ι → ℝ → ℂ)
    (t : ℝ) (S : Finset ι) (hsym : ∀ i j, κ i j = κ j i)
    (ha : ∀ i, HasDerivAt (fun s => (ψ i s).re)
      (graphHamiltonian κ V (fun j => (ψ j t).im) i) t)
    (hb : ∀ i, HasDerivAt (fun s => (ψ i s).im)
      (-graphHamiltonian κ V (fun j => (ψ j t).re) i) t) :
    HasDerivAt (fun s => ∑ i ∈ S, Complex.normSq (ψ i s))
      (-cutCurrent (madelungFlux κ (fun j => ψ j t)) S) t := by
  have hsite : ∀ i : ι, HasDerivAt (fun s => Complex.normSq (ψ i s))
      (-(∑ j : ι, madelungFlux κ (fun j => ψ j t) i j)) t := by
    intro i
    have hd := ((ha i).pow 2).add ((hb i).pow 2)
    convert hd using 1
    · ext s
      simp [Complex.normSq_apply, pow_two]
    · rw [← graphHamiltonian_density_rate κ V (fun j => (ψ j t).re) (fun j => (ψ j t).im) i]
      ring
  have hd := HasDerivAt.fun_sum (u := S) (fun i _ => hsite i)
  rw [Finset.sum_neg_distrib,
    sum_divergence_madelungFlux_eq_cutCurrent κ (fun j => ψ j t) hsym S] at hd
  exact hd

/-! ### Exact two-sided Madelung flux envelope, attainment, and phase-blindness obstruction -/

/-- Sharp single-edge Madelung current bound:
`|edgeCurrent η a b| ≤ 2 * |η| * ‖a‖ * ‖b‖`. -/
theorem abs_edgeCurrent_le (η : ℝ) (a b : ℂ) :
    |edgeCurrent η a b| ≤ 2 * |η| * ‖a‖ * ‖b‖ := by
  rw [edgeCurrent_eq_im_star_mul]
  have hw := Complex.abs_im_le_norm (star a * b)
  rw [norm_mul, norm_star] at hw
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc (2 * |η|)]
  exact mul_le_mul_of_nonneg_left hw (by positivity)

/-- Exact two-sided Madelung cut-current envelope:
`|cutCurrent (madelungFlux κ ψ) S| ≤ 2 * ∑_{i ∈ S} ∑_{j ∈ Sᶜ} |κ i j| * ‖ψ i‖ * ‖ψ j‖`. -/
theorem abs_cutCurrent_le (κ : ι → ι → ℝ) (ψ : ι → ℂ) (S : Finset ι) :
    |cutCurrent (madelungFlux κ ψ) S| ≤
      2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, |κ i j| * ‖ψ i‖ * ‖ψ j‖ := by
  have hfactor :
      2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, |κ i j| * ‖ψ i‖ * ‖ψ j‖ =
        ∑ i ∈ S, ∑ j ∈ Sᶜ, 2 * |κ i j| * ‖ψ i‖ * ‖ψ j‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfactor]
  unfold cutCurrent
  calc
    |∑ i ∈ S, ∑ j ∈ Sᶜ, madelungFlux κ ψ i j|
        ≤ ∑ i ∈ S, |∑ j ∈ Sᶜ, madelungFlux κ ψ i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, 2 * |κ i j| * ‖ψ i‖ * ‖ψ j‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        |∑ j ∈ Sᶜ, madelungFlux κ ψ i j|
            ≤ ∑ j ∈ Sᶜ, |madelungFlux κ ψ i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Sᶜ, 2 * |κ i j| * ‖ψ i‖ * ‖ψ j‖ :=
          Finset.sum_le_sum fun j _ => abs_edgeCurrent_le _ _ _

/-- Quarter-turn attainment wavefunction across the cut `S`: real on `S` and
purely imaginary (with sign `s ∈ {±1}`) on `Sᶜ`. -/
def cutWave (S : Finset ι) (r : ι → ℝ) (s : ℝ) (i : ι) : ℂ :=
  if i ∈ S then ⟨r i, 0⟩ else ⟨0, s * r i⟩

omit [Fintype ι] in
/-- For `s² = 1`, `cutWave S r s` has exact site density `r i ^ 2`. -/
theorem cutWave_mass (S : Finset ι) (r : ι → ℝ) (s : ℝ) (hs : s ^ 2 = 1) (i : ι) :
    Complex.normSq (cutWave S r s i) = r i ^ 2 := by
  by_cases hi : i ∈ S
  · simp [cutWave, hi, Complex.normSq_apply, pow_two]
  · simp [cutWave, hi, Complex.normSq_apply, ← pow_two, mul_pow, hs]

/-- Exact cut current of `cutWave S r s`: `s * (2 * ∑_{i ∈ S} ∑_{j ∈ Sᶜ} κ i j * r i * r j)`. -/
theorem cutWave_current (κ : ι → ι → ℝ) (S : Finset ι) (r : ι → ℝ) (s : ℝ) :
    cutCurrent (madelungFlux κ (cutWave S r s)) S =
      s * (2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, κ i j * r i * r j) := by
  unfold cutCurrent
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ∉ S := Finset.mem_compl.mp hj
  simp [madelungFlux, edgeCurrent, cutWave, hi, hj']
  ring

/-- Exact two-sided attainment of the Madelung flux envelope: for nonnegative
couplings `κ ≥ 0` and prescribed amplitudes `r ≥ 0`, every wavefunction with
site density `r²` lies in `[-B, +B]`, and BOTH `+B` and `-B` are attained by
`cutWave S r 1` and `cutWave S r (-1)`. -/
theorem cutCurrent_bounds_attained (κ : ι → ι → ℝ) (hκ : ∀ i j, 0 ≤ κ i j)
    (S : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    let B := 2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, κ i j * r i * r j
    (∀ ψ : ι → ℂ, (∀ i, Complex.normSq (ψ i) = r i ^ 2) →
      -B ≤ cutCurrent (madelungFlux κ ψ) S ∧ cutCurrent (madelungFlux κ ψ) S ≤ B) ∧
    (∃ ψ : ι → ℂ, (∀ i, Complex.normSq (ψ i) = r i ^ 2) ∧
      cutCurrent (madelungFlux κ ψ) S = B) ∧
    (∃ ψ : ι → ℂ, (∀ i, Complex.normSq (ψ i) = r i ^ 2) ∧
      cutCurrent (madelungFlux κ ψ) S = -B) := by
  dsimp
  refine ⟨?_, ⟨cutWave S r 1, cutWave_mass S r 1 (by norm_num), ?_⟩,
    ⟨cutWave S r (-1), cutWave_mass S r (-1) (by norm_num), ?_⟩⟩
  · intro ψ hψ
    have hnorm (i : ι) : ‖ψ i‖ = r i := by
      rw [Complex.norm_def, hψ i, Real.sqrt_sq (hr i)]
    have habs (i j : ι) : |κ i j| = κ i j := abs_of_nonneg (hκ i j)
    have hb := abs_cutCurrent_le κ ψ S
    simpa only [hnorm, habs, abs_le] using hb
  · simpa only [one_mul] using cutWave_current κ S r 1
  · simpa only [neg_one_mul] using cutWave_current κ S r (-1)

/-- Density phase-blindness obstruction: whenever the attainable cut flux is
strictly positive, no function of the microscopic site densities `i ↦ |ψ i|²`
alone can recover `cutCurrent (madelungFlux κ ψ) S`. -/
theorem density_does_not_recover_cutCurrent (κ : ι → ι → ℝ)
    (S : Finset ι) (r : ι → ℝ)
    (hflow : 0 < 2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, κ i j * r i * r j) :
    ¬ ∃ read : (ι → ℝ) → ℝ, ∀ ψ : ι → ℂ,
      read (fun i => Complex.normSq (ψ i)) = cutCurrent (madelungFlux κ ψ) S := by
  rintro ⟨read, h⟩
  have hp := h (cutWave S r 1)
  have hm := h (cutWave S r (-1))
  simp only [cutWave_mass S r 1 (by norm_num), cutWave_mass S r (-1) (by norm_num),
    cutWave_current, one_mul, neg_one_mul] at hp hm
  linarith

/-- Sharp minimax obstruction for density-only predictors: at fixed site
densities `r²`, every constant estimate `c` suffers worst-case absolute error
at least `B`, and `c = 0` attains exact worst-case error `≤ B`. -/
theorem density_only_minimax (κ : ι → ι → ℝ) (hκ : ∀ i j, 0 ≤ κ i j)
    (S : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    let B := 2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, κ i j * r i * r j
    (∀ c : ℝ, ∃ ψ : ι → ℂ, (∀ i, Complex.normSq (ψ i) = r i ^ 2) ∧
      B ≤ |c - cutCurrent (madelungFlux κ ψ) S|) ∧
    (∀ ψ : ι → ℂ, (∀ i, Complex.normSq (ψ i) = r i ^ 2) →
      |0 - cutCurrent (madelungFlux κ ψ) S| ≤ B) := by
  dsimp
  obtain ⟨bounds, ⟨upper, hu, hu'⟩, ⟨lower, hl, hl'⟩⟩ :=
    cutCurrent_bounds_attained κ hκ S r hr
  constructor
  · intro c
    by_cases hc : 0 ≤ c
    · refine ⟨lower, hl, ?_⟩
      rw [hl']
      exact le_trans (by linarith) (le_abs_self _)
    · refine ⟨upper, hu, ?_⟩
      rw [hu']
      exact le_trans (by linarith) (neg_le_abs _)
  · intro ψ hψ
    rw [zero_sub, abs_neg, abs_le]
    exact bounds ψ hψ

end MadelungSeamCurrent

/-! ## Section 3: Prime-arity boundary optimization -/

section PrimeArityBoundary

/-- Periodic (Ramond / integer-label) residue reflection on `{0, ..., m - 1}`:
`r m 0 = 0` and `r m n = m - n` for `n > 0`. -/
def r (m n : ℕ) : ℕ :=
  if n = 0 then 0 else m - n

/-- Antiperiodic (Neveu–Schwarz / half-integer-label) residue reflection on
`{0, ..., m - 1}`: `ns m n = m - 1 - n`. -/
def ns (m n : ℕ) : ℕ :=
  m - 1 - n

theorem r_inv (m n : ℕ) (h : n < m) : r m n < m ∧ r m (r m n) = n := by
  by_cases hz : n = 0
  · subst n
    simp [r, h]
  · have hp : m - n ≠ 0 := by omega
    simp [r, hz, hp]
    omega

theorem ns_inv (m n : ℕ) (h : n < m) : ns m n < m ∧ ns m (ns m n) = n := by
  unfold ns
  omega

/-- Fixed points of `r` and `ns` at odd arity `m = 2k + 1`: `r` fixes uniquely
`0`, and `ns` fixes uniquely the midpoint `k`. -/
theorem odd_fixed_iff (k n : ℕ) (h : n < 2 * k + 1) :
    (r (2 * k + 1) n = n ↔ n = 0) ∧ (ns (2 * k + 1) n = n ↔ n = k) := by
  unfold r ns
  split <;> omega

/-- Fixed points of `r` and `ns` at even arity `m = 2k`: `r` fixes both `0`
and `k`, while `ns` has no fixed point at all. -/
theorem even_fixed_iff (k n : ℕ) (h : n < 2 * k) :
    (r (2 * k) n = n ↔ n = 0 ∨ n = k) ∧ ns (2 * k) n ≠ n := by
  unfold r ns
  split <;> omega

/-- Sector-switching composition `r ∘ ns` is the cyclic unit shift mod `m`. -/
theorem switch_apply (m n : ℕ) (h : n < m) :
    r m (ns m n) = (if n + 1 = m then 0 else n + 1) := by
  unfold r ns
  split <;> split <;> omega

/-- For `m > 1`, the sector-switching map `r ∘ ns` is a derangement. -/
theorem switch_opaque (m n : ℕ) (h : n < m) (hm : 1 < m) :
    r m (ns m n) ≠ n := by
  rw [switch_apply m n h]
  split <;> omega

/-- Ramond (periodic) boundary involution as a permutation of `Fin m`. -/
def R (m : ℕ) : Equiv.Perm (Fin m) where
  toFun i := ⟨r m i, (r_inv m i i.isLt).1⟩
  invFun i := ⟨r m i, (r_inv m i i.isLt).1⟩
  left_inv i := Fin.ext (r_inv m i i.isLt).2
  right_inv i := Fin.ext (r_inv m i i.isLt).2

/-- Neveu–Schwarz (antiperiodic) boundary involution as a permutation of `Fin m`. -/
def NS (m : ℕ) : Equiv.Perm (Fin m) where
  toFun i := ⟨ns m i, (ns_inv m i i.isLt).1⟩
  invFun i := ⟨ns m i, (ns_inv m i i.isLt).1⟩
  left_inv i := Fin.ext (ns_inv m i i.isLt).2
  right_inv i := Fin.ext (ns_inv m i i.isLt).2

/-- Landauer seam conductance of a finite sheet permutation `σ`:
`seamConductance σ = 2 * #{i | σ i = i}` (in units of `e²/h`). -/
def seamConductance {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) : ℝ :=
  2 * ((Finset.univ.filter (fun i => σ i = i)).card : ℝ)

/-- Sum-of-indicators form of `seamConductance`. -/
theorem seamConductance_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    seamConductance σ = 2 * ∑ i : ι, (if σ i = i then (1 : ℝ) else 0) := by
  simp [seamConductance]

/-- Trace form of `seamConductance`: twice the trace of the permutation matrix. -/
theorem seamConductance_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    seamConductance σ = 2 * Matrix.trace (σ.permMatrix ℝ) := by
  rw [seamConductance_eq_sum]
  unfold Matrix.trace Matrix.diag
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if σ i = i then (1 : ℝ) else 0) = (σ.toPEquiv.toMatrix : Matrix ι ι ℝ) i i
  rw [PEquiv.toMatrix_apply]
  simp [Equiv.toPEquiv_apply]

/-- Exact two-sided seam-conductance sandwich on any finite sheet set:
`0 ≤ seamConductance σ ≤ 2 * |ι|`. -/
theorem seamConductance_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    0 ≤ seamConductance σ ∧ seamConductance σ ≤ 2 * (Fintype.card ι : ℝ) := by
  unfold seamConductance
  constructor
  · positivity
  · gcongr
    exact Finset.card_filter_le _ _

/-- Specialization of the two-sided seam-conductance sandwich to `Fin m`:
`0 ≤ seamConductance σ ≤ 2 * m`. -/
theorem seamConductance_fin_sandwich {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    0 ≤ seamConductance σ ∧ seamConductance σ ≤ 2 * (m : ℝ) := by
  simpa only [Fintype.card_fin] using seamConductance_sandwich σ

/-- Lower endpoint characterization: `seamConductance σ = 0 ↔ ∀ i, σ i ≠ i`
(the opaque / derangement locus). -/
theorem seamConductance_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    seamConductance σ = 0 ↔ ∀ i, σ i ≠ i := by
  unfold seamConductance
  rw [mul_eq_zero]
  simp

/-- Upper endpoint characterization: `seamConductance σ = 2 * |ι| ↔ σ = 1`
(the fully transparent identity seam). -/
theorem seamConductance_max_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    seamConductance σ = 2 * (Fintype.card ι : ℝ) ↔ σ = 1 := by
  unfold seamConductance
  rw [mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)]
  norm_cast
  rw [← Finset.card_univ (α := ι), Finset.card_filter_eq_iff]
  constructor
  · intro h
    ext i
    exact h i (Finset.mem_univ i)
  · intro h
    subst σ
    simp

/-- Upper endpoint attainment on `Fin m`: `σ = 1` attains `2 * m`. -/
@[simp]
theorem seamConductance_one {m : ℕ} :
    seamConductance (1 : Equiv.Perm (Fin m)) = 2 * (m : ℝ) := by
  simpa only [Fintype.card_fin] using (seamConductance_max_iff (1 : Equiv.Perm (Fin m))).2 rfl

/-- Universal positive-conductance quantum floor: any seam with strictly
positive conductance has conductance at least `2`. -/
theorem seamConductance_pos_ge_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (hpos : 0 < seamConductance σ) :
    2 ≤ seamConductance σ := by
  unfold seamConductance at hpos ⊢
  have hcard_pos : 0 < (Finset.univ.filter (fun i => σ i = i)).card := by
    by_contra h
    push Not at h
    have hz : (Finset.univ.filter (fun i => σ i = i)).card = 0 := Nat.le_zero.mp h
    rw [hz] at hpos
    norm_num at hpos
  have h1 : (1 : ℝ) ≤ ((Finset.univ.filter (fun i => σ i = i)).card : ℝ) := by
    exact_mod_cast hcard_pos
  linarith

/-- Minimum positive conductance characterization: `seamConductance σ = 2` iff
`σ` fixes a unique sheet. -/
theorem seamConductance_eq_two_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    seamConductance σ = 2 ↔ ∃! i, σ i = i := by
  unfold seamConductance
  have h2 : (2 : ℝ) * ((Finset.univ.filter (fun i => σ i = i)).card : ℝ) = 2 ↔
      (Finset.univ.filter (fun i => σ i = i)).card = 1 := by
    constructor
    · intro h
      have h1 : ((Finset.univ.filter (fun i => σ i = i)).card : ℝ) = 1 := by linarith
      exact_mod_cast h1
    · intro h
      rw [h]
      norm_num
  rw [h2, Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_, ?_⟩
    · have : a ∈ Finset.univ.filter (fun i => σ i = i) := by rw [ha]; simp
      exact (Finset.mem_filter.mp this).2
    · intro b hb
      have : b ∈ ({a} : Finset ι) := by rw [← ha]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
      exact Finset.mem_singleton.mp this
  · rintro ⟨a, ha, huniq⟩
    refine ⟨a, ?_⟩
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hb => huniq b hb, fun hb => hb ▸ ha⟩

/-- Odd-arity parity theorem: for every `k : ℕ`, both `R (2k + 1)` and
`NS (2k + 1)` achieve exact minimum positive conductance `2`. -/
theorem oddGain (k : ℕ) :
    seamConductance (R (2 * k + 1)) = 2 ∧ seamConductance (NS (2 * k + 1)) = 2 := by
  constructor
  · rw [seamConductance_eq_two_iff]
    refine ⟨⟨0, by omega⟩, ?_, ?_⟩
    · apply Fin.ext
      exact ((odd_fixed_iff k 0 (by omega)).1).2 rfl
    · intro i hi
      apply Fin.ext
      exact ((odd_fixed_iff k i i.isLt).1).1 (congrArg Fin.val hi)
  · rw [seamConductance_eq_two_iff]
    refine ⟨⟨k, by omega⟩, ?_, ?_⟩
    · apply Fin.ext
      exact ((odd_fixed_iff k k (by omega)).2).2 rfl
    · intro i hi
      apply Fin.ext
      exact ((odd_fixed_iff k i i.isLt).2).1 (congrArg Fin.val hi)

/-- Even-arity parity theorem: for every `k > 0`, `R (2k)` doubles to `4` while
`NS (2k)` collapses to `0` (imbalanced, opaque antiperiodic sector). -/
theorem evenGain (k : ℕ) (hk : 0 < k) :
    seamConductance (R (2 * k)) = 4 ∧ seamConductance (NS (2 * k)) = 0 := by
  let a : Fin (2 * k) := ⟨0, by omega⟩
  let b : Fin (2 * k) := ⟨k, by omega⟩
  have hab : a ≠ b := fun h => (Nat.ne_of_gt hk) (congrArg Fin.val h).symm
  constructor
  · have hfilter : Finset.univ.filter (fun i : Fin (2 * k) => R (2 * k) i = i) = {a, b} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      exact (even_fixed_iff k i i.isLt).1
    unfold seamConductance
    rw [hfilter, Finset.card_pair hab]
    norm_num
  · rw [seamConductance_zero_iff]
    intro i h
    exact (even_fixed_iff k i i.isLt).2 (congrArg Fin.val h)

/-- Mixed sector-switching theorem: `R m * NS m` is opaque (`seamConductance = 0`)
for every `m > 1` (witnessing lower-endpoint attainment `0` for all `m > 1`). -/
theorem mixedGain (m : ℕ) (hm : 1 < m) :
    seamConductance (R m * NS m) = 0 := by
  rw [seamConductance_zero_iff]
  intro i h
  exact switch_opaque m i i.isLt hm (congrArg Fin.val h)

/-- Prime-arity conductance theorem: every odd prime `p` (`Nat.Prime p`, `p ≠ 2`)
gives balanced minimum-positive conductance `2` on both `R` and `NS` sectors. -/
theorem oddPrimeGain (p : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2) :
    seamConductance (R p) = 2 ∧ seamConductance (NS p) = 2 := by
  rcases hp.eq_two_or_odd with rfl | hmod
  · exact absurd rfl hodd
  · obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    rw [hk]
    exact oddGain k

/-- Complete prime-arity parity dichotomy: `p = 2` is imbalanced `(4, 0)`,
whereas every odd prime `p ≠ 2` is balanced `(2, 2)`. -/
theorem prime_parity_dichotomy (p : ℕ) (hp : Nat.Prime p) :
    (p = 2 → seamConductance (R p) = 4 ∧ seamConductance (NS p) = 0) ∧
    (p ≠ 2 → seamConductance (R p) = 2 ∧ seamConductance (NS p) = 2) := by
  refine ⟨?_, oddPrimeGain p hp⟩
  rintro rfl
  simpa using evenGain 1 one_pos

/-! ### Exact signed-window resolution and half-window non-divisibility -/

/-- Exact divisibility resolution inside the open symmetric interval `(-m, m)`:
for `m > 0` and `-m < n < m`, `m ∣ n ↔ n = 0`. -/
theorem resolved (m n : ℤ) (hm : 0 < m) (h : -m < n ∧ n < m) :
    m ∣ n ↔ n = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    by_cases hq : q = 0
    · simp [hq]
    · rcases show q ≤ -1 ∨ 1 ≤ q by omega with hl | hr
      · have H := Int.mul_le_mul_of_nonneg_left hl (show 0 ≤ m by omega)
        simp at H
        omega
      · have H := Int.mul_le_mul_of_nonneg_left hr (show 0 ≤ m by omega)
        simp at H
        omega
  · rintro rfl
    exact ⟨0, by simp⟩

/-- Exact signed-window resolution iff: for `|2 * n| < m`,
`m ∣ (2 * n) ↔ n = 0`. -/
theorem signedWindow_iff (m n : ℤ) (h : |2 * n| < m) :
    m ∣ (2 * n) ↔ n = 0 := by
  have habs := abs_lt.mp h
  have hm : 0 < m := by linarith [abs_nonneg (2 * n)]
  rw [resolved m (2 * n) hm habs]
  omega

/-- Half-window non-divisibility: for `|2 * n + 1| < m`, `¬ m ∣ (2 * n + 1)`
(no antiperiodic half-integer mode aliases to zero inside the signed window). -/
theorem halfWindow_not_dvd (m n : ℤ) (h : |2 * n + 1| < m) :
    ¬ m ∣ (2 * n + 1) := by
  have habs := abs_lt.mp h
  have hm : 0 < m := by linarith [abs_nonneg (2 * n + 1)]
  rw [resolved m (2 * n + 1) hm habs]
  omega

/-- Boundary sharpness obstruction: at even arity `m = 2k` (`k > 0`), the
midpoint `n = k` hits `|2 * n| = m` and aliases to zero (`m ∣ 2k` with `k ≠ 0`). -/
theorem even_boundary_aliasing (k : ℕ) (hk : 0 < k) :
    |(2 : ℤ) * k| = (2 * k : ℤ) ∧
    ((2 * k : ℤ) ∣ (2 * k : ℤ) ∧ (k : ℤ) ≠ 0) := by
  refine ⟨abs_of_nonneg (by positivity), dvd_refl _, by omega⟩

/-- At odd arity `m = 2k + 1`, every integer winding in the full closed
symmetric window `|n| ≤ k` satisfies `|2 * n| < m` and resolves uniquely. -/
theorem odd_window_full_resolution (k : ℕ) (n : ℤ) (hn : |n| ≤ k) :
    ((2 * k + 1 : ℕ) : ℤ) ∣ (2 * n) ↔ n = 0 := by
  apply signedWindow_iff
  have habs := abs_le.mp hn
  rw [abs_lt]
  omega

/-! ### Uniqueness of odd-prime arity as the balanced minimum-positive boundary class -/

/-- Across all arities `m : ℕ`, balanced positive conductance on both `R` and
`NS` sectors holds iff `m` is odd — and whenever it holds, both sectors attain
the exact universal positive-conductance minimum `2`. -/
theorem balanced_min_positive_iff (m : ℕ) :
    (0 < seamConductance (R m) ∧ 0 < seamConductance (NS m) ∧
      seamConductance (R m) = seamConductance (NS m)) ↔ Odd m := by
  constructor
  · rintro ⟨hR, hNS, _⟩
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [seamConductance] at hR
      · have hev := evenGain k hk
        rw [show k + k = 2 * k by omega] at hNS
        rw [hev.2] at hNS
        linarith
    · exact hodd
  · rintro ⟨k, rfl⟩
    have ho := oddGain k
    rw [ho.1, ho.2]
    norm_num

/-- **Odd-prime boundary optimality theorem**: among all prime arities
`p : ℕ` (`Nat.Prime p`), odd primes (`p ≠ 2`) are the UNIQUE prime class
achieving balanced positive conductance on both `R` and `NS` sectors; moreover,
every odd prime simultaneously:
1. attains the universal positive-conductance minimum `2` on both `R p` and `NS p`;
2. keeps the mixed sector-switching seam `R p * NS p` completely opaque (`0`);
3. resolves every signed winding `|n| ≤ (p - 1) / 2` uniquely modulo `p` with
   zero half-integer aliasing. -/
theorem odd_prime_unique_balanced_min_positive (p : ℕ) (hp : Nat.Prime p) :
    ((0 < seamConductance (R p) ∧ 0 < seamConductance (NS p) ∧
        seamConductance (R p) = seamConductance (NS p)) ↔ p ≠ 2) ∧
    (p ≠ 2 →
      seamConductance (R p) = 2 ∧
      seamConductance (NS p) = 2 ∧
      (∀ σ : Equiv.Perm (Fin p), 0 < seamConductance σ →
        seamConductance (R p) ≤ seamConductance σ ∧
        seamConductance (NS p) ≤ seamConductance σ) ∧
      seamConductance (R p * NS p) = 0 ∧
      (∀ n : ℤ, |2 * n| < (p : ℤ) → ((p : ℤ) ∣ 2 * n ↔ n = 0)) ∧
      (∀ n : ℤ, |2 * n + 1| < (p : ℤ) → ¬ (p : ℤ) ∣ (2 * n + 1))) := by
  constructor
  · rw [balanced_min_positive_iff]
    constructor
    · intro hodd h2
      subst h2
      rcases hodd with ⟨k, hk⟩
      omega
    · intro hne2
      rcases hp.eq_two_or_odd with rfl | hmod
      · exact absurd rfl hne2
      · exact ⟨p / 2, by omega⟩
  · intro hne2
    have hgain := oddPrimeGain p hp hne2
    refine ⟨hgain.1, hgain.2, ?_, mixedGain p hp.one_lt,
      fun n hn => signedWindow_iff (p : ℤ) n hn,
      fun n hn => halfWindow_not_dvd (p : ℤ) n hn⟩
    intro σ hpos
    have hfloor := seamConductance_pos_ge_two σ hpos
    rw [hgain.1, hgain.2]
    exact ⟨hfloor, hfloor⟩

end PrimeArityBoundary

/-! ## Section 4: Unified Hodge–Madelung–Prime-Arity boundary theorem -/

section UnifiedBoundary

variable {E0 E1 E2 : Type*}
  [NormedAddCommGroup E0] [InnerProductSpace ℝ E0] [FiniteDimensional ℝ E0]
  [NormedAddCommGroup E1] [InnerProductSpace ℝ E1] [FiniteDimensional ℝ E1]
  [NormedAddCommGroup E2] [InnerProductSpace ℝ E2] [FiniteDimensional ℝ E2]

/-- Unified boundary certificate combining:
(1) Leray–Hodge Parseval energy conservation and sharp complex Rayleigh bounds
    for any finite-dimensional complex `e ∘L d = 0`;
(2) discrete Gauss/Stokes divergence-to-cut identity and sharp two-sided
    Madelung cut-current envelope on a finite odd-prime boundary graph `Fin p`;
(3) odd-prime balanced minimum-positive seam conductance `2` on both `R p` and
    `NS p`, opacity of `R p * NS p`, and exact signed-window resolution. -/
theorem unified_hodge_madelung_prime_arity_boundary
    (d : E0 →L[ℝ] E1) (e : E1 →L[ℝ] E2) (hde : e ∘L d = 0) (u : E1)
    (p : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2)
    (κ : Fin p → Fin p → ℝ) (hsym : ∀ i j, κ i j = κ j i)
    (ψ : Fin p → ℂ) (S : Finset (Fin p)) :
    (‖u‖ ^ 2 = ‖gradientProjection d u‖ ^ 2 + ‖solenoidalProjection d u‖ ^ 2 ∧
      0 ≤ ⟪u, hodgeLaplacian d e u⟫_ℝ ∧
      ⟪u, hodgeLaplacian d e u⟫_ℝ ≤ max (‖d‖ ^ 2) (‖e‖ ^ 2) * ‖u‖ ^ 2) ∧
    ((∑ i ∈ S, ∑ j : Fin p, madelungFlux κ ψ i j) = cutCurrent (madelungFlux κ ψ) S ∧
      |cutCurrent (madelungFlux κ ψ) S| ≤
        2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, |κ i j| * ‖ψ i‖ * ‖ψ j‖) ∧
    (seamConductance (R p) = 2 ∧
      seamConductance (NS p) = 2 ∧
      seamConductance (R p * NS p) = 0) := by
  refine ⟨⟨lerayHodge_parseval d u, rayleigh_bounds_of_complex d e hde u⟩,
    ⟨sum_divergence_madelungFlux_eq_cutCurrent κ ψ hsym S, abs_cutCurrent_le κ ψ S⟩,
    ⟨(oddPrimeGain p hp hodd).1, (oddPrimeGain p hp hodd).2, mixedGain p hp.one_lt⟩⟩

end UnifiedBoundary

end Navier.Analysis.HodgeMadelungPrimeArityBoundary
