import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Navier.Analysis.BealeKatoMajda
import Navier.Analysis.HodgeMadelungPrimeArityBoundary
import Navier.Analysis.VortexSeamFlux

/-!
# Arbitrary-Modulus Torus Hodge–Madelung Conservation, Rayleigh Spectral-Geometric Envelope, and Sharp Discrete BKM Bounds

This module formalizes four coupled pillars over the arbitrary-modulus discrete
cyclic torus `ZMod M` (`M ≥ 1`, via `[NeZero M]`, with zero mod-8 or prime
restriction) and bridges them directly to existing `Navier.Analysis` carriers
(`HodgeMadelungPrimeArityBoundary`, `VortexSeamFlux`, and `BealeKatoMajda`):

1. **Arbitrary-modulus `M ≥ 1` discrete torus exterior calculus, Hodge–Madelung
   flux conservation, and sharp spectral `[0, 4]` pin**:
   - Discrete cyclic gradient `torusGrad f k = f (k + 1) - f k`, divergence
     `torusDiv g k = g k - g (k - 1)`, codifferential `torusCodiff g = -torusDiv g`,
     and Hodge Laplacian `torusLaplacian f = torusCodiff (torusGrad f)` (`L = dᵀ d`).
   - Exact discrete flux conservation (`∑ k, torusDiv g k = 0`,
     `∑ k, torusGrad f k = 0`, `∑ k, torusLaplacian f k = 0`), discrete
     integration by parts, symmetry, and Dirichlet energy identity
     `∑ k, f k * torusLaplacian f k = ∑ k, (torusGrad f k)²`.
   - Exact zero-mode harmonic kernel characterization
     `torusLaplacian f = 0 ↔ torusGrad f = 0 ↔ ∀ k, f k = f 0` for every `M ≥ 1`.
   - Exact torus parallelogram identity
     `∑ k, (torusGrad f k)² + ∑ k, (f (k + 1) + f k)² = 4 * ∑ k, (f k)²`,
     yielding the sharp two-sided spectral sandwich
     `0 ≤ ∑ k, f k * torusLaplacian f k ≤ 4 * ∑ k, (f k)²`, exact attainment
     at `0` by constant fields, exact attainment at `4` by the Nyquist
     alternating mode `(-1)^(k.val)` for every even `M = 2m > 0`, and the exact
     odd-modulus obstruction proving strict inequality `< 4 * ∑ (f k)²` for
     every nonzero field on every odd torus `M = 2m + 1`.
   - Direct bridges to `Navier.Analysis.HodgeMadelungPrimeArityBoundary.hodgeLaplacian`,
     `Navier.Analysis.HodgeMadelungPrimeArityBoundary.madelungFlux`, and
     `Navier.Analysis.VortexSeamFlux.cutFlux`.

2. **Exact Rayleigh spectral-geometric two-sided envelope**:
   - Equivalence `|log (b / a)| ≤ d ↔ exp (-d) * a ≤ b ∧ b ≤ exp d * a` for
     positive reals `a, b > 0`.
   - Two-sided spectral-geometric Rayleigh sandwich
     `exp (-d) * R_G ≤ R_H ≤ exp d * R_G` for positive-semidefinite quadratic
     forms, generalized Rayleigh quotients (with additive distortion `d₁ + d₂`),
     bounded inner-product operators, and weighted discrete torus Hodge
     Laplacians `L_w = dᵀ W d`.
   - Rigidity at `d = 0` (`R_H = R_G` and `w_H = w_G`), scaled extremal
     attainment witnesses on any torus `M ≥ 2` at arbitrary `d ≥ 0`, and a
     simultaneous two-mode operator pair `(I₂, diag(exp (-d), exp d))` attaining
     BOTH `exp (-d)` and `exp d` on the same operator pair.

3. **Two-sided sharp `L¹`–`L²`–`L∞` discrete BKM vorticity-integral sandwich on
   arbitrary-modulus `M`-point torus schedules**:
   - Exact `M * min_k |ω_k| ≤ ∑_k |ω_k| ≤ M * max_k |ω_k|` with iff endpoint
     characterizations.
   - Complete 5-term sharp Cauchy–Schwarz chain
     `‖ω‖_∞ ≤ ‖ω‖_2 ≤ ‖ω‖_1 ≤ √M · ‖ω‖_2 ≤ M · ‖ω‖_∞`
     with explicit dual attainment witnesses: `spikeField k₀ c` attaining the
     lower chain equalities (`‖ω‖_∞ = ‖ω‖_2 = ‖ω‖_1 = |c|`) and `constField c`
     attaining the upper chain equalities (`‖ω‖_1 = √M · ‖ω‖_2 = M · ‖ω‖_∞ = M |c|`).
   - Direct consumer bridge to `Navier.Analysis.BealeKatoMajda.gronwall_log_apriori`
     and `Navier.Analysis.BealeKatoMajda.BKMControl`.

4. **CRT coprime-torus factorized energy conservation & harmonic rigidity**:
   - For all coprime moduli `M₁, M₂ ≥ 1`, exact invariance of `L¹`, `L²`, `L∞`
     norms under `ZMod.chineseRemainder`, exact multiplicativity of `L¹`, `L²`,
     `L∞` norms on separable tensor fields `f₁ ⊗ f₂`, exact product-torus
     Dirichlet energy decomposition and additive Rayleigh quotient
     `R_prod(f₁ ⊗ f₂) = R_1(f₁) + R_2(f₂)`.
   - Exact comparison `E_CRT(F) ≤ 2 * E_prod(F)` between the 1D CRT cyclic
     Dirichlet energy and the 2D product-torus Dirichlet energy (with exact
     ratio `1` attainment on 1D-constant modes) plus the coprime vs non-coprime
     diagonal-shift harmonic kernel dichotomy.

Scope note: these are finite-dimensional discrete torus, operator-theoretic,
and combinatorial-analytic theorems. They do not claim continuum Navier–Stokes
global regularity or resolve the open Millennium problem in `Navier.Problem`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators InnerProductSpace

namespace Navier.Analysis.TorusHodgeModularBKM

/-! ## Section 1: Arbitrary-Modulus `M ≥ 1` Discrete Torus Exterior Calculus & Hodge–Madelung Conservation -/

section DiscreteTorusHodge

variable {M : ℕ} [NeZero M]

/-- Discrete forward cyclic gradient on the arbitrary-modulus torus `ZMod M`:
`(d f)_k = f (k + 1) - f k`. -/
def torusGrad (f : ZMod M → ℝ) (k : ZMod M) : ℝ :=
  f (k + 1) - f k

/-- Discrete backward cyclic divergence of an edge 1-form on `ZMod M`:
`(div g)_k = g k - g (k - 1)` (outward minus inward flux at site `k`). -/
def torusDiv (g : ZMod M → ℝ) (k : ZMod M) : ℝ :=
  g k - g (k - 1)

/-- Discrete codifferential `dᵀ` on `ZMod M`: the exact formal adjoint of
`torusGrad`, `torusCodiff g k = g (k - 1) - g k = -torusDiv g k`. -/
def torusCodiff (g : ZMod M → ℝ) (k : ZMod M) : ℝ :=
  g (k - 1) - g k

/-- Discrete 0-form Hodge Laplacian `L = dᵀ d = -div ∘ grad` on `ZMod M`. -/
def torusLaplacian (f : ZMod M → ℝ) (k : ZMod M) : ℝ :=
  torusCodiff (torusGrad f) k

omit [NeZero M] in
/-- Explicit stencil of the discrete torus Hodge Laplacian:
`(L f)_k = 2 f_k - f_{k+1} - f_{k-1}`. -/
theorem torusLaplacian_apply (f : ZMod M → ℝ) (k : ZMod M) :
    torusLaplacian f k = 2 * f k - f (k + 1) - f (k - 1) := by
  unfold torusLaplacian torusCodiff torusGrad
  rw [sub_add_cancel]
  ring

omit [NeZero M] in
/-- Codifferential is minus divergence pointwise. -/
theorem torusCodiff_eq_neg_div (g : ZMod M → ℝ) (k : ZMod M) :
    torusCodiff g k = -torusDiv g k := by
  unfold torusCodiff torusDiv
  ring

omit [NeZero M] in
/-- Torus Hodge Laplacian is minus divergence of gradient. -/
theorem torusLaplacian_eq_neg_div_grad (f : ZMod M → ℝ) (k : ZMod M) :
    torusLaplacian f k = -torusDiv (torusGrad f) k := by
  unfold torusLaplacian
  exact torusCodiff_eq_neg_div (torusGrad f) k

/-- Cyclic shift invariance of full torus sums: `+1` shift. -/
theorem sum_shift_add_one (f : ZMod M → ℝ) :
    (∑ k : ZMod M, f (k + 1)) = ∑ k : ZMod M, f k :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) f

/-- Cyclic shift invariance of full torus sums: `-1` shift. -/
theorem sum_shift_sub_one (f : ZMod M → ℝ) :
    (∑ k : ZMod M, f (k - 1)) = ∑ k : ZMod M, f k :=
  Equiv.sum_comp (Equiv.subRight (1 : ZMod M)) f

/-- Exact closed-loop gradient conservation for ALL `M ≥ 1`:
`∑ k : ZMod M, torusGrad f k = 0`. -/
theorem torusGrad_sum_eq_zero (f : ZMod M → ℝ) :
    (∑ k : ZMod M, torusGrad f k) = 0 := by
  unfold torusGrad
  rw [Finset.sum_sub_distrib, sum_shift_add_one, sub_self]

/-- Exact discrete flux conservation for ALL `M ≥ 1`:
the sum of discrete divergence over the entire torus vanishes identically. -/
theorem torusDiv_sum_eq_zero (g : ZMod M → ℝ) :
    (∑ k : ZMod M, torusDiv g k) = 0 := by
  unfold torusDiv
  rw [Finset.sum_sub_distrib, sum_shift_sub_one, sub_self]

/-- Exact codifferential sum conservation for ALL `M ≥ 1`. -/
theorem torusCodiff_sum_eq_zero (g : ZMod M → ℝ) :
    (∑ k : ZMod M, torusCodiff g k) = 0 := by
  unfold torusCodiff
  rw [Finset.sum_sub_distrib, sum_shift_sub_one, sub_self]

/-- Exact Laplacian total flux conservation for ALL `M ≥ 1`:
`∑ k : ZMod M, torusLaplacian f k = 0`. -/
theorem torusLaplacian_sum_eq_zero (f : ZMod M → ℝ) :
    (∑ k : ZMod M, torusLaplacian f k) = 0 :=
  torusCodiff_sum_eq_zero (torusGrad f)

/-- Exact discrete integration by parts on `ZMod M` (adjoint form `⟨df, g⟩ = ⟨f, dᵀ g⟩`):
valid for every modulus `M ≥ 1`. -/
theorem torus_integration_by_parts_codiff (f g : ZMod M → ℝ) :
    (∑ k : ZMod M, torusGrad f k * g k) = ∑ k : ZMod M, f k * torusCodiff g k := by
  unfold torusGrad torusCodiff
  have h1 : (∑ k : ZMod M, (f (k + 1) - f k) * g k) =
      (∑ k : ZMod M, f (k + 1) * g k) - ∑ k : ZMod M, f k * g k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h2 : (∑ k : ZMod M, f k * (g (k - 1) - g k)) =
      (∑ k : ZMod M, f k * g (k - 1)) - ∑ k : ZMod M, f k * g k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hshift : (∑ k : ZMod M, f (k + 1) * g k) = ∑ k : ZMod M, f k * g (k - 1) := by
    have h := sum_shift_sub_one (fun k : ZMod M => f (k + 1) * g k)
    simpa [sub_add_cancel] using h.symm
  rw [h1, h2, hshift]

/-- Exact discrete integration by parts on `ZMod M` (divergence form
`⟨df, g⟩ = -⟨f, div g⟩`): valid for every modulus `M ≥ 1`. -/
theorem torus_integration_by_parts (f g : ZMod M → ℝ) :
    (∑ k : ZMod M, torusGrad f k * g k) = -(∑ k : ZMod M, f k * torusDiv g k) := by
  rw [torus_integration_by_parts_codiff, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [torusCodiff_eq_neg_div]
  ring

/-- Bilinear Dirichlet energy identity for the discrete torus Hodge Laplacian:
`⟨f, L h⟩ = ⟨df, dh⟩`. -/
theorem torusLaplacian_bilinear (f h : ZMod M → ℝ) :
    (∑ k : ZMod M, f k * torusLaplacian h k) =
      ∑ k : ZMod M, torusGrad f k * torusGrad h k := by
  unfold torusLaplacian
  exact (torus_integration_by_parts_codiff f (torusGrad h)).symm

/-- Symmetry (self-adjointness) of the discrete torus Hodge Laplacian for ALL `M ≥ 1`. -/
theorem torusLaplacian_symmetric (f h : ZMod M → ℝ) :
    (∑ k : ZMod M, f k * torusLaplacian h k) =
      ∑ k : ZMod M, torusLaplacian f k * h k := by
  rw [torusLaplacian_bilinear]
  have hsym := torusLaplacian_bilinear h f
  calc
    (∑ k : ZMod M, torusGrad f k * torusGrad h k)
        = ∑ k : ZMod M, torusGrad h k * torusGrad f k :=
          Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ = ∑ k : ZMod M, h k * torusLaplacian f k := hsym.symm
    _ = ∑ k : ZMod M, torusLaplacian f k * h k :=
          Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Exact positive-semidefinite Dirichlet energy identity `⟨f, L f⟩ = ∑ (df_k)²`. -/
theorem torusLaplacian_dirichlet_energy (f : ZMod M → ℝ) :
    (∑ k : ZMod M, f k * torusLaplacian f k) = ∑ k : ZMod M, (torusGrad f k) ^ 2 := by
  rw [torusLaplacian_bilinear]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Nonnegativity of the discrete torus Hodge Dirichlet energy for ALL `M ≥ 1`. -/
theorem torusLaplacian_dirichlet_nonneg (f : ZMod M → ℝ) :
    0 ≤ ∑ k : ZMod M, f k * torusLaplacian f k := by
  rw [torusLaplacian_dirichlet_energy]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- Exact torus parallelogram identity:
`∑ (f(k+1) - f(k))² + ∑ (f(k+1) + f(k))² = 4 * ∑ f(k)²`. -/
theorem torus_parallelogram_identity (f : ZMod M → ℝ) :
    (∑ k : ZMod M, (torusGrad f k) ^ 2) + (∑ k : ZMod M, (f (k + 1) + f k) ^ 2) =
      4 * ∑ k : ZMod M, (f k) ^ 2 := by
  unfold torusGrad
  rw [← Finset.sum_add_distrib]
  have hpt : ∀ k : ZMod M,
      (f (k + 1) - f k) ^ 2 + (f (k + 1) + f k) ^ 2 = 2 * (f (k + 1)) ^ 2 + 2 * (f k) ^ 2 := by
    intro k; ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_shift_add_one (fun k => (f k) ^ 2)]
  ring

/-- Sharp two-sided spectral sandwich for the arbitrary-modulus discrete torus
Hodge Laplacian (`M ≥ 1`): `0 ≤ ⟨f, L f⟩ ≤ 4 * ‖f‖₂²`. -/
theorem torusLaplacian_spectral_sandwich (f : ZMod M → ℝ) :
    0 ≤ (∑ k : ZMod M, f k * torusLaplacian f k) ∧
      (∑ k : ZMod M, f k * torusLaplacian f k) ≤ 4 * ∑ k : ZMod M, (f k) ^ 2 := by
  refine ⟨torusLaplacian_dirichlet_nonneg f, ?_⟩
  rw [torusLaplacian_dirichlet_energy]
  have hpar := torus_parallelogram_identity f
  have hnonneg : 0 ≤ ∑ k : ZMod M, (f (k + 1) + f k) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  linarith

/-- Zero-mode harmonic kernel characterization for ALL `M ≥ 1`:
a scalar 0-form on `ZMod M` has vanishing Hodge Laplacian iff its discrete
gradient vanishes iff it is constant (`∀ k, f k = f 0`). -/
theorem torusLaplacian_harmonic_iff (f : ZMod M → ℝ) :
    (∀ k : ZMod M, torusLaplacian f k = 0) ↔
      (∀ k : ZMod M, torusGrad f k = 0) ∧ (∀ k : ZMod M, f k = f 0) := by
  constructor
  · intro hL
    have hE : (∑ k : ZMod M, (torusGrad f k) ^ 2) = 0 := by
      rw [← torusLaplacian_dirichlet_energy]
      exact Finset.sum_eq_zero fun k _ => by rw [hL k, mul_zero]
    have hgrad : ∀ k : ZMod M, torusGrad f k = 0 := by
      intro k
      have hsq : (torusGrad f k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (torusGrad f j))).mp hE k
          (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hsq
    have hconst : ∀ k : ZMod M, f k = f 0 := by
      have hnat : ∀ n : ℕ, f (n : ZMod M) = f 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hstep : f ((n : ZMod M) + 1) - f (n : ZMod M) = 0 := hgrad (n : ZMod M)
          rw [Nat.cast_add, Nat.cast_one]
          linarith
      intro k
      rw [← ZMod.natCast_zmod_val k]
      exact hnat k.val
    exact ⟨hgrad, hconst⟩
  · rintro ⟨hgrad, _⟩ k
    unfold torusLaplacian torusCodiff
    rw [hgrad (k - 1), hgrad k, sub_self]

/-- Lower endpoint (`0`) iff characterization for the torus Hodge Dirichlet energy:
`⟨f, L f⟩ = 0 ↔ ∀ k, f k = f 0`. -/
theorem torusLaplacian_dirichlet_eq_zero_iff (f : ZMod M → ℝ) :
    (∑ k : ZMod M, f k * torusLaplacian f k) = 0 ↔ ∀ k : ZMod M, f k = f 0 := by
  constructor
  · intro hE
    rw [torusLaplacian_dirichlet_energy] at hE
    have hgrad : ∀ k : ZMod M, torusGrad f k = 0 := fun k =>
      sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (torusGrad f j))).mp hE k
          (Finset.mem_univ k))
    exact ((torusLaplacian_harmonic_iff f).mp (fun k => by
      unfold torusLaplacian torusCodiff
      rw [hgrad (k - 1), hgrad k, sub_self])).2
  · intro hconst
    rw [torusLaplacian_dirichlet_energy]
    exact Finset.sum_eq_zero fun k _ => by
      unfold torusGrad
      rw [hconst (k + 1), hconst k, sub_self, zero_pow two_ne_zero]

/-- Upper endpoint (`4 * ‖f‖₂²`) iff characterization for the torus Hodge
Dirichlet energy: attained iff `f` is strictly alternating (`f (k + 1) = -f k`). -/
theorem torusLaplacian_dirichlet_eq_four_iff (f : ZMod M → ℝ) :
    (∑ k : ZMod M, f k * torusLaplacian f k) = 4 * ∑ k : ZMod M, (f k) ^ 2 ↔
      ∀ k : ZMod M, f (k + 1) = -f k := by
  rw [torusLaplacian_dirichlet_energy]
  have hpar := torus_parallelogram_identity f
  constructor
  · intro hEq k
    have hsum0 : (∑ j : ZMod M, (f (j + 1) + f j) ^ 2) = 0 := by linarith
    have hsq : (f (k + 1) + f k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0 k (Finset.mem_univ k)
    linarith [sq_eq_zero_iff.mp hsq]
  · intro halt
    have hsum0 : (∑ j : ZMod M, (f (j + 1) + f j) ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [halt j, neg_add_cancel, zero_pow two_ne_zero]
    linarith

/-- Helper: `(-1 : ℝ) ^ a = (-1 : ℝ) ^ (a % 2)`. -/
private theorem neg_one_pow_eq_mod_two (a : ℕ) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ (a % 2) := by
  conv_lhs => rw [← Nat.div_add_mod a 2]
  rw [pow_add, pow_mul]
  norm_num

/-- Nyquist alternating mode on an even-modulus torus `ZMod (2 * m)` (`m ≥ 1`). -/
def nyquistMode (m : ℕ) [NeZero (2 * m)] (k : ZMod (2 * m)) : ℝ :=
  (-1 : ℝ) ^ k.val

/-- On every even-modulus torus `M = 2 * m` (`m ≥ 1`), the Nyquist alternating
mode satisfies `f (k + 1) = -f k` everywhere, has squared norm `2 * m > 0`, and
attains the exact upper spectral endpoint `4 * ‖f‖₂²`. -/
theorem nyquistMode_attains_upper_bound (m : ℕ) (hm : 0 < m) :
    letI : NeZero (2 * m) := ⟨by omega⟩
    (∀ k : ZMod (2 * m), nyquistMode m (k + 1) = -nyquistMode m k) ∧
    (∑ k : ZMod (2 * m), (nyquistMode m k) ^ 2) = (2 * m : ℝ) ∧
    (∑ k : ZMod (2 * m), nyquistMode m k * torusLaplacian (nyquistMode m) k) =
      4 * ∑ k : ZMod (2 * m), (nyquistMode m k) ^ 2 := by
  let : NeZero (2 * m) := ⟨by omega⟩
  have h1lt : 1 < 2 * m := by omega
  have hval1 : (1 : ZMod (2 * m)).val = 1 := by
    have : Fact (1 < 2 * m) := ⟨h1lt⟩
    exact ZMod.val_one (2 * m)
  have halt : ∀ k : ZMod (2 * m), nyquistMode m (k + 1) = -nyquistMode m k := by
    intro k
    unfold nyquistMode
    rw [neg_one_pow_eq_mod_two (k + 1).val, ZMod.val_add, hval1,
      Nat.mod_mod_of_dvd (k.val + 1) ⟨m, rfl⟩, ← neg_one_pow_eq_mod_two (k.val + 1),
      pow_succ]
    ring
  have hnorm : (∑ k : ZMod (2 * m), (nyquistMode m k) ^ 2) = (2 * m : ℝ) := by
    have hpt : ∀ k : ZMod (2 * m), (nyquistMode m k) ^ 2 = 1 := by
      intro k
      unfold nyquistMode
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  exact ⟨halt, hnorm, (torusLaplacian_dirichlet_eq_four_iff (nyquistMode m)).mpr halt⟩

/-- **Odd-modulus upper-endpoint obstruction**: on any odd-modulus torus
`M = 2 * m + 1`, NO nonzero field can satisfy `f (k + 1) = -f k`; hence every
nonzero field obeys the strict inequality `⟨f, L f⟩ < 4 * ‖f‖₂²`. -/
theorem odd_modulus_laplacian_strict_lt_four (m : ℕ)
    (f : ZMod (2 * m + 1) → ℝ) (hne : ∃ k, f k ≠ 0) :
    (∑ k : ZMod (2 * m + 1), f k * torusLaplacian f k) <
      4 * ∑ k : ZMod (2 * m + 1), (f k) ^ 2 := by
  have hle := (torusLaplacian_spectral_sandwich f).2
  apply lt_of_le_of_ne hle
  intro heq
  have halt := (torusLaplacian_dirichlet_eq_four_iff f).mp heq
  have hnat : ∀ n : ℕ, f (n : ZMod (2 * m + 1)) = (-1 : ℝ) ^ n * f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, halt (n : ZMod (2 * m + 1)), ih, pow_succ]
      ring
  have hwrap : f 0 = -f 0 := by
    have h := hnat (2 * m + 1)
    rw [ZMod.natCast_self] at h
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hodd] at h
    linarith
  have hf0 : f 0 = 0 := by linarith
  obtain ⟨k, hk⟩ := hne
  apply hk
  rw [← ZMod.natCast_zmod_val k, hnat k.val, hf0, mul_zero]

/-! ### Bridges to `HodgeMadelungPrimeArityBoundary` and `VortexSeamFlux` -/

/-- Discrete torus gradient as a bounded linear operator on `EuclideanSpace ℝ (ZMod M)`. -/
def torusGradCLM (M : ℕ) [NeZero M] :
    EuclideanSpace ℝ (ZMod M) →L[ℝ] EuclideanSpace ℝ (ZMod M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 (torusGrad (fun k => f k))
      map_add' := fun f g => by
        ext k
        change (f (k + 1) + g (k + 1)) - (f k + g k) = (f (k + 1) - f k) + (g (k + 1) - g k)
        ring
      map_smul' := fun c f => by
        ext k
        change (c * f (k + 1)) - (c * f k) = c * (f (k + 1) - f k)
        ring }

/-- Bridge to `Navier.Analysis.HodgeMadelungPrimeArityBoundary.hodgeLaplacian`:
the 0-form Hodge Laplacian `(d = 0, e = torusGradCLM M)` agrees identically in
quadratic form with `torusLaplacian` for every modulus `M ≥ 1`. -/
theorem hodgeLaplacian_zero_form_eq_torusLaplacian (f : EuclideanSpace ℝ (ZMod M)) :
    ⟪f, Navier.Analysis.HodgeMadelungPrimeArityBoundary.hodgeLaplacian
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (ZMod M)) (torusGradCLM M) f⟫_ℝ =
      ∑ k : ZMod M, f k * torusLaplacian (fun j => f j) k := by
  rw [Navier.Analysis.HodgeMadelungPrimeArityBoundary.inner_self_hodgeLaplacian]
  simp only [map_zero, zero_apply, norm_zero, zero_pow two_ne_zero, zero_add]
  rw [EuclideanSpace.norm_sq_eq, torusLaplacian_dirichlet_energy]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ‖torusGrad (fun j => f j) k‖ ^ 2 = (torusGrad (fun j => f j) k) ^ 2
  rw [Real.norm_eq_abs, sq_abs]

/-- Cyclic nearest-neighbor Madelung edge current around `ZMod M` using
`Navier.Analysis.HodgeMadelungPrimeArityBoundary.edgeCurrent`. -/
def torusMadelungCycleFlux (η : ℝ) (ψ : ZMod M → ℂ) (k : ZMod M) : ℝ :=
  Navier.Analysis.HodgeMadelungPrimeArityBoundary.edgeCurrent η (ψ k) (ψ (k + 1))

/-- Exact discrete Madelung flux conservation around the arbitrary-modulus
torus `ZMod M` (`M ≥ 1`): total divergence of the cycle current is zero. -/
theorem torusDiv_madelungCycleFlux_sum_zero (η : ℝ) (ψ : ZMod M → ℂ) :
    (∑ k : ZMod M, torusDiv (torusMadelungCycleFlux η ψ) k) = 0 :=
  torusDiv_sum_eq_zero (torusMadelungCycleFlux η ψ)

/-- Symmetric nearest-neighbor cycle coupling on `ZMod M` (valid for ALL `M ≥ 1`). -/
def cycleCoupling (η : ℝ) (i j : ZMod M) : ℝ :=
  if j = i + 1 ∨ i = j + 1 then η else 0

omit [NeZero M] in
/-- Symmetry of the nearest-neighbor cycle coupling for ALL `M ≥ 1`. -/
theorem cycleCoupling_symm (η : ℝ) (i j : ZMod M) :
    cycleCoupling η i j = cycleCoupling η j i := by
  simp [cycleCoupling, or_comm]

/-- Bridge to `HodgeMadelungPrimeArityBoundary` and `VortexSeamFlux`: on any
arbitrary-modulus torus `ZMod M`, the global sum of Madelung site divergences
for `cycleCoupling η` vanishes identically, and any regional sum equals the
exact `VortexSeamFlux.cutFlux` across the region's boundary. -/
theorem torus_madelung_global_and_regional_conservation
    (η : ℝ) (ψ : ZMod M → ℂ) (S : Finset (ZMod M)) :
    (∑ i ∈ S, ∑ j : ZMod M,
        Navier.Analysis.HodgeMadelungPrimeArityBoundary.madelungFlux (cycleCoupling η) ψ i j) =
      Navier.Analysis.VortexSeamFlux.cutFlux Finset.univ S
        (Navier.Analysis.HodgeMadelungPrimeArityBoundary.madelungFlux (cycleCoupling η) ψ) ∧
    (∑ i : ZMod M, ∑ j : ZMod M,
        Navier.Analysis.HodgeMadelungPrimeArityBoundary.madelungFlux (cycleCoupling η) ψ i j) = 0 := by
  have hreg := Navier.Analysis.HodgeMadelungPrimeArityBoundary.sum_divergence_madelungFlux_eq_cutCurrent
    (cycleCoupling η) ψ (cycleCoupling_symm η) S
  rw [Navier.Analysis.HodgeMadelungPrimeArityBoundary.cutCurrent_eq_vortexSeamCutFlux] at hreg
  refine ⟨hreg, ?_⟩
  have huniv := Navier.Analysis.HodgeMadelungPrimeArityBoundary.sum_divergence_madelungFlux_eq_cutCurrent
    (cycleCoupling η) ψ (cycleCoupling_symm η) Finset.univ
  rw [Navier.Analysis.HodgeMadelungPrimeArityBoundary.cutCurrent] at huniv
  simpa using huniv

end DiscreteTorusHodge

/-! ## Section 2: Exact Rayleigh Spectral-Geometric Two-Sided Envelope -/

section RayleighSpectralGeometricEnvelope

/-- Exact equivalence between multiplicative exponential sandwich and
logarithmic distortion bound for positive scalars `a, b > 0`:
`|log (b / a)| ≤ d ↔ exp (-d) * a ≤ b ∧ b ≤ exp d * a`. -/
theorem log_ratio_abs_le_iff {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log (b / a)| ≤ d ↔ Real.exp (-d) * a ≤ b ∧ b ≤ Real.exp d * a := by
  have hdiv : 0 < b / a := div_pos hb ha
  rw [abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · have h1 : Real.exp (-d) ≤ b / a := by
        simpa [Real.exp_log hdiv] using Real.exp_le_exp.mpr hlo
      exact (le_div_iff₀ ha).mp h1
    · have h2 : b / a ≤ Real.exp d := by
        simpa [Real.exp_log hdiv] using Real.exp_le_exp.mpr hhi
      exact (div_le_iff₀ ha).mp h2
  · rintro ⟨hlo, hhi⟩
    constructor
    · have h1 : Real.exp (-d) ≤ b / a := (le_div_iff₀ ha).mpr hlo
      have h2 := Real.log_le_log (Real.exp_pos (-d)) h1
      simpa [Real.log_exp] using h2
    · have h1 : b / a ≤ Real.exp d := (div_le_iff₀ ha).mpr hhi
      have h2 := Real.log_le_log hdiv h1
      simpa [Real.log_exp] using h2

/-- Abstract Rayleigh quotient `A x / B x` for quadratic forms `A, B`. -/
def rayleighQuotient {V : Type*} (A B : V → ℝ) (x : V) : ℝ :=
  A x / B x

/-- Operator Rayleigh quotient `⟪x, T x⟫ / ‖x‖²` on a real inner product space. -/
def opRayleigh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (x : E) : ℝ :=
  ⟪x, T x⟫_ℝ / ‖x‖ ^ 2

/-- **Abstract Rayleigh spectral-geometric two-sided envelope**:
if `exp (-d) * Q_G x ≤ Q_H x ≤ exp d * Q_G x` and `0 ≤ N x`, then
`exp (-d) * R_G(x) ≤ R_H(x) ≤ exp d * R_G(x)`. -/
theorem rayleighQuotient_spectral_geometric_envelope {V : Type*}
    {Q_G Q_H N : V → ℝ} {d : ℝ} {x : V} (hN : 0 ≤ N x)
    (hdist : Real.exp (-d) * Q_G x ≤ Q_H x ∧ Q_H x ≤ Real.exp d * Q_G x) :
    Real.exp (-d) * rayleighQuotient Q_G N x ≤ rayleighQuotient Q_H N x ∧
      rayleighQuotient Q_H N x ≤ Real.exp d * rayleighQuotient Q_G N x := by
  unfold rayleighQuotient
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right hdist.1 hN, div_le_div_of_nonneg_right hdist.2 hN⟩

/-- **Generalized Rayleigh spectral-geometric envelope** when numerator has
spectral distortion `d₁` and denominator (mass form) has spectral distortion `d₂`:
`exp (-(d₁ + d₂)) * (Q_G x / M_G x) ≤ Q_H x / M_H x ≤ exp (d₁ + d₂) * (Q_G x / M_G x)`. -/
theorem generalized_rayleigh_spectral_geometric_envelope {V : Type*}
    {Q_G Q_H M_G M_H : V → ℝ} {d₁ d₂ : ℝ} {x : V}
    (hQG : 0 ≤ Q_G x) (hMG : 0 < M_G x) (hMH : 0 < M_H x)
    (hQ : Real.exp (-d₁) * Q_G x ≤ Q_H x ∧ Q_H x ≤ Real.exp d₁ * Q_G x)
    (hM : Real.exp (-d₂) * M_G x ≤ M_H x ∧ M_H x ≤ Real.exp d₂ * M_G x) :
    Real.exp (-(d₁ + d₂)) * rayleighQuotient Q_G M_G x ≤ rayleighQuotient Q_H M_H x ∧
      rayleighQuotient Q_H M_H x ≤ Real.exp (d₁ + d₂) * rayleighQuotient Q_G M_G x := by
  unfold rayleighQuotient
  have hQH0 : 0 ≤ Q_H x := le_trans (mul_nonneg (le_of_lt (Real.exp_pos _)) hQG) hQ.1
  constructor
  · have h1 : Real.exp (-d₁) * Q_G x / M_H x ≤ Q_H x / M_H x :=
      div_le_div_of_nonneg_right hQ.1 (le_of_lt hMH)
    have h2 : Real.exp (-d₁) * Q_G x / (Real.exp d₂ * M_G x) ≤
        Real.exp (-d₁) * Q_G x / M_H x :=
      div_le_div_of_nonneg_left (mul_nonneg (le_of_lt (Real.exp_pos _)) hQG) hMH hM.2
    have hrew : Real.exp (-(d₁ + d₂)) * (Q_G x / M_G x) =
        Real.exp (-d₁) * Q_G x / (Real.exp d₂ * M_G x) := by
      rw [show -(d₁ + d₂) = -d₁ - d₂ by ring, Real.exp_sub]
      field_simp
    linarith [hrew.symm ▸ le_trans h2 h1]
  · have h1 : Q_H x / M_H x ≤ Real.exp d₁ * Q_G x / M_H x :=
      div_le_div_of_nonneg_right hQ.2 (le_of_lt hMH)
    have h2 : Real.exp d₁ * Q_G x / M_H x ≤
        Real.exp d₁ * Q_G x / (Real.exp (-d₂) * M_G x) :=
      div_le_div_of_nonneg_left (mul_nonneg (le_of_lt (Real.exp_pos _)) hQG)
        (mul_pos (Real.exp_pos _) hMG) hM.1
    have hrew : Real.exp d₁ * Q_G x / (Real.exp (-d₂) * M_G x) =
        Real.exp (d₁ + d₂) * (Q_G x / M_G x) := by
      rw [Real.exp_add, Real.exp_neg]
      field_simp
    linarith [hrew ▸ le_trans h1 h2]

/-- Operator-level Rayleigh spectral-geometric envelope on a real inner product space:
if `exp (-d) * ⟪x, G x⟫ ≤ ⟪x, H x⟫ ≤ exp d * ⟪x, G x⟫`, then
`exp (-d) * opRayleigh G x ≤ opRayleigh H x ≤ exp d * opRayleigh G x`. -/
theorem opRayleigh_spectral_geometric_envelope
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G H : E →L[ℝ] E) {d : ℝ} (x : E)
    (hdist : Real.exp (-d) * ⟪x, G x⟫_ℝ ≤ ⟪x, H x⟫_ℝ ∧
      ⟪x, H x⟫_ℝ ≤ Real.exp d * ⟪x, G x⟫_ℝ) :
    Real.exp (-d) * opRayleigh G x ≤ opRayleigh H x ∧
      opRayleigh H x ≤ Real.exp d * opRayleigh G x :=
  rayleighQuotient_spectral_geometric_envelope (Q_G := fun v => ⟪v, G v⟫_ℝ)
    (Q_H := fun v => ⟪v, H v⟫_ℝ) (N := fun v => ‖v‖ ^ 2) (sq_nonneg ‖x‖) hdist

/-- Rigidity at zero spectral distortion (`d = 0`):
the two-sided envelope collapses to exact Rayleigh equality `R_H = R_G`. -/
theorem opRayleigh_eq_of_zero_distortion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G H : E →L[ℝ] E) (x : E)
    (hdist : Real.exp (-0) * ⟪x, G x⟫_ℝ ≤ ⟪x, H x⟫_ℝ ∧
      ⟪x, H x⟫_ℝ ≤ Real.exp 0 * ⟪x, G x⟫_ℝ) :
    opRayleigh H x = opRayleigh G x := by
  have henv := opRayleigh_spectral_geometric_envelope G H x hdist
  simp only [neg_zero, Real.exp_zero, one_mul] at henv
  exact le_antisymm henv.2 henv.1

/-! ### Weighted discrete torus Hodge-Laplacian Rayleigh envelope -/

section WeightedTorusRayleigh

variable {M : ℕ} [NeZero M]

/-- Weighted discrete torus Dirichlet energy `∑ k, w k * (torusGrad f k)²`
associated to the weighted Hodge Laplacian `L_w = dᵀ W d`. -/
def weightedDirichlet (w f : ZMod M → ℝ) : ℝ :=
  ∑ k : ZMod M, w k * (torusGrad f k) ^ 2

/-- Weighted discrete torus Rayleigh quotient `weightedDirichlet w f / ∑ (f k)²`. -/
def weightedRayleigh (w f : ZMod M → ℝ) : ℝ :=
  weightedDirichlet w f / ∑ k : ZMod M, (f k) ^ 2

/-- Spectral-geometric distortion condition between two positive edge-weight
profiles on `ZMod M`: every edge ratio lies in `[exp (-d), exp d]`. -/
def WithinSpectralDistortion (w_G w_H : ZMod M → ℝ) (d : ℝ) : Prop :=
  (∀ k : ZMod M, 0 < w_G k) ∧
  (∀ k : ZMod M, 0 < w_H k) ∧
  (∀ k : ZMod M, |Real.log (w_H k / w_G k)| ≤ d)

/-- Weighted Dirichlet energy satisfies the exact multiplicative spectral-geometric
sandwich under edge-weight distortion `d`. -/
theorem weightedDirichlet_spectral_envelope {w_G w_H : ZMod M → ℝ} {d : ℝ}
    (hdist : WithinSpectralDistortion w_G w_H d) (f : ZMod M → ℝ) :
    Real.exp (-d) * weightedDirichlet w_G f ≤ weightedDirichlet w_H f ∧
      weightedDirichlet w_H f ≤ Real.exp d * weightedDirichlet w_G f := by
  rcases hdist with ⟨hG, hH, hlog⟩
  unfold weightedDirichlet
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun k _ => ?_
    have hk := (log_ratio_abs_le_iff (hG k) (hH k)).mp (hlog k)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk.1 (sq_nonneg _)
  · refine Finset.sum_le_sum fun k _ => ?_
    have hk := (log_ratio_abs_le_iff (hG k) (hH k)).mp (hlog k)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk.2 (sq_nonneg _)

/-- **Weighted discrete torus Hodge-Laplacian Rayleigh spectral-geometric envelope**:
for ANY modulus `M ≥ 1` and positive edge weights within spectral distortion `d`,
`exp (-d) * R_G(f) ≤ R_H(f) ≤ exp d * R_G(f)` for every field `f : ZMod M → ℝ`. -/
theorem weightedRayleigh_spectral_geometric_envelope {w_G w_H : ZMod M → ℝ} {d : ℝ}
    (hdist : WithinSpectralDistortion w_G w_H d) (f : ZMod M → ℝ) :
    Real.exp (-d) * weightedRayleigh w_G f ≤ weightedRayleigh w_H f ∧
      weightedRayleigh w_H f ≤ Real.exp d * weightedRayleigh w_G f :=
  rayleighQuotient_spectral_geometric_envelope
    (Q_G := weightedDirichlet w_G) (Q_H := weightedDirichlet w_H)
    (N := fun u => ∑ k : ZMod M, (u k) ^ 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (weightedDirichlet_spectral_envelope hdist f)

/-- Zero-distortion rigidity on weighted tori: distortion `d = 0` forces
pointwise weight identity `w_H = w_G` and exact Rayleigh equality `R_H = R_G`. -/
theorem weightedRayleigh_zero_distortion_rigidity {w_G w_H : ZMod M → ℝ}
    (hdist : WithinSpectralDistortion w_G w_H 0) :
    (∀ k : ZMod M, w_H k = w_G k) ∧
      (∀ f : ZMod M → ℝ, weightedRayleigh w_H f = weightedRayleigh w_G f) := by
  rcases hdist with ⟨hG, hH, hlog⟩
  have hweq : ∀ k : ZMod M, w_H k = w_G k := by
    intro k
    have hk := (log_ratio_abs_le_iff (hG k) (hH k)).mp (hlog k)
    simp only [neg_zero, Real.exp_zero, one_mul] at hk
    exact le_antisymm hk.2 hk.1
  refine ⟨hweq, fun f => ?_⟩
  have hf : w_H = w_G := funext hweq
  rw [hf]

/-- Extremal scaled weight witnesses on ANY torus `ZMod M` with `M ≥ 2` and ANY
`d ≥ 0`: `w_H⁺ = exp d · w_G` and `w_H⁻ = exp (-d) · w_G` both lie at exact
spectral distortion `d` and attain BOTH endpoints `exp d * R_G` and
`exp (-d) * R_G` on a strictly positive non-constant torus mode. -/
theorem weightedRayleigh_extremal_witnesses {d : ℝ} (hd : 0 ≤ d) (hM : 1 < M)
    (w_G : ZMod M → ℝ) (hG : ∀ k, 0 < w_G k) :
    let w_plus : ZMod M → ℝ := fun k => Real.exp d * w_G k
    let w_minus : ZMod M → ℝ := fun k => Real.exp (-d) * w_G k
    let f : ZMod M → ℝ := fun k => if k = 0 then 1 else 0
    WithinSpectralDistortion w_G w_plus d ∧
    WithinSpectralDistortion w_G w_minus d ∧
    0 < weightedRayleigh w_G f ∧
    weightedRayleigh w_plus f = Real.exp d * weightedRayleigh w_G f ∧
    weightedRayleigh w_minus f = Real.exp (-d) * weightedRayleigh w_G f := by
  dsimp
  have h10 : (1 : ZMod M) ≠ 0 := by
    have : Fact (1 < M) := ⟨hM⟩
    exact one_ne_zero
  have hdist_plus : WithinSpectralDistortion w_G (fun k => Real.exp d * w_G k) d := by
    refine ⟨hG, fun k => mul_pos (Real.exp_pos d) (hG k), fun k => ?_⟩
    rw [mul_div_cancel_right₀ _ (ne_of_gt (hG k)), Real.log_exp, abs_of_nonneg hd]
  have hdist_minus : WithinSpectralDistortion w_G (fun k => Real.exp (-d) * w_G k) d := by
    refine ⟨hG, fun k => mul_pos (Real.exp_pos (-d)) (hG k), fun k => ?_⟩
    rw [mul_div_cancel_right₀ _ (ne_of_gt (hG k)), Real.log_exp, abs_neg, abs_of_nonneg hd]
  let f : ZMod M → ℝ := fun k => if k = 0 then 1 else 0
  have hnorm : (∑ k : ZMod M, (f k) ^ 2) = 1 := by
    have hpt : ∀ k : ZMod M, (f k) ^ 2 = if k = 0 then 1 else 0 := by
      intro k; by_cases hk : k = 0 <;> simp [f, hk]
    simp_rw [hpt]
    simp
  have hgrad0 : torusGrad f 0 = -1 := by
    unfold torusGrad
    simp [f, h10]
  have hdir_pos : 0 < weightedDirichlet w_G f := by
    unfold weightedDirichlet
    have hterm : 0 < w_G 0 * (torusGrad f 0) ^ 2 := by
      rw [hgrad0]
      have := hG 0
      nlinarith
    have hle : w_G 0 * (torusGrad f 0) ^ 2 ≤ ∑ k : ZMod M, w_G k * (torusGrad f k) ^ 2 :=
      Finset.single_le_sum (f := fun k => w_G k * (torusGrad f k) ^ 2)
        (fun k _ => mul_nonneg (le_of_lt (hG k)) (sq_nonneg _)) (Finset.mem_univ 0)
    linarith
  have hR_pos : 0 < weightedRayleigh w_G f := by
    unfold weightedRayleigh
    rw [hnorm, div_one]
    exact hdir_pos
  have hplus_eq : weightedRayleigh (fun k => Real.exp d * w_G k) f =
      Real.exp d * weightedRayleigh w_G f := by
    unfold weightedRayleigh weightedDirichlet
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hminus_eq : weightedRayleigh (fun k => Real.exp (-d) * w_G k) f =
      Real.exp (-d) * weightedRayleigh w_G f := by
    unfold weightedRayleigh weightedDirichlet
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  exact ⟨hdist_plus, hdist_minus, hR_pos, hplus_eq, hminus_eq⟩

end WeightedTorusRayleigh

/-! ### Simultaneous two-mode operator witness attaining BOTH `exp (-d)` and `exp d` -/

/-- Diagonal spectral-distortion operator `diag(exp (-d), exp d)` on `E2Space`. -/
def twoModeDistortedOp (d : ℝ) :
    Navier.Analysis.HodgeMadelungPrimeArityBoundary.E2Space →L[ℝ]
      Navier.Analysis.HodgeMadelungPrimeArityBoundary.E2Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![Real.exp (-d) * v 0, Real.exp d * v 1]
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp [mul_left_comm] }

/-- **Simultaneous extremal operator witness**: on `E2Space`, the single pair
`(I₂, diag(exp (-d), exp d))` has exact spectral distortion `d ≥ 0` on ALL
vectors, attains the lower Rayleigh bound `exp (-d) * R_I` on `e2_0`, attains
the upper Rayleigh bound `exp d * R_I` on `e2_1`, and collapses to exact
identity `I₂` at `d = 0`. -/
theorem twoModeDistortedOp_simultaneous_extremal {d : ℝ} (hd : 0 ≤ d) :
    let G := ContinuousLinearMap.id ℝ Navier.Analysis.HodgeMadelungPrimeArityBoundary.E2Space
    let H := twoModeDistortedOp d
    let e0 := Navier.Analysis.HodgeMadelungPrimeArityBoundary.e2_0
    let e1 := Navier.Analysis.HodgeMadelungPrimeArityBoundary.e2_1
    (∀ v, Real.exp (-d) * ⟪v, G v⟫_ℝ ≤ ⟪v, H v⟫_ℝ ∧
      ⟪v, H v⟫_ℝ ≤ Real.exp d * ⟪v, G v⟫_ℝ) ∧
    (opRayleigh G e0 = 1 ∧ opRayleigh H e0 = Real.exp (-d) * opRayleigh G e0) ∧
    (opRayleigh G e1 = 1 ∧ opRayleigh H e1 = Real.exp d * opRayleigh G e1) := by
  dsimp
  have hle : Real.exp (-d) ≤ Real.exp d := Real.exp_le_exp.mpr (by linarith)
  have hinnerH : ∀ v : Navier.Analysis.HodgeMadelungPrimeArityBoundary.E2Space,
      ⟪v, twoModeDistortedOp d v⟫_ℝ =
        Real.exp (-d) * (v 0) ^ 2 + Real.exp d * (v 1) ^ 2 := by
    intro v
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [twoModeDistortedOp, pow_two]
    ring
  have hinnerG : ∀ v : Navier.Analysis.HodgeMadelungPrimeArityBoundary.E2Space,
      ⟪v, v⟫_ℝ = (v 0) ^ 2 + (v 1) ^ 2 := by
    intro v
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [pow_two]
  have he0_norm : ‖Navier.Analysis.HodgeMadelungPrimeArityBoundary.e2_0‖ = 1 := by
    simp [Navier.Analysis.HodgeMadelungPrimeArityBoundary.e2_0]
  have he1_norm : ‖Navier.Analysis.HodgeMadelungPrimeArityBoundary.e2_1‖ = 1 := by
    simp [Navier.Analysis.HodgeMadelungPrimeArityBoundary.e2_1]
  refine ⟨fun v => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hinnerH, hinnerG]
    constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · unfold opRayleigh
    simp only [ContinuousLinearMap.id_apply]
    rw [hinnerG, he0_norm]
    simp [Navier.Analysis.HodgeMadelungPrimeArityBoundary.e2_0]
  · unfold opRayleigh
    simp only [ContinuousLinearMap.id_apply]
    rw [hinnerH, hinnerG, he0_norm]
    simp [Navier.Analysis.HodgeMadelungPrimeArityBoundary.e2_0]
  · unfold opRayleigh
    simp only [ContinuousLinearMap.id_apply]
    rw [hinnerG, he1_norm]
    simp [Navier.Analysis.HodgeMadelungPrimeArityBoundary.e2_1]
  · unfold opRayleigh
    simp only [ContinuousLinearMap.id_apply]
    rw [hinnerH, hinnerG, he1_norm]
    simp [Navier.Analysis.HodgeMadelungPrimeArityBoundary.e2_1]

end RayleighSpectralGeometricEnvelope

/-! ## Section 3: Sharp Two-Sided `L¹`–`L²`–`L∞` Discrete BKM Vorticity-Integral Sandwich -/

section DiscreteTorusBKM

variable {M : ℕ} [NeZero M]

/-- Discrete torus `L¹` vorticity-amplitude integral: `∑ k : ZMod M, |ω k|`. -/
def torusL1 (ω : ZMod M → ℝ) : ℝ :=
  ∑ k : ZMod M, |ω k|

/-- Discrete torus squared `L²` enstrophy: `∑ k : ZMod M, (ω k)²`. -/
def torusL2Sq (ω : ZMod M → ℝ) : ℝ :=
  ∑ k : ZMod M, (ω k) ^ 2

/-- Discrete torus `L²` norm: `√(∑ k : ZMod M, (ω k)²)`. -/
def torusL2 (ω : ZMod M → ℝ) : ℝ :=
  Real.sqrt (torusL2Sq ω)

/-- Discrete torus `L∞` supremum norm: `max_{k : ZMod M} |ω k|`. -/
def torusLinf (ω : ZMod M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : ZMod M => |ω k|)

/-- Discrete torus minimum amplitude: `min_{k : ZMod M} |ω k|`. -/
def torusMinAbs (ω : ZMod M → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k : ZMod M => |ω k|)

/-- Constant field on `ZMod M`: upper-envelope attainment witness. -/
def constField (c : ℝ) : ZMod M → ℝ :=
  fun _ => c

/-- Single-spike field concentrated at `k₀ : ZMod M`: lower-envelope attainment witness. -/
def spikeField (k₀ : ZMod M) (c : ℝ) : ZMod M → ℝ :=
  fun k => if k = k₀ then c else 0

theorem torusL1_nonneg (ω : ZMod M → ℝ) : 0 ≤ torusL1 ω :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem torusL2Sq_nonneg (ω : ZMod M → ℝ) : 0 ≤ torusL2Sq ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem torusL2_nonneg (ω : ZMod M → ℝ) : 0 ≤ torusL2 ω :=
  Real.sqrt_nonneg _

theorem abs_le_torusLinf (ω : ZMod M → ℝ) (k : ZMod M) : |ω k| ≤ torusLinf ω :=
  Finset.le_sup' (fun j : ZMod M => |ω j|) (Finset.mem_univ k)

theorem torusMinAbs_le_abs (ω : ZMod M → ℝ) (k : ZMod M) : torusMinAbs ω ≤ |ω k| :=
  Finset.inf'_le (fun j : ZMod M => |ω j|) (Finset.mem_univ k)

theorem torusLinf_nonneg (ω : ZMod M → ℝ) : 0 ≤ torusLinf ω :=
  le_trans (abs_nonneg (ω 0)) (abs_le_torusLinf ω 0)

theorem torusMinAbs_nonneg (ω : ZMod M → ℝ) : 0 ≤ torusMinAbs ω :=
  (Finset.le_inf'_iff _ _).mpr fun k _ => abs_nonneg (ω k)

/-- **Two-sided sharp `L¹`–`min`/`max` discrete BKM vorticity-integral sandwich**
for ALL moduli `M ≥ 1`:
`M * min_k |ω_k| ≤ ∑_k |ω_k| ≤ M * max_k |ω_k|`. -/
theorem torusL1_min_max_sandwich (ω : ZMod M → ℝ) :
    (M : ℝ) * torusMinAbs ω ≤ torusL1 ω ∧ torusL1 ω ≤ (M : ℝ) * torusLinf ω := by
  have hcard : (Finset.univ : Finset (ZMod M)).card = M := by
    rw [Finset.card_univ, ZMod.card]
  constructor
  · calc
      (M : ℝ) * torusMinAbs ω
          = ∑ _k : ZMod M, torusMinAbs ω := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ k : ZMod M, |ω k| := Finset.sum_le_sum fun k _ => torusMinAbs_le_abs ω k
  · calc
      (∑ k : ZMod M, |ω k|)
          ≤ ∑ _k : ZMod M, torusLinf ω := Finset.sum_le_sum fun k _ => abs_le_torusLinf ω k
      _ = (M : ℝ) * torusLinf ω := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- Exact equality characterization for the lower `M * min_k |ω_k|` endpoint. -/
theorem torusL1_eq_M_mul_minAbs_iff (ω : ZMod M → ℝ) :
    torusL1 ω = (M : ℝ) * torusMinAbs ω ↔ ∀ k : ZMod M, |ω k| = torusMinAbs ω := by
  have hcard : (Finset.univ : Finset (ZMod M)).card = M := by
    rw [Finset.card_univ, ZMod.card]
  have hconst : (M : ℝ) * torusMinAbs ω = ∑ _k : ZMod M, torusMinAbs ω := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hconst, torusL1]
  constructor
  · intro heq k
    have hdiff : (∑ j : ZMod M, (|ω j| - torusMinAbs ω)) = 0 := by
      rw [Finset.sum_sub_distrib, heq, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      sub_nonneg.mpr (torusMinAbs_le_abs ω j))).mp hdiff k (Finset.mem_univ k)
    linarith
  · intro h
    exact Finset.sum_congr rfl fun k _ => h k

/-- Exact equality characterization for the upper `M * max_k |ω_k|` endpoint. -/
theorem torusL1_eq_M_mul_Linf_iff (ω : ZMod M → ℝ) :
    torusL1 ω = (M : ℝ) * torusLinf ω ↔ ∀ k : ZMod M, |ω k| = torusLinf ω := by
  have hcard : (Finset.univ : Finset (ZMod M)).card = M := by
    rw [Finset.card_univ, ZMod.card]
  have hconst : (M : ℝ) * torusLinf ω = ∑ _k : ZMod M, torusLinf ω := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hconst, torusL1]
  constructor
  · intro heq k
    have hdiff : (∑ j : ZMod M, (torusLinf ω - |ω j|)) = 0 := by
      rw [Finset.sum_sub_distrib, heq, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      sub_nonneg.mpr (abs_le_torusLinf ω j))).mp hdiff k (Finset.mem_univ k)
    linarith
  · intro h
    exact Finset.sum_congr rfl fun k _ => h k

/-- Sharp `L∞ ≤ L²` bound on `ZMod M`. -/
theorem torusLinf_le_torusL2 (ω : ZMod M → ℝ) :
    torusLinf ω ≤ torusL2 ω := by
  unfold torusLinf
  rw [Finset.sup'_le_iff]
  intro k _
  have hsq : |ω k| ^ 2 ≤ torusL2Sq ω := by
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun j => (ω j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k)
  calc
    |ω k| = Real.sqrt (|ω k| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt (torusL2Sq ω) := Real.sqrt_le_sqrt hsq

/-- Squared `L² ≤ L¹` inequality on `ZMod M`: `∑ (ω k)² ≤ (∑ |ω k|)²`. -/
theorem torusL2Sq_le_torusL1_sq (ω : ZMod M → ℝ) :
    torusL2Sq ω ≤ (torusL1 ω) ^ 2 := by
  unfold torusL2Sq torusL1
  have hsq : ∀ k : ZMod M, (ω k) ^ 2 = |ω k| ^ 2 := fun k => (sq_abs (ω k)).symm
  simp_rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => abs_nonneg (ω k))

/-- Sharp `L² ≤ L¹` bound on `ZMod M`. -/
theorem torusL2_le_torusL1 (ω : ZMod M → ℝ) :
    torusL2 ω ≤ torusL1 ω := by
  unfold torusL2
  calc
    Real.sqrt (torusL2Sq ω) ≤ Real.sqrt ((torusL1 ω) ^ 2) :=
      Real.sqrt_le_sqrt (torusL2Sq_le_torusL1_sq ω)
    _ = torusL1 ω := Real.sqrt_sq (torusL1_nonneg ω)

/-- Squared Cauchy–Schwarz `L¹ ≤ √M · L²` inequality on `ZMod M`:
`(∑ |ω k|)² ≤ M * ∑ (ω k)²`. -/
theorem torusL1_sq_le_M_mul_torusL2Sq (ω : ZMod M → ℝ) :
    (torusL1 ω) ^ 2 ≤ (M : ℝ) * torusL2Sq ω := by
  unfold torusL1 torusL2Sq
  have hdiff : (0 : ℝ) ≤ ∑ i : ZMod M, ∑ j : ZMod M, (|ω i| - |ω j|) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i : ZMod M, ∑ j : ZMod M, (|ω i| - |ω j|) ^ 2) =
      2 * ((M : ℝ) * (∑ k : ZMod M, (ω k) ^ 2) - (∑ k : ZMod M, |ω k|) ^ 2) := by
    have h1 : ∀ i j : ZMod M,
        (|ω i| - |ω j|) ^ 2 = (ω i) ^ 2 + (ω j) ^ 2 - 2 * (|ω i| * |ω j|) := fun i j => by
      have hi := sq_abs (ω i)
      have hj := sq_abs (ω j)
      nlinarith
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Sharp Cauchy–Schwarz `L¹ ≤ √M · L²` bound on `ZMod M`. -/
theorem torusL1_le_sqrt_M_mul_torusL2 (ω : ZMod M → ℝ) :
    torusL1 ω ≤ Real.sqrt (M : ℝ) * torusL2 ω := by
  unfold torusL2
  rw [← Real.sqrt_mul (Nat.cast_nonneg M)]
  calc
    torusL1 ω = Real.sqrt ((torusL1 ω) ^ 2) := (Real.sqrt_sq (torusL1_nonneg ω)).symm
    _ ≤ Real.sqrt ((M : ℝ) * torusL2Sq ω) := Real.sqrt_le_sqrt (torusL1_sq_le_M_mul_torusL2Sq ω)

/-- Sharp `L² ≤ √M · L∞` bound on `ZMod M`. -/
theorem torusL2_le_sqrt_M_mul_torusLinf (ω : ZMod M → ℝ) :
    torusL2 ω ≤ Real.sqrt (M : ℝ) * torusLinf ω := by
  have hsq : torusL2Sq ω ≤ (M : ℝ) * (torusLinf ω) ^ 2 := by
    unfold torusL2Sq
    calc
      (∑ k : ZMod M, (ω k) ^ 2)
          ≤ ∑ _k : ZMod M, (torusLinf ω) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← sq_abs (ω k)]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_torusLinf ω k) 2
      _ = (M : ℝ) * (torusLinf ω) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  unfold torusL2
  calc
    Real.sqrt (torusL2Sq ω)
        ≤ Real.sqrt ((M : ℝ) * (torusLinf ω) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (M : ℝ) * Real.sqrt ((torusLinf ω) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg M) _
    _ = Real.sqrt (M : ℝ) * torusLinf ω := by rw [Real.sqrt_sq (torusLinf_nonneg ω)]

/-- **Unified 5-term sharp `L∞`–`L²`–`L¹` Cauchy–Schwarz torus chain** for ALL `M ≥ 1`:
`‖ω‖_∞ ≤ ‖ω‖_2 ≤ ‖ω‖_1 ≤ √M · ‖ω‖_2 ≤ M · ‖ω‖_∞`. -/
theorem torus_l1_l2_linf_chain (ω : ZMod M → ℝ) :
    torusLinf ω ≤ torusL2 ω ∧
    torusL2 ω ≤ torusL1 ω ∧
    torusL1 ω ≤ Real.sqrt (M : ℝ) * torusL2 ω ∧
    Real.sqrt (M : ℝ) * torusL2 ω ≤ (M : ℝ) * torusLinf ω := by
  refine ⟨torusLinf_le_torusL2 ω, torusL2_le_torusL1 ω, torusL1_le_sqrt_M_mul_torusL2 ω, ?_⟩
  calc
    Real.sqrt (M : ℝ) * torusL2 ω
        ≤ Real.sqrt (M : ℝ) * (Real.sqrt (M : ℝ) * torusLinf ω) :=
          mul_le_mul_of_nonneg_left (torusL2_le_sqrt_M_mul_torusLinf ω) (Real.sqrt_nonneg _)
    _ = (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) * torusLinf ω := by ring
    _ = (M : ℝ) * torusLinf ω := by rw [Real.mul_self_sqrt (Nat.cast_nonneg M)]

/-- **Constant-field exact attainment witness** (for ALL `M ≥ 1` and `c : ℝ`):
simultaneously saturates the `min`/`max` sandwich AND the upper half of the
Cauchy–Schwarz chain (`M * minAbs = L¹ = √M · L² = M · L∞ = M · |c|`). -/
theorem constField_attains_upper_envelope (c : ℝ) :
    torusMinAbs (constField (M := M) c) = |c| ∧
    torusLinf (constField (M := M) c) = |c| ∧
    torusL1 (constField (M := M) c) = (M : ℝ) * |c| ∧
    torusL2 (constField (M := M) c) = Real.sqrt (M : ℝ) * |c| ∧
    (M : ℝ) * torusMinAbs (constField (M := M) c) = torusL1 (constField (M := M) c) ∧
    torusL1 (constField (M := M) c) = Real.sqrt (M : ℝ) * torusL2 (constField (M := M) c) ∧
    torusL1 (constField (M := M) c) = (M : ℝ) * torusLinf (constField (M := M) c) := by
  have hmin : torusMinAbs (constField (M := M) c) = |c| := by
    unfold torusMinAbs constField
    exact Finset.inf'_const Finset.univ_nonempty |c|
  have hmax : torusLinf (constField (M := M) c) = |c| := by
    unfold torusLinf constField
    exact Finset.sup'_const Finset.univ_nonempty |c|
  have hl1 : torusL1 (constField (M := M) c) = (M : ℝ) * |c| := by
    unfold torusL1 constField
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hl2 : torusL2 (constField (M := M) c) = Real.sqrt (M : ℝ) * |c| := by
    unfold torusL2 torusL2Sq constField
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg M), Real.sqrt_sq_eq_abs]
  refine ⟨hmin, hmax, hl1, hl2, ?_, ?_, ?_⟩
  · rw [hmin, hl1]
  · rw [hl1, hl2, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg M)]
  · rw [hl1, hmax]

/-- **Single-spike exact attainment witness** (for ALL `M ≥ 1`, `k₀ : ZMod M`, `c : ℝ`):
simultaneously saturates the lower half of the Cauchy–Schwarz chain
(`L∞ = L² = L¹ = |c|`). -/
theorem spikeField_attains_lower_envelope (k₀ : ZMod M) (c : ℝ) :
    torusLinf (spikeField k₀ c) = |c| ∧
    torusL2 (spikeField k₀ c) = |c| ∧
    torusL1 (spikeField k₀ c) = |c| ∧
    torusLinf (spikeField k₀ c) = torusL2 (spikeField k₀ c) ∧
    torusL2 (spikeField k₀ c) = torusL1 (spikeField k₀ c) := by
  have hl1 : torusL1 (spikeField k₀ c) = |c| := by
    unfold torusL1 spikeField
    have hpt : ∀ k : ZMod M, |if k = k₀ then c else 0| = if k = k₀ then |c| else 0 := by
      intro k; by_cases hk : k = k₀ <;> simp [hk]
    simp_rw [hpt]
    simp
  have hl2 : torusL2 (spikeField k₀ c) = |c| := by
    unfold torusL2 torusL2Sq spikeField
    have hpt : ∀ k : ZMod M, (if k = k₀ then c else 0) ^ 2 = if k = k₀ then c ^ 2 else 0 := by
      intro k; by_cases hk : k = k₀ <;> simp [hk]
    simp_rw [hpt]
    simp [Real.sqrt_sq_eq_abs]
  have hlinf : torusLinf (spikeField k₀ c) = |c| := by
    apply le_antisymm
    · unfold torusLinf
      rw [Finset.sup'_le_iff]
      intro k _
      unfold spikeField
      by_cases hk : k = k₀
      · simp [hk]
      · simp [hk, abs_nonneg]
    · have hk0 := abs_le_torusLinf (spikeField k₀ c) k₀
      simpa [spikeField] using hk0
  exact ⟨hlinf, hl2, hl1, by rw [hlinf, hl2], by rw [hl2, hl1]⟩

/-! ### Consumer bridge to `Navier.Analysis.BealeKatoMajda` -/

/-- **Bridge to `Navier.Analysis.BealeKatoMajda.gronwall_log_apriori`**:
a positive regularity control `Y` on `[0, T]` whose vorticity-rate majorant `g`
is dominated by a discrete `M`-point torus schedule `ω` satisfies the sharp
nested BKM exponential envelope `Y t ≤ Y 0 * exp (t * ‖ω‖_∞) ≤ Y 0 * exp (t * ‖ω‖_2) ≤ Y 0 * exp (t * ‖ω‖_1)`,
and the torus-averaged BKM exponential sits inside the two-sided sandwich
`Y 0 * exp (t * min |ω|) ≤ Y 0 * exp (t * (‖ω‖_1 / M)) ≤ Y 0 * exp (t * ‖ω‖_∞)`. -/
theorem gronwall_torus_bkm_envelope
    {Y Y' g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ω : ZMod M → ℝ)
    (hgc : ContinuousOn g (Set.Icc 0 T))
    (hYc : ContinuousOn Y (Set.Icc 0 T))
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (hYpos : ∀ t ∈ Set.Icc 0 T, 0 < Y t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ g t * Y t)
    (hg_le : ∀ t ∈ Set.Icc 0 T, g t ≤ torusLinf ω) :
    ∀ t ∈ Set.Icc 0 T,
      Y t ≤ Y 0 * Real.exp (t * torusLinf ω) ∧
      Y 0 * Real.exp (t * torusLinf ω) ≤ Y 0 * Real.exp (t * torusL2 ω) ∧
      Y 0 * Real.exp (t * torusL2 ω) ≤ Y 0 * Real.exp (t * torusL1 ω) ∧
      Y 0 * Real.exp (t * torusMinAbs ω) ≤ Y 0 * Real.exp (t * (torusL1 ω / (M : ℝ))) ∧
      Y 0 * Real.exp (t * (torusL1 ω / (M : ℝ))) ≤ Y 0 * Real.exp (t * torusLinf ω) := by
  intro t ht
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hY0pos : 0 < Y 0 := hYpos 0 h0mem
  have hgron := Navier.Analysis.BealeKatoMajda.gronwall_log_apriori
    hT hgc hYc hYderiv hYpos hbound t ht
  have hgint : IntervalIntegrable g MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht.1]
    exact hgc.mono (Set.Icc_subset_Icc le_rfl ht.2)
  have hint_le : (∫ s in (0 : ℝ)..t, g s) ≤ t * torusLinf ω := by
    have hconst_int : IntervalIntegrable (fun _ : ℝ => torusLinf ω) MeasureTheory.volume 0 t :=
      intervalIntegrable_const
    calc
      (∫ s in (0 : ℝ)..t, g s)
          ≤ ∫ _s in (0 : ℝ)..t, torusLinf ω :=
            intervalIntegral.integral_mono_on ht.1 hgint hconst_int fun s hs =>
              hg_le s ⟨hs.1, le_trans hs.2 ht.2⟩
      _ = t * torusLinf ω := by simp
  have hchain := torus_l1_l2_linf_chain ω
  have hsand := torusL1_min_max_sandwich ω
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have havg_lo : torusMinAbs ω ≤ torusL1 ω / (M : ℝ) :=
    (le_div_iff₀ hMpos).mpr (by linarith [hsand.1])
  have havg_hi : torusL1 ω / (M : ℝ) ≤ torusLinf ω :=
    (div_le_iff₀ hMpos).mpr (by linarith [hsand.2])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans hgron
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (le_of_lt hY0pos))
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hchain.1 ht.1)) (le_of_lt hY0pos)
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hchain.2.1 ht.1)) (le_of_lt hY0pos)
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left havg_lo ht.1)) (le_of_lt hY0pos)
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left havg_hi ht.1)) (le_of_lt hY0pos)

/-- **Direct consumer bridge to `Navier.Analysis.BealeKatoMajda.BKMControl`**:
any `BKMControl` whose vorticity-rate majorant is dominated on `[0, T)` by the
`L∞` norm of an `M`-point torus vorticity schedule yields an explicit uniform
velocity bound through the nested `L∞ ≤ L² ≤ L¹` torus BKM hierarchy. -/
theorem bkmControl_velocity_bound_of_torusSchedule
    {u : Navier.VelocityEvolution} {T : ℝ} (hT : 0 < T)
    (c : Navier.Analysis.BealeKatoMajda.BKMControl u T)
    (ω : ZMod M → ℝ)
    (hrate : ∀ t ∈ Set.Ico 0 T, c.rate t ≤ torusLinf ω) :
    ∀ t ∈ Set.Ico 0 T, ∀ x : Navier.Space,
      ‖u t x‖ ≤ c.control 0 * Real.exp (T * torusLinf ω) ∧
      c.control 0 * Real.exp (T * torusLinf ω) ≤ c.control 0 * Real.exp (T * torusL2 ω) ∧
      c.control 0 * Real.exp (T * torusL2 ω) ≤ c.control 0 * Real.exp (T * torusL1 ω) := by
  intro t ht x
  have hIcc_sub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hIoo_sub : Set.Ioo 0 t ⊆ Set.Ioo 0 T := fun s hs => ⟨hs.1, lt_trans hs.2 ht.2⟩
  have hstep := (gronwall_torus_bkm_envelope ht.1 ω
    (c.rate_continuousOn.mono hIcc_sub)
    (c.control_continuousOn.mono hIcc_sub)
    (fun s hs => c.control_hasDerivAt s (hIoo_sub hs))
    (fun s hs => c.control_pos s (hIcc_sub hs))
    (fun s hs => c.gronwall_inequality s (hIoo_sub hs))
    (fun s hs => hrate s (hIcc_sub hs))
    t ⟨ht.1, le_rfl⟩).1
  have hc0pos : 0 < c.control 0 := c.control_pos 0 ⟨le_rfl, hT⟩
  have hchain := torus_l1_l2_linf_chain ω
  have htT : t * torusLinf ω ≤ T * torusLinf ω :=
    mul_le_mul_of_nonneg_right (le_of_lt ht.2) (torusLinf_nonneg ω)
  refine ⟨?_, ?_, ?_⟩
  · calc
      ‖u t x‖ ≤ c.control t := c.control_dominates_velocity t ht x
      _ ≤ c.control 0 * Real.exp (t * torusLinf ω) := hstep
      _ ≤ c.control 0 * Real.exp (T * torusLinf ω) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htT) (le_of_lt hc0pos)
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hchain.1 (le_of_lt hT))) (le_of_lt hc0pos)
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hchain.2.1 (le_of_lt hT))) (le_of_lt hc0pos)

end DiscreteTorusBKM

/-! ## Section 4: CRT Coprime-Torus Factorized Energy Conservation & Harmonic Rigidity -/

section CRTCoprimeTorus

variable {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]

/-- Pullback of a 2D product-torus field `F : ZMod M₁ × ZMod M₂ → ℝ` along the
Chinese Remainder ring isomorphism `ZMod (M₁ * M₂) ≃+* ZMod M₁ × ZMod M₂`. -/
def crtPullback (hcop : Nat.Coprime M₁ M₂) (F : ZMod M₁ × ZMod M₂ → ℝ) :
    ZMod (M₁ * M₂) → ℝ :=
  fun k => F (ZMod.chineseRemainder hcop k)

/-- Separable tensor-product field on the 2-torus `ZMod M₁ × ZMod M₂`. -/
def tensorField (f₁ : ZMod M₁ → ℝ) (f₂ : ZMod M₂ → ℝ) : ZMod M₁ × ZMod M₂ → ℝ :=
  fun p => f₁ p.1 * f₂ p.2

/-- Exact sum conservation under CRT coprime-torus pullback. -/
theorem crt_sum_eq (hcop : Nat.Coprime M₁ M₂) (F : ZMod M₁ × ZMod M₂ → ℝ) :
    (∑ k : ZMod (M₁ * M₂), crtPullback hcop F k) =
      ∑ i : ZMod M₁, ∑ j : ZMod M₂, F (i, j) := by
  unfold crtPullback
  rw [← Fintype.sum_prod_type]
  exact Equiv.sum_comp (ZMod.chineseRemainder hcop).toEquiv F

/-- Exact `L¹` conservation under CRT coprime-torus pullback. -/
theorem crt_l1_conservation (hcop : Nat.Coprime M₁ M₂) (F : ZMod M₁ × ZMod M₂ → ℝ) :
    torusL1 (crtPullback hcop F) = ∑ i : ZMod M₁, ∑ j : ZMod M₂, |F (i, j)| := by
  simpa [torusL1, crtPullback] using crt_sum_eq hcop (fun p => |F p|)

/-- Exact squared `L²` (energy) conservation under CRT coprime-torus pullback. -/
theorem crt_l2Sq_conservation (hcop : Nat.Coprime M₁ M₂) (F : ZMod M₁ × ZMod M₂ → ℝ) :
    torusL2Sq (crtPullback hcop F) = ∑ i : ZMod M₁, ∑ j : ZMod M₂, (F (i, j)) ^ 2 := by
  simpa [torusL2Sq, crtPullback] using crt_sum_eq hcop (fun p => (F p) ^ 2)

/-- Exact `L∞` conservation under CRT coprime-torus pullback. -/
theorem crt_linf_conservation (hcop : Nat.Coprime M₁ M₂) (F : ZMod M₁ × ZMod M₂ → ℝ) :
    torusLinf (crtPullback hcop F) =
      Finset.univ.sup' Finset.univ_nonempty (fun p : ZMod M₁ × ZMod M₂ => |F p|) := by
  apply le_antisymm
  · unfold torusLinf crtPullback
    rw [Finset.sup'_le_iff]
    intro k _
    exact Finset.le_sup' (fun p : ZMod M₁ × ZMod M₂ => |F p|) (Finset.mem_univ _)
  · rw [Finset.sup'_le_iff]
    intro p _
    have hp : p = ZMod.chineseRemainder hcop ((ZMod.chineseRemainder hcop).symm p) := by simp
    conv_lhs => rw [hp]
    exact abs_le_torusLinf (crtPullback hcop F) ((ZMod.chineseRemainder hcop).symm p)

/-- Exact `L¹` multiplicativity on CRT separable tensor modes `f₁ ⊗ f₂`. -/
theorem crt_tensor_l1_factor (hcop : Nat.Coprime M₁ M₂)
    (f₁ : ZMod M₁ → ℝ) (f₂ : ZMod M₂ → ℝ) :
    torusL1 (crtPullback hcop (tensorField f₁ f₂)) = torusL1 f₁ * torusL1 f₂ := by
  rw [crt_l1_conservation]
  unfold torusL1 tensorField
  simp_rw [abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Exact squared `L²` (energy) multiplicativity on CRT separable tensor modes `f₁ ⊗ f₂`. -/
theorem crt_tensor_l2Sq_factor (hcop : Nat.Coprime M₁ M₂)
    (f₁ : ZMod M₁ → ℝ) (f₂ : ZMod M₂ → ℝ) :
    torusL2Sq (crtPullback hcop (tensorField f₁ f₂)) = torusL2Sq f₁ * torusL2Sq f₂ := by
  rw [crt_l2Sq_conservation]
  unfold torusL2Sq tensorField
  simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Exact `L²` norm multiplicativity on CRT separable tensor modes `f₁ ⊗ f₂`. -/
theorem crt_tensor_l2_factor (hcop : Nat.Coprime M₁ M₂)
    (f₁ : ZMod M₁ → ℝ) (f₂ : ZMod M₂ → ℝ) :
    torusL2 (crtPullback hcop (tensorField f₁ f₂)) = torusL2 f₁ * torusL2 f₂ := by
  unfold torusL2
  rw [crt_tensor_l2Sq_factor, Real.sqrt_mul (torusL2Sq_nonneg f₁)]

/-- Exact `L∞` norm multiplicativity on CRT separable tensor modes `f₁ ⊗ f₂`. -/
theorem crt_tensor_linf_factor (hcop : Nat.Coprime M₁ M₂)
    (f₁ : ZMod M₁ → ℝ) (f₂ : ZMod M₂ → ℝ) :
    torusLinf (crtPullback hcop (tensorField f₁ f₂)) = torusLinf f₁ * torusLinf f₂ := by
  rw [crt_linf_conservation]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro p _
    unfold tensorField
    rw [abs_mul]
    exact mul_le_mul (abs_le_torusLinf f₁ p.1) (abs_le_torusLinf f₂ p.2)
      (abs_nonneg _) (torusLinf_nonneg f₁)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : ZMod M₁ => |f₁ i|)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : ZMod M₂ => |f₂ j|)
    rw [torusLinf, torusLinf, hi₀, hj₀, ← abs_mul]
    exact Finset.le_sup' (fun p : ZMod M₁ × ZMod M₂ => |tensorField f₁ f₂ p|)
      (Finset.mem_univ (i₀, j₀))

/-! ### 2D Product-Torus Hodge Laplacian, Additive Rayleigh Quotient & CRT Diagonal Bridge -/

/-- First coordinate discrete gradient on `ZMod M₁ × ZMod M₂`. -/
def prodGrad₁ (F : ZMod M₁ × ZMod M₂ → ℝ) (p : ZMod M₁ × ZMod M₂) : ℝ :=
  F (p.1 + 1, p.2) - F p

/-- Second coordinate discrete gradient on `ZMod M₁ × ZMod M₂`. -/
def prodGrad₂ (F : ZMod M₁ × ZMod M₂ → ℝ) (p : ZMod M₁ × ZMod M₂) : ℝ :=
  F (p.1, p.2 + 1) - F p

/-- Product-torus discrete Hodge Laplacian `L₁ ⊗ I + I ⊗ L₂` on `ZMod M₁ × ZMod M₂`. -/
def prodLaplacian (F : ZMod M₁ × ZMod M₂ → ℝ) (p : ZMod M₁ × ZMod M₂) : ℝ :=
  torusLaplacian (fun i => F (i, p.2)) p.1 + torusLaplacian (fun j => F (p.1, j)) p.2

/-- Product-torus Dirichlet energy `∑ (∂₁ F)² + ∑ (∂₂ F)²`. -/
def prodDirichlet (F : ZMod M₁ × ZMod M₂ → ℝ) : ℝ :=
  (∑ p : ZMod M₁ × ZMod M₂, (prodGrad₁ F p) ^ 2) +
    (∑ p : ZMod M₁ × ZMod M₂, (prodGrad₂ F p) ^ 2)

/-- Product-torus Rayleigh quotient. -/
def prodRayleigh (F : ZMod M₁ × ZMod M₂ → ℝ) : ℝ :=
  prodDirichlet F / ∑ p : ZMod M₁ × ZMod M₂, (F p) ^ 2

/-- Unweighted 1D torus Rayleigh quotient. -/
def torusRayleigh {N : ℕ} [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  (∑ k : ZMod N, (torusGrad f k) ^ 2) / torusL2Sq f

/-- Exact 2D product-torus Dirichlet energy identity:
`⟨F, L_prod F⟩ = ∑ (∂₁ F)² + ∑ (∂₂ F)²`. -/
theorem prodLaplacian_dirichlet_energy (F : ZMod M₁ × ZMod M₂ → ℝ) :
    (∑ p : ZMod M₁ × ZMod M₂, F p * prodLaplacian F p) = prodDirichlet F := by
  unfold prodLaplacian prodDirichlet
  simp_rw [mul_add, Finset.sum_add_distrib, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_comm]
    calc
      (∑ j : ZMod M₂, ∑ i : ZMod M₁, F (i, j) * torusLaplacian (fun i' => F (i', j)) i)
          = ∑ j : ZMod M₂, ∑ i : ZMod M₁, (torusGrad (fun i' => F (i', j)) i) ^ 2 :=
            Finset.sum_congr rfl fun j _ => torusLaplacian_dirichlet_energy (fun i' => F (i', j))
      _ = ∑ i : ZMod M₁, ∑ j : ZMod M₂, (prodGrad₁ F (i, j)) ^ 2 := by
            rw [Finset.sum_comm]
            rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact torusLaplacian_dirichlet_energy (fun j' => F (i, j'))

/-- Exact product-torus Dirichlet energy decomposition on separable tensor fields:
`E_prod(f₁ ⊗ f₂) = E₁(f₁) · ‖f₂‖₂² + ‖f₁‖₂² · E₂(f₂)`. -/
theorem prodDirichlet_tensorField (f₁ : ZMod M₁ → ℝ) (f₂ : ZMod M₂ → ℝ) :
    prodDirichlet (tensorField f₁ f₂) =
      (∑ i : ZMod M₁, (torusGrad f₁ i) ^ 2) * torusL2Sq f₂ +
        torusL2Sq f₁ * (∑ j : ZMod M₂, (torusGrad f₂ j) ^ 2) := by
  unfold prodDirichlet prodGrad₁ prodGrad₂ tensorField torusGrad torusL2Sq
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · have h1 : ∀ i : ZMod M₁, ∀ j : ZMod M₂,
        (f₁ (i + 1) * f₂ j - f₁ i * f₂ j) ^ 2 = (f₁ (i + 1) - f₁ i) ^ 2 * (f₂ j) ^ 2 := by
      intro i j; ring
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
  · have h2 : ∀ i : ZMod M₁, ∀ j : ZMod M₂,
        (f₁ i * f₂ (j + 1) - f₁ i * f₂ j) ^ 2 = (f₁ i) ^ 2 * (f₂ (j + 1) - f₂ j) ^ 2 := by
      intro i j; ring
    simp_rw [h2, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Exact additivity of the product-torus Rayleigh quotient on nonzero separable
tensor fields: `R_prod(f₁ ⊗ f₂) = R₁(f₁) + R₂(f₂)`. -/
theorem prodRayleigh_tensorField_add {f₁ : ZMod M₁ → ℝ} {f₂ : ZMod M₂ → ℝ}
    (h1 : torusL2Sq f₁ ≠ 0) (h2 : torusL2Sq f₂ ≠ 0) :
    prodRayleigh (tensorField f₁ f₂) = torusRayleigh f₁ + torusRayleigh f₂ := by
  unfold prodRayleigh torusRayleigh
  rw [prodDirichlet_tensorField]
  have hnorm : (∑ p : ZMod M₁ × ZMod M₂, (tensorField f₁ f₂ p) ^ 2) =
      torusL2Sq f₁ * torusL2Sq f₂ := by
    rw [Fintype.sum_prod_type]
    unfold tensorField torusL2Sq
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hnorm]
  field_simp

omit [NeZero M₁] [NeZero M₂] in
/-- Under the CRT ring isomorphism, adding `1` in `ZMod (M₁ * M₂)` is the
simultaneous diagonal unit shift `(i + 1, j + 1)` on `ZMod M₁ × ZMod M₂`. -/
theorem crt_succ_eq (hcop : Nat.Coprime M₁ M₂) (k : ZMod (M₁ * M₂)) :
    ZMod.chineseRemainder hcop (k + 1) =
      ((ZMod.chineseRemainder hcop k).1 + 1, (ZMod.chineseRemainder hcop k).2 + 1) := by
  rw [map_add, map_one]
  rfl

/-- Exact 1D CRT cyclic Dirichlet energy vs 2D product-torus Dirichlet energy
comparison: `0 ≤ E_CRT(F) ≤ 2 * E_prod(F)` for every field `F` on coprime
`ZMod M₁ × ZMod M₂`, with exact ratio `1` attainment on 1D-constant modes. -/
theorem crt_dirichlet_two_sided_vs_prod (hcop : Nat.Coprime M₁ M₂)
    (F : ZMod M₁ × ZMod M₂ → ℝ) :
    0 ≤ (∑ k : ZMod (M₁ * M₂), (torusGrad (crtPullback hcop F) k) ^ 2) ∧
      (∑ k : ZMod (M₁ * M₂), (torusGrad (crtPullback hcop F) k) ^ 2) ≤
        2 * prodDirichlet F := by
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  have heq : (∑ k : ZMod (M₁ * M₂), (torusGrad (crtPullback hcop F) k) ^ 2) =
      ∑ p : ZMod M₁ × ZMod M₂, (F (p.1 + 1, p.2 + 1) - F p) ^ 2 := by
    have hpt : ∀ k : ZMod (M₁ * M₂),
        (torusGrad (crtPullback hcop F) k) ^ 2 =
          (F ((ZMod.chineseRemainder hcop k).1 + 1, (ZMod.chineseRemainder hcop k).2 + 1) -
            F (ZMod.chineseRemainder hcop k)) ^ 2 := by
      intro k
      unfold torusGrad crtPullback
      rw [crt_succ_eq]
    simp_rw [hpt]
    exact Equiv.sum_comp (ZMod.chineseRemainder hcop).toEquiv
      (fun p : ZMod M₁ × ZMod M₂ => (F (p.1 + 1, p.2 + 1) - F p) ^ 2)
  rw [heq]
  have hpt_le : ∀ p : ZMod M₁ × ZMod M₂,
      (F (p.1 + 1, p.2 + 1) - F p) ^ 2 ≤
        2 * (prodGrad₁ F (p.1, p.2 + 1)) ^ 2 + 2 * (prodGrad₂ F p) ^ 2 := by
    intro p
    unfold prodGrad₁ prodGrad₂
    have hsq : 0 ≤ ((F (p.1 + 1, p.2 + 1) - F (p.1, p.2 + 1)) -
        (F (p.1, p.2 + 1) - F p)) ^ 2 := sq_nonneg _
    nlinarith
  have hshift1 : (∑ p : ZMod M₁ × ZMod M₂, (prodGrad₁ F (p.1, p.2 + 1)) ^ 2) =
      ∑ p : ZMod M₁ × ZMod M₂, (prodGrad₁ F p) ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact sum_shift_add_one (fun j => (prodGrad₁ F (i, j)) ^ 2)
  calc
    (∑ p : ZMod M₁ × ZMod M₂, (F (p.1 + 1, p.2 + 1) - F p) ^ 2)
        ≤ ∑ p : ZMod M₁ × ZMod M₂,
            (2 * (prodGrad₁ F (p.1, p.2 + 1)) ^ 2 + 2 * (prodGrad₂ F p) ^ 2) :=
          Finset.sum_le_sum fun p _ => hpt_le p
    _ = 2 * (∑ p : ZMod M₁ × ZMod M₂, (prodGrad₁ F (p.1, p.2 + 1)) ^ 2) +
          2 * (∑ p : ZMod M₁ × ZMod M₂, (prodGrad₂ F p) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 * prodDirichlet F := by
          rw [hshift1, prodDirichlet]
          ring

/-- On any factor-independent field `F (i, j) = f₁ i`, the 1D CRT cyclic
Dirichlet energy equals the 2D product-torus Dirichlet energy identically. -/
theorem crt_dirichlet_eq_prod_of_fst_only (hcop : Nat.Coprime M₁ M₂)
    (f₁ : ZMod M₁ → ℝ) :
    let F : ZMod M₁ × ZMod M₂ → ℝ := fun p => f₁ p.1
    (∑ k : ZMod (M₁ * M₂), (torusGrad (crtPullback hcop F) k) ^ 2) = prodDirichlet F := by
  dsimp
  have h1 : (∑ k : ZMod (M₁ * M₂), (torusGrad (crtPullback hcop (fun p : ZMod M₁ × ZMod M₂ => f₁ p.1)) k) ^ 2) =
      ∑ p : ZMod M₁ × ZMod M₂, (f₁ (p.1 + 1) - f₁ p.1) ^ 2 := by
    have hpt : ∀ k : ZMod (M₁ * M₂),
        (torusGrad (crtPullback hcop (fun p : ZMod M₁ × ZMod M₂ => f₁ p.1)) k) ^ 2 =
          (f₁ ((ZMod.chineseRemainder hcop k).1 + 1) - f₁ (ZMod.chineseRemainder hcop k).1) ^ 2 := by
      intro k
      unfold torusGrad crtPullback
      rw [crt_succ_eq]
    simp_rw [hpt]
    exact Equiv.sum_comp (ZMod.chineseRemainder hcop).toEquiv
      (fun p : ZMod M₁ × ZMod M₂ => (f₁ (p.1 + 1) - f₁ p.1) ^ 2)
  rw [h1]
  unfold prodDirichlet prodGrad₁ prodGrad₂
  have h2 : (∑ p : ZMod M₁ × ZMod M₂, (f₁ p.1 - f₁ p.1) ^ 2) = 0 := by simp
  rw [h2, add_zero]

/-- **Coprime CRT harmonic kernel rigidity**: when `Nat.Coprime M₁ M₂`, diagonal
shift invariance `F (i + 1, j + 1) = F (i, j)` forces `F` to be globally
constant on `ZMod M₁ × ZMod M₂` (1-dimensional harmonic kernel). -/
theorem coprime_diag_invariant_iff_const (hcop : Nat.Coprime M₁ M₂)
    (F : ZMod M₁ × ZMod M₂ → ℝ) :
    (∀ p : ZMod M₁ × ZMod M₂, F (p.1 + 1, p.2 + 1) = F p) ↔
      ∀ p : ZMod M₁ × ZMod M₂, F p = F (0, 0) := by
  constructor
  · intro hinv
    have hgrad : ∀ k : ZMod (M₁ * M₂), torusGrad (crtPullback hcop F) k = 0 := by
      intro k
      unfold torusGrad crtPullback
      rw [crt_succ_eq, hinv, sub_self]
    have hconst := ((torusLaplacian_harmonic_iff (crtPullback hcop F)).mp (fun k => by
      unfold torusLaplacian torusCodiff
      rw [hgrad (k - 1), hgrad k, sub_self])).2
    intro p
    have hp := hconst ((ZMod.chineseRemainder hcop).symm p)
    unfold crtPullback at hp
    simpa only [RingEquiv.apply_symm_apply, map_zero, Prod.zero_eq_mk] using hp
  · intro hconst p
    rw [hconst (p.1 + 1, p.2 + 1), hconst p]

/-- **Non-coprime obstruction witness**: on `ZMod 2 × ZMod 2` (`gcd(2, 2) = 2 > 1`),
the diagonal indicator `F (i, j) = if i = j then 1 else 0` is strictly
diagonal-shift invariant (`F (i + 1, j + 1) = F (i, j)`) yet non-constant
(`F (0, 0) = 1 ≠ 0 = F (0, 1)`), proving that coprimality in
`coprime_diag_invariant_iff_const` is strictly necessary. -/
theorem noncoprime_diag_invariant_witness :
    ∃ F : ZMod 2 × ZMod 2 → ℝ,
      (∀ p : ZMod 2 × ZMod 2, F (p.1 + 1, p.2 + 1) = F p) ∧
      F (0, 0) ≠ F (0, 1) := by
  refine ⟨fun p => if p.1 = p.2 then 1 else 0, ?_, ?_⟩
  · intro p
    have hiff : p.1 + 1 = p.2 + 1 ↔ p.1 = p.2 := add_left_inj 1
    simp [hiff]
  · norm_num

end CRTCoprimeTorus

/-! ## Section 5: Unified Arbitrary-Modulus Torus Hodge–Rayleigh–BKM–CRT Certificate -/

section UnifiedCertificate

/-- **Unified certificate** combining all four arbitrary-modulus pillars:
1. Arbitrary-modulus `M ≥ 1` discrete torus flux conservation, Dirichlet energy
   identity, and sharp `[0, 4]` Hodge Laplacian spectral sandwich;
2. Exact Rayleigh spectral-geometric two-sided envelope
   `exp (-d) * R_G ≤ R_H ≤ exp d * R_G` for positive edge weights within
   spectral distortion `d`;
3. Sharp 5-term `L∞`–`L²`–`L¹` discrete BKM vorticity-integral sandwich on
   `ZMod M` (`M * min |ω| ≤ ‖ω‖_1 ≤ M * ‖ω‖_∞` and
   `‖ω‖_∞ ≤ ‖ω‖_2 ≤ ‖ω‖_1 ≤ √M · ‖ω‖_2 ≤ M · ‖ω‖_∞`);
4. Coprime-modulus `(M₁, M₂)` CRT `L²` energy conservation and tensor-mode
   energy factorization. -/
theorem torus_hodge_modular_bkm_unified
    {M M₁ M₂ : ℕ} [NeZero M] [NeZero M₁] [NeZero M₂]
    (f g ω : ZMod M → ℝ)
    (w_G w_H : ZMod M → ℝ) {d : ℝ}
    (hdist : WithinSpectralDistortion w_G w_H d)
    (hcop : Nat.Coprime M₁ M₂)
    (F : ZMod M₁ × ZMod M₂ → ℝ) (f₁ : ZMod M₁ → ℝ) (f₂ : ZMod M₂ → ℝ) :
    ((∑ k : ZMod M, torusDiv g k) = 0 ∧
      (∑ k : ZMod M, f k * torusLaplacian f k) = ∑ k : ZMod M, (torusGrad f k) ^ 2 ∧
      0 ≤ (∑ k : ZMod M, f k * torusLaplacian f k) ∧
      (∑ k : ZMod M, f k * torusLaplacian f k) ≤ 4 * ∑ k : ZMod M, (f k) ^ 2) ∧
    (Real.exp (-d) * weightedRayleigh w_G f ≤ weightedRayleigh w_H f ∧
      weightedRayleigh w_H f ≤ Real.exp d * weightedRayleigh w_G f) ∧
    (((M : ℝ) * torusMinAbs ω ≤ torusL1 ω ∧ torusL1 ω ≤ (M : ℝ) * torusLinf ω) ∧
      (torusLinf ω ≤ torusL2 ω ∧ torusL2 ω ≤ torusL1 ω ∧
        torusL1 ω ≤ Real.sqrt (M : ℝ) * torusL2 ω ∧
        Real.sqrt (M : ℝ) * torusL2 ω ≤ (M : ℝ) * torusLinf ω)) ∧
    (torusL2Sq (crtPullback hcop F) = ∑ i : ZMod M₁, ∑ j : ZMod M₂, (F (i, j)) ^ 2 ∧
      torusL2Sq (crtPullback hcop (tensorField f₁ f₂)) = torusL2Sq f₁ * torusL2Sq f₂) :=
  ⟨⟨torusDiv_sum_eq_zero g, torusLaplacian_dirichlet_energy f,
      (torusLaplacian_spectral_sandwich f).1, (torusLaplacian_spectral_sandwich f).2⟩,
    weightedRayleigh_spectral_geometric_envelope hdist f,
    ⟨torusL1_min_max_sandwich ω, torus_l1_l2_linf_chain ω⟩,
    ⟨crt_l2Sq_conservation hcop F, crt_tensor_l2Sq_factor hcop f₁ f₂⟩⟩

end UnifiedCertificate

end Navier.Analysis.TorusHodgeModularBKM
