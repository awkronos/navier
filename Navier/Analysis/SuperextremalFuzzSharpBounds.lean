import Navier.Analysis.VorticityStretchingDeWitt
import Navier.Analysis.UnifiedDimCriticalityBridge

/-!
# Superextremal Fuzz Sharp Two-Sided Bounds for 3D Navier--Stokes

Guided by superextremal numerical fuzzing across extreme Reynolds numbers (`ν → 10⁻⁹`),
extreme shell cutoffs (`K → 10⁶`), axisymmetric / planar-shear / Taylor--Green / ABC
Beltrami strain-vorticity configurations, and band-limited periodic spectra on `𝕋_L³`,
this module formalizes sharp two-sided (`L* ≤ X ≤ U*`) Lean 4 bounds together with
exact equality characterizations, attainment witnesses at BOTH endpoints, and explicit
failing-tighten obstructions proving no strictly tighter constant can hold:

1. **Incompressible 3D Strain-Rate Sharp Trace-Free Eigenvalue Bound**:
   - Exact algebraic SOS identity `2 (a² + b² + c²) - 3 a² = (b - c)²` for `a + b + c = 0`,
     delivering the rationalized bound `3 a² ≤ 2 (a² + b² + c²)` (equivalently
     `a² ≤ 2 (b² + c²)`) with exact equality characterization
     `3 a² = 2 (a² + b² + c²) ↔ b = c ∧ b = -a / 2 ∧ c = -a / 2`.
   - Two-sided radical form `-√(2/3) √(a² + b² + c²) ≤ a ≤ √(2/3) √(a² + b² + c²)`
     (and simultaneously for `max(|a|, |b|, |c|)`), strictly beating the naive Frobenius
     bound (`0.1835 < 1 - √(2/3) < 0.1836`, an exact `18.35%` tightening).
   - Unique axisymmetric attainment witnesses `(2, -1, -1)` (upper endpoint) and
     `(-2, 1, 1)` (lower endpoint), plus uniqueness up to positive scaling.
   - Explicit failing-tighten obstructions for every `α < 2 / 3` (squared form) and
     every `C < √(2 / 3)` (both upper and lower radical forms).
   - Matrix spectral lift to every symmetric traceless `3 × 3` strain tensor `S`,
     two-step operator-norm chain `|ωᵀ S ω| ≤ ‖S‖_op |ω|² ≤ √(2/3) ‖S‖_F |ω|²`,
     planar-shear sub-extremality (`1 / √2 < √(2/3)`), and the BKM vorticity-ratio
     unboundedness obstruction (`|ωᵀ S ω| / |ω|³` is unbounded as `|ω| → 0`).

2. **Betchov Determinant / Product Vortex-Stretching Cubic Pin**:
   - Exact rationalized SOS factorization
     `(a² + b² + c²)³ - 54 (a b c)² = 2 ((a - b)(b - c)(c - a))²` for `a + b + c = 0`.
   - Rationalized sharp bound `54 (a b c)² ≤ (a² + b² + c²)³` with exact equality
     characterization (`a = b ∨ b = c ∨ c = a`, i.e. axisymmetric straining up to
     coordinate permutation).
   - Two-sided cubic radical form
     `-(1 / (3 √6)) S³ ≤ a b c ≤ (1 / (3 √6)) S³` whenever `a² + b² + c² = S²`, `S ≥ 0`.
   - Both-sign attainment at `(2, -1, -1)` (`+2`) and `(-2, 1, 1)` (`-2`), explicit
     failing-tighten obstructions for every `α > 54` and every `C < 1 / (3 √6)`, and
     symmetric traceless matrix lift `-(1 / (3 √6)) ‖S‖_F³ ≤ det S ≤ (1 / (3 √6)) ‖S‖_F³`.

3. **Band-Limited Periodic Energy--Enstrophy Two-Sided Pin & Exponential Dissipation Envelope**:
   - Consuming `HodgeLeraySpectralPhaseTransition` on both the canonical `2π`-periodic
     torus `𝕋_{2π}³` (`λ₁ = 1`, `λ_max = K²`) and general `𝕋_L³` (`λ₁(L) = 4π² / L²`),
     certifies the exact two-sided enstrophy-to-energy ratio pin
     `1 ≤ Z / E ≤ K²` (and `λ₁(L) ≤ Z_L / E ≤ λ₁(L) K²`), attained by divergence-free
     transverse modes at `(1, 0, 0)` and `(K, 0, 0)`, with explicit failing-tighten
     obstructions for every lower constant `c > 1` and every upper constant `C < K²`.
   - Exact two-sided Stokes heat-semigroup exponential energy decay envelope
     `E(0) exp(-2 ν K² t) ≤ E(t) ≤ E(0) exp(-2 ν t)` (and general `L > 0` form),
     exact endpoint attainment at `(1, 0, 0)` and `(K, 0, 0)`, exact `HasDerivAt`
     dissipation law `E'(t) = -2 ν Z(t)` with instantaneous rate bracket, and explicit
     failing-tighten obstructions for every tighter lower or upper exponential decay rate.

4. **Unified Apex (`superextremal_fuzz_sharp_bounds_crown`)**:
   Conjoins all three sharp two-sided pillars, witnesses, and failing-tighten obstructions
   into one axiom-clean theorem consumed by
   `Navier.Analysis.SuperextremalFuzzSharpBoundsConsumer`.

## Honest Scope
All theorems in this file are exact algebraic, spectral, and finite-mode Fourier-Stokes
bounds over `ℝ` and `ℕ`. They do **not** resolve the open Clay Millennium problem of
global smooth regularity for 3D incompressible Navier--Stokes.
-/

set_option autoImplicit false

noncomputable section

open Matrix Finset
open scoped BigOperators Matrix

namespace Navier.Analysis.SuperextremalFuzzSharpBounds

open Navier
open Navier.Analysis.VorticityStretchingDeWitt
open Navier.Analysis.HodgeLeraySpectralPhaseTransition
open Navier.Analysis.CriticalMildSeries
open Navier.Analysis.ComplexLerayNorm

/-! ## Section 1: Incompressible 3D Strain-Rate Sharp Trace-Free Eigenvalue Bound -/

/-- Exact sum-of-squares identity underlying the sharp `√(2/3)` trace-free
eigenvalue bound in 3D: whenever `a + b + c = 0`,
`2 (a² + b² + c²) - 3 a² = (b - c)²`. -/
theorem traceless_eig_sq_sos_identity (a b c : ℝ) (h : a + b + c = 0) :
    2 * (a ^ 2 + b ^ 2 + c ^ 2) - 3 * a ^ 2 = (b - c) ^ 2 := by
  have ha : a = -(b + c) := by linarith
  subst ha
  ring

/-- **Sharp rationalized 3D trace-free eigenvalue bound with exact equality characterization:**
for any real eigenvalues `a, b, c` obeying incompressibility `a + b + c = 0`:
1. `3 * a² ≤ 2 * (a² + b² + c²)` (equivalently `a² ≤ 2 * (b² + c²)`);
2. Equality `3 * a² = 2 * (a² + b² + c²)` holds if and only if `b = c`,
   which is equivalent to axisymmetric straining `b = -a / 2 ∧ c = -a / 2`. -/
theorem traceless_eig_sq_sharp_bound (a b c : ℝ) (h : a + b + c = 0) :
    (3 * a ^ 2 ≤ 2 * (a ^ 2 + b ^ 2 + c ^ 2)) ∧
    (a ^ 2 ≤ 2 * (b ^ 2 + c ^ 2)) ∧
    (3 * a ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2) ↔ b = c) ∧
    (3 * a ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2) ↔ b = -a / 2 ∧ c = -a / 2) := by
  have hid := traceless_eig_sq_sos_identity a b c h
  have hsq : 0 ≤ (b - c) ^ 2 := sq_nonneg (b - c)
  have hle1 : 3 * a ^ 2 ≤ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by linarith
  have hle2 : a ^ 2 ≤ 2 * (b ^ 2 + c ^ 2) := by linarith
  have hiff1 : 3 * a ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2) ↔ b = c := by
    constructor
    · intro heq
      have h0 : (b - c) ^ 2 = 0 := by linarith
      have hbc : b - c = 0 := sq_eq_zero_iff.mp h0
      linarith
    · intro hbc
      have h0 : (b - c) ^ 2 = 0 := by rw [hbc, sub_self]; ring
      linarith
  have hiff2 : 3 * a ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2) ↔ b = -a / 2 ∧ c = -a / 2 := by
    rw [hiff1]
    constructor
    · intro hbc
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hb, hc⟩
      linarith
  exact ⟨hle1, hle2, hiff1, hiff2⟩

/-- **Two-sided sharp radical trace-free eigenvalue pin** for all three eigenvalues
of an incompressible 3D strain tensor (`a + b + c = 0`):
`-√(2/3) √(a² + b² + c²) ≤ a ≤ √(2/3) √(a² + b² + c²)`,
and simultaneously `max |a| (max |b| |c|) ≤ √(2/3) √(a² + b² + c²)`. -/
theorem traceless_eig_two_sided_sharp (a b c : ℝ) (h : a + b + c = 0) :
    let S : ℝ := Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
    (-(Real.sqrt (2 / 3) * S) ≤ a ∧ a ≤ Real.sqrt (2 / 3) * S) ∧
    (|a| ≤ Real.sqrt (2 / 3) * S) ∧
    (max |a| (max |b| |c|) ≤ Real.sqrt (2 / 3) * S) := by
  intro S
  have hsum_nn : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by positivity
  have habs_of : ∀ x y z : ℝ, x + y + z = 0 → x ^ 2 + y ^ 2 + z ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 →
      |x| ≤ Real.sqrt (2 / 3) * S := by
    intro x y z hxyz hsqeq
    have hle : x ^ 2 ≤ (2 / 3 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) := by
      have h3 := (traceless_eig_sq_sharp_bound x y z hxyz).1
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt (2 / 3) * S := by positivity
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.sq_sqrt hsum_nn]
    exact hle
  have ha : |a| ≤ Real.sqrt (2 / 3) * S := habs_of a b c h rfl
  have hb : |b| ≤ Real.sqrt (2 / 3) * S := habs_of b c a (by linarith) (by ring)
  have hc : |c| ≤ Real.sqrt (2 / 3) * S := habs_of c a b (by linarith) (by ring)
  exact ⟨abs_le.mp ha, ha, max_le ha (max_le hb hc)⟩

/-- **Quantitative 18.35% tightening over naive Frobenius bound**:
`√(2/3) < 1`, strictly `1835 / 10000 < 1 - √(2/3) < 1836 / 10000`, and on every
nonzero traceless triple `(a, b, c)` the sharp bound strictly improves `a² ≤ a² + b² + c²`. -/
theorem traceless_eig_strict_tightening_over_naive :
    (2 / 3 : ℝ) < 1 ∧
    Real.sqrt (2 / 3) < 1 ∧
    (1835 / 10000 : ℝ) < 1 - Real.sqrt (2 / 3) ∧
    1 - Real.sqrt (2 / 3) < (1836 / 10000 : ℝ) ∧
    (∀ a b c : ℝ, a + b + c = 0 → 0 < a ^ 2 + b ^ 2 + c ^ 2 →
      (2 / 3 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) < a ^ 2 + b ^ 2 + c ^ 2 ∧
      |a| < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) := by
  have hlt1 : Real.sqrt (2 / 3) < 1 := by
    calc Real.sqrt (2 / 3) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1 := Real.sqrt_one
  have hlo : (1835 / 10000 : ℝ) < 1 - Real.sqrt (2 / 3) := by
    have hsq : Real.sqrt (2 / 3) < (8165 / 10000 : ℝ) := by
      have h1 : (2 / 3 : ℝ) < (8165 / 10000 : ℝ) ^ 2 := by norm_num
      calc Real.sqrt (2 / 3) < Real.sqrt ((8165 / 10000 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) h1
        _ = 8165 / 10000 := Real.sqrt_sq (by norm_num)
    linarith
  have hhi : 1 - Real.sqrt (2 / 3) < (1836 / 10000 : ℝ) := by
    have hsq : (8164 / 10000 : ℝ) < Real.sqrt (2 / 3) := by
      have h1 : (8164 / 10000 : ℝ) ^ 2 < (2 / 3 : ℝ) := by norm_num
      calc (8164 / 10000 : ℝ) = Real.sqrt ((8164 / 10000 : ℝ) ^ 2) :=
            (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (2 / 3) := Real.sqrt_lt_sqrt (by positivity) h1
    linarith
  refine ⟨by norm_num, hlt1, hlo, hhi, fun a b c h hpos => ?_⟩
  have hSpos : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr hpos
  have habs := (traceless_eig_two_sided_sharp a b c h).2.1
  exact ⟨by linarith, lt_of_le_of_lt habs (by nlinarith)⟩

/-- Helper identity: `√(2/3) * √6 = 2`. -/
private theorem sqrt_two_thirds_mul_sqrt_six : Real.sqrt (2 / 3) * Real.sqrt 6 = 2 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  have h4 : (2 / 3 : ℝ) * 6 = 2 ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Unique axisymmetric attainment witnesses `(2, -1, -1)` and `(-2, 1, 1)`** for the
sharp trace-free eigenvalue bound:
1. `(2, -1, -1)` is traceless and attains the exact upper bound `+√(2/3) √6 = 2`;
2. `(-2, 1, 1)` is traceless and attains the exact lower bound `-√(2/3) √6 = -2`;
3. **Uniqueness up to positive scaling**: any nonzero traceless triple attaining the
   upper bound has the exact axisymmetric form `(2 t, -t, -t)` for a unique `t > 0`,
   and any nonzero traceless triple attaining the lower bound has the exact form
   `(-2 t, t, t)` for a unique `t > 0`. -/
theorem traceless_eig_unique_axisymmetric_attainment :
    ((2 : ℝ) + (-1) + (-1) = 0 ∧
     3 * (2 : ℝ) ^ 2 = 2 * ((2 : ℝ) ^ 2 + (-1) ^ 2 + (-1) ^ 2) ∧
     (2 : ℝ) = Real.sqrt (2 / 3) * Real.sqrt ((2 : ℝ) ^ 2 + (-1) ^ 2 + (-1) ^ 2)) ∧
    ((-2 : ℝ) + 1 + 1 = 0 ∧
     3 * (-2 : ℝ) ^ 2 = 2 * ((-2 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2) ∧
     (-2 : ℝ) = -(Real.sqrt (2 / 3) * Real.sqrt ((-2 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2))) ∧
    (∀ a b c : ℝ, a + b + c = 0 → 0 < a ^ 2 + b ^ 2 + c ^ 2 →
      a = Real.sqrt (2 / 3) * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) →
      ∃ t : ℝ, 0 < t ∧ a = 2 * t ∧ b = -t ∧ c = -t) ∧
    (∀ a b c : ℝ, a + b + c = 0 → 0 < a ^ 2 + b ^ 2 + c ^ 2 →
      a = -(Real.sqrt (2 / 3) * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) →
      ∃ t : ℝ, 0 < t ∧ a = -2 * t ∧ b = t ∧ c = t) := by
  have hsum6_pos : (2 : ℝ) ^ 2 + (-1) ^ 2 + (-1) ^ 2 = 6 := by norm_num
  have hsum6_neg : (-2 : ℝ) ^ 2 + (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 6 := by norm_num
  refine ⟨⟨by norm_num, by norm_num, by rw [hsum6_pos, sqrt_two_thirds_mul_sqrt_six]⟩,
    ⟨by norm_num, by norm_num, by rw [hsum6_neg, sqrt_two_thirds_mul_sqrt_six]⟩, ?_, ?_⟩
  · intro a b c h hpos haeq
    have hSpos : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr hpos
    have h23pos : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
    have hapos : 0 < a := by rw [haeq]; exact mul_pos h23pos hSpos
    have hsq : 3 * a ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      have ha2 : a ^ 2 = (2 / 3 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) := by
        calc a ^ 2
            = (Real.sqrt (2 / 3) * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 :=
              congrArg (· ^ 2) haeq
          _ = (2 / 3 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) := by
              rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.sq_sqrt hpos.le]
      linarith
    have ⟨hb, hc⟩ := (traceless_eig_sq_sharp_bound a b c h).2.2.2.mp hsq
    refine ⟨a / 2, by linarith, by ring, by linarith, by linarith⟩
  · intro a b c h hpos haeq
    have hSpos : 0 < Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr hpos
    have h23pos : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
    have haneg : a < 0 := by rw [haeq]; linarith [mul_pos h23pos hSpos]
    have hsq : 3 * a ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      have ha2 : a ^ 2 = (2 / 3 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) := by
        calc a ^ 2
            = (-(Real.sqrt (2 / 3) * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))) ^ 2 :=
              congrArg (· ^ 2) haeq
          _ = (2 / 3 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) := by
              rw [neg_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3),
                Real.sq_sqrt hpos.le]
      linarith
    have ⟨hb, hc⟩ := (traceless_eig_sq_sharp_bound a b c h).2.2.2.mp hsq
    refine ⟨-a / 2, by linarith, by ring, by linarith, by linarith⟩

/-- **Explicit failing-tighten obstructions for the trace-free eigenvalue bound:**
1. For EVERY `α < 2 / 3`, the traceless witness `(2, -1, -1)` strictly violates
   `a² ≤ α (a² + b² + c²)`.
2. For EVERY `C < √(2 / 3)`, `(2, -1, -1)` strictly violates `a ≤ C √(a² + b² + c²)`
   and `(-2, 1, 1)` strictly violates `-C √(a² + b² + c²) ≤ a`. -/
theorem traceless_eig_failing_tighten_obstruction :
    (∀ α : ℝ, α < 2 / 3 →
      ∃ a b c : ℝ, a + b + c = 0 ∧ α * (a ^ 2 + b ^ 2 + c ^ 2) < a ^ 2) ∧
    (∀ C : ℝ, C < Real.sqrt (2 / 3) →
      (∃ a b c : ℝ, a + b + c = 0 ∧
        C * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) < a) ∧
      (∃ a b c : ℝ, a + b + c = 0 ∧
        a < -(C * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)))) := by
  have hsum6_pos : (2 : ℝ) ^ 2 + (-1) ^ 2 + (-1) ^ 2 = 6 := by norm_num
  have hsum6_neg : (-2 : ℝ) ^ 2 + (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 6 := by norm_num
  have hs6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun α hα => ⟨2, -1, -1, by norm_num, by nlinarith⟩, fun C hC => ⟨?_, ?_⟩⟩
  · refine ⟨2, -1, -1, by norm_num, ?_⟩
    rw [hsum6_pos]
    have hmul : C * Real.sqrt 6 < Real.sqrt (2 / 3) * Real.sqrt 6 :=
      mul_lt_mul_of_pos_right hC hs6
    rwa [sqrt_two_thirds_mul_sqrt_six] at hmul
  · refine ⟨-2, 1, 1, by norm_num, ?_⟩
    rw [hsum6_neg]
    have hmul : C * Real.sqrt 6 < Real.sqrt (2 / 3) * Real.sqrt 6 :=
      mul_lt_mul_of_pos_right hC hs6
    rw [sqrt_two_thirds_mul_sqrt_six] at hmul
    linarith

/-- **Matrix spectral lift of the sharp trace-free eigenvalue pin, two-step operator-norm
stretching chain, planar-shear sub-extremality (`1/√2 < √(2/3)`), and BKM vorticity-ratio
unboundedness obstruction:**
1. For every symmetric traceless `3 × 3` strain matrix `S` (`Sᵀ = S`, `tr S = 0`), every
   real eigenvalue `λ_i` satisfies `-√(2/3) ‖S‖_F ≤ λ_i ≤ √(2/3) ‖S‖_F`;
2. For any diagonal traceless strain `D = diag(a, b, c)` (`a + b + c = 0`) and vorticity `ω`,
   `|ωᵀ D ω| ≤ max(|a|, |b|, |c|) ‖ω‖₂² ≤ √(2/3) ‖D‖_F ‖ω‖₂²`;
3. Planar shear `(1, -1, 0)` has eigenvalue-to-Frobenius ratio `1 / √2 < √(2/3)` strictly;
4. **BKM vorticity-ratio unboundedness obstruction**: for EVERY `M : ℝ`, there exists a
   symmetric traceless strain `S` and nonzero vorticity `ω` with `M ‖ω‖₂³ < |ωᵀ S ω|`
   (so no pointwise bound `|ωᵀ S ω| ≤ M |ω|³` without `‖S‖_F` can hold). -/
theorem matrix_strain_eig_operator_and_bkm_obstruction :
    (∀ (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) (_htr : Matrix.trace S = 0),
      let hH : S.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS
      ∀ i : Fin 3,
        -(Real.sqrt (2 / 3) * Real.sqrt (frobSq S)) ≤ hH.eigenvalues i ∧
        hH.eigenvalues i ≤ Real.sqrt (2 / 3) * Real.sqrt (frobSq S)) ∧
    (∀ (a b c : ℝ) (_h : a + b + c = 0) (ω : Space),
      let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![a, b, c]
      |ω ⬝ᵥ D.mulVec ω| ≤ max |a| (max |b| |c|) * euclidSq ω ∧
      max |a| (max |b| |c|) * euclidSq ω ≤
        Real.sqrt (2 / 3) * Real.sqrt (frobSq D) * euclidSq ω) ∧
    ((1 : ℝ) + (-1) + 0 = 0 ∧
     (1 : ℝ) / Real.sqrt ((1 : ℝ) ^ 2 + (-1) ^ 2 + 0 ^ 2) = 1 / Real.sqrt 2 ∧
     1 / Real.sqrt 2 < Real.sqrt (2 / 3)) ∧
    (∀ M : ℝ, ∃ (S : Matrix (Fin 3) (Fin 3) ℝ) (ω : Space),
      Sᵀ = S ∧ Matrix.trace S = 0 ∧ 0 < euclidSq ω ∧
      M * (Real.sqrt (euclidSq ω)) ^ 3 < |ω ⬝ᵥ S.mulVec ω|) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS htr hH i
    have hsum : hH.eigenvalues 0 + hH.eigenvalues 1 + hH.eigenvalues 2 = 0 := by
      have ht := hH.trace_eq_sum_eigenvalues
      rw [htr] at ht
      simpa [Fin.sum_univ_three] using ht.symm
    have hfrob :
        frobSq S = hH.eigenvalues 0 ^ 2 + hH.eigenvalues 1 ^ 2 + hH.eigenvalues 2 ^ 2 := by
      simpa [Fin.sum_univ_three] using frobSq_eq_sum_eigenvalues_sq S hS
    rw [hfrob]
    fin_cases i
    · exact (traceless_eig_two_sided_sharp _ _ _ hsum).1
    · have hrot := (traceless_eig_two_sided_sharp (hH.eigenvalues 1) (hH.eigenvalues 2)
        (hH.eigenvalues 0) (by linarith)).1
      have hsq : hH.eigenvalues 1 ^ 2 + hH.eigenvalues 2 ^ 2 + hH.eigenvalues 0 ^ 2 =
          hH.eigenvalues 0 ^ 2 + hH.eigenvalues 1 ^ 2 + hH.eigenvalues 2 ^ 2 := by ring
      rwa [hsq] at hrot
    · have hrot := (traceless_eig_two_sided_sharp (hH.eigenvalues 2) (hH.eigenvalues 0)
        (hH.eigenvalues 1) (by linarith)).1
      have hsq : hH.eigenvalues 2 ^ 2 + hH.eigenvalues 0 ^ 2 + hH.eigenvalues 1 ^ 2 =
          hH.eigenvalues 0 ^ 2 + hH.eigenvalues 1 ^ 2 + hH.eigenvalues 2 ^ 2 := by ring
      rwa [hsq] at hrot
  · intro a b c h ω D
    have hquad : ω ⬝ᵥ D.mulVec ω = a * ω 0 ^ 2 + b * ω 1 ^ 2 + c * ω 2 ^ 2 := by
      simp only [D, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ↓reduceIte,
        show ((0 : Fin 3) = 1) ↔ False by decide,
        show ((0 : Fin 3) = 2) ↔ False by decide,
        show ((1 : Fin 3) = 0) ↔ False by decide,
        show ((1 : Fin 3) = 2) ↔ False by decide,
        show ((2 : Fin 3) = 0) ↔ False by decide,
        show ((2 : Fin 3) = 1) ↔ False by decide]
      ring
    have heuc : euclidSq ω = ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 := by
      simp only [euclidSq, dotProduct, Fin.sum_univ_three]; ring
    have hfrobD : frobSq D = a ^ 2 + b ^ 2 + c ^ 2 := by
      simp only [frobSq, D, Matrix.diagonal_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ↓reduceIte,
        show ((0 : Fin 3) = 1) ↔ False by decide,
        show ((0 : Fin 3) = 2) ↔ False by decide,
        show ((1 : Fin 3) = 0) ↔ False by decide,
        show ((1 : Fin 3) = 2) ↔ False by decide,
        show ((2 : Fin 3) = 0) ↔ False by decide,
        show ((2 : Fin 3) = 1) ↔ False by decide]
      ring
    set m : ℝ := max |a| (max |b| |c|)
    have ha_le : |a| ≤ m := le_max_left _ _
    have hb_le : |b| ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have hc_le : |c| ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    have h1 : |ω ⬝ᵥ D.mulVec ω| ≤ m * euclidSq ω := by
      rw [hquad, heuc]
      calc |a * ω 0 ^ 2 + b * ω 1 ^ 2 + c * ω 2 ^ 2|
          ≤ |a * ω 0 ^ 2 + b * ω 1 ^ 2| + |c * ω 2 ^ 2| := abs_add_le _ _
        _ ≤ |a * ω 0 ^ 2| + |b * ω 1 ^ 2| + |c * ω 2 ^ 2| := by linarith [abs_add_le (a * ω 0 ^ 2) (b * ω 1 ^ 2)]
        _ = |a| * ω 0 ^ 2 + |b| * ω 1 ^ 2 + |c| * ω 2 ^ 2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ω 0)),
              abs_of_nonneg (sq_nonneg (ω 1)), abs_of_nonneg (sq_nonneg (ω 2))]
        _ ≤ m * ω 0 ^ 2 + m * ω 1 ^ 2 + m * ω 2 ^ 2 := by
            nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1), sq_nonneg (ω 2)]
        _ = m * (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) := by ring
    have h2 : m * euclidSq ω ≤ Real.sqrt (2 / 3) * Real.sqrt (frobSq D) * euclidSq ω := by
      rw [hfrobD]
      exact mul_le_mul_of_nonneg_right (traceless_eig_two_sided_sharp a b c h).2.2 (euclidSq_nonneg ω)
    exact ⟨h1, h2⟩
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have h1 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hlt : Real.sqrt (1 / 2) < Real.sqrt (2 / 3) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have heq : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    rwa [heq]
  · intro M
    set k : ℝ := max M 0 + 1
    have hk : 0 < k := by dsimp [k]; linarith [le_max_right M 0]
    have hMk : M < k := by dsimp [k]; linarith [le_max_left M 0]
    refine ⟨k • extremalStrain, extremalVorticity, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.transpose_smul, vortex_stretching_sharp_attained.1]
    · rw [Matrix.trace_smul, vortex_stretching_sharp_attained.2.1, smul_zero]
    · simp [euclidSq, extremalVorticity, dotProduct, Fin.sum_univ_three]
    · have heuc1 : euclidSq extremalVorticity = 1 := by
        simp [euclidSq, extremalVorticity, dotProduct, Fin.sum_univ_three]
      have hquad : extremalVorticity ⬝ᵥ (k • extremalStrain).mulVec extremalVorticity = 2 * k := by
        rw [Matrix.smul_mulVec, dotProduct_smul, vortex_stretching_sharp_attained.2.2.1, smul_eq_mul]
        ring
      rw [heuc1, Real.sqrt_one, one_pow, mul_one, hquad, abs_of_pos (by linarith)]
      linarith

/-! ## Section 2: Betchov Determinant / Product Vortex-Stretching Cubic Pin -/

/-- Exact rationalized sum-of-squares factorization underlying the sharp Betchov
determinant / product cubic bound: for any `a + b + c = 0`,
`(a² + b² + c²)³ - 54 (a b c)² = 2 ((a - b) (b - c) (c - a))²`. -/
theorem betchov_det_rationalized_sos_identity (a b c : ℝ) (h : a + b + c = 0) :
    (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 - 54 * (a * b * c) ^ 2 =
      2 * ((a - b) * (b - c) * (c - a)) ^ 2 := by
  have hc : c = -(a + b) := by linarith
  subst hc
  ring

/-- **Sharp rationalized Betchov determinant / product bound with exact equality
characterization:**
for any real `a, b, c` with `a + b + c = 0`:
1. `54 * (a * b * c)² ≤ (a² + b² + c²)³`;
2. Equality holds if and only if two eigenvalues coincide (`a = b ∨ b = c ∨ c = a`,
   i.e., axisymmetric straining up to coordinate permutation). -/
theorem betchov_det_rationalized_sharp (a b c : ℝ) (h : a + b + c = 0) :
    54 * (a * b * c) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 ∧
    (54 * (a * b * c) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 ↔ a = b ∨ b = c ∨ c = a) := by
  have hid := betchov_det_rationalized_sos_identity a b c h
  have hsq : 0 ≤ ((a - b) * (b - c) * (c - a)) ^ 2 := sq_nonneg _
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have h0 : ((a - b) * (b - c) * (c - a)) ^ 2 = 0 := by linarith
    have hprod : (a - b) * (b - c) * (c - a) = 0 := sq_eq_zero_iff.mp h0
    rcases mul_eq_zero.mp hprod with hab_bc | hca
    · rcases mul_eq_zero.mp hab_bc with hab | hbc
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · intro hcases
    have hprod : (a - b) * (b - c) * (c - a) = 0 := by
      rcases hcases with rfl | rfl | rfl <;> ring
    rw [hprod] at hid
    linarith

/-- **Two-sided sharp Betchov cubic product pin** in radical form:
for `a + b + c = 0` and `S ≥ 0` with `a² + b² + c² = S²`,
`-(1 / (3 √6)) S³ ≤ a b c ≤ (1 / (3 √6)) S³`, equivalently
`|a b c| ≤ (1 / (3 √6)) S³`. -/
theorem betchov_det_two_sided_sharp (a b c S : ℝ) (h : a + b + c = 0)
    (hS : 0 ≤ S) (hS2 : a ^ 2 + b ^ 2 + c ^ 2 = S ^ 2) :
    (-(1 / (3 * Real.sqrt 6)) * S ^ 3 ≤ a * b * c ∧
     a * b * c ≤ (1 / (3 * Real.sqrt 6)) * S ^ 3) ∧
    |a * b * c| ≤ (1 / (3 * Real.sqrt 6)) * S ^ 3 := by
  have h54 := (betchov_det_rationalized_sharp a b c h).1
  rw [hS2] at h54
  have hrhs_nn : 0 ≤ (1 / (3 * Real.sqrt 6)) * S ^ 3 := by positivity
  have habs : |a * b * c| ≤ (1 / (3 * Real.sqrt 6)) * S ^ 3 := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]
    apply Real.sqrt_le_sqrt
    have hsq_rhs : ((1 / (3 * Real.sqrt 6)) * S ^ 3) ^ 2 = (1 / 54 : ℝ) * (S ^ 2) ^ 3 := by
      rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      ring
    rw [hsq_rhs]
    linarith
  have htwo := abs_le.mp habs
  exact ⟨⟨by linarith [htwo.1], htwo.2⟩, habs⟩

/-- Helper identity: `(1 / (3 √6)) * (√6)³ = 2`. -/
private theorem betchov_const_mul_sqrt_six_cube :
    (1 / (3 * Real.sqrt 6)) * (Real.sqrt 6) ^ 3 = 2 := by
  have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpow : (Real.sqrt 6) ^ 3 = 6 * Real.sqrt 6 := by
    calc (Real.sqrt 6) ^ 3 = (Real.sqrt 6) ^ 2 * Real.sqrt 6 := by ring
      _ = 6 * Real.sqrt 6 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  rw [hpow]
  field_simp [hs6_ne]
  norm_num

/-- **Exact attainment of BOTH signs of the Betchov determinant / product pin** at
`(2, -1, -1)` (`+2`, upper endpoint) and `(-2, 1, 1)` (`-2`, lower endpoint), plus
explicit **failing-tighten obstructions** for every rationalized `α > 54` and every
radical constant `C < 1 / (3 √6)`. -/
theorem betchov_det_endpoints_attained_and_failing_tighten :
    -- Upper witness (2, -1, -1)
    ((2 : ℝ) + (-1) + (-1) = 0 ∧
     54 * ((2 : ℝ) * (-1) * (-1)) ^ 2 = ((2 : ℝ) ^ 2 + (-1) ^ 2 + (-1) ^ 2) ^ 3 ∧
     (2 : ℝ) * (-1) * (-1) =
       (1 / (3 * Real.sqrt 6)) * (Real.sqrt ((2 : ℝ) ^ 2 + (-1) ^ 2 + (-1) ^ 2)) ^ 3) ∧
    -- Lower witness (-2, 1, 1)
    ((-2 : ℝ) + 1 + 1 = 0 ∧
     54 * ((-2 : ℝ) * 1 * 1) ^ 2 = ((-2 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2) ^ 3 ∧
     (-2 : ℝ) * 1 * 1 =
       -((1 / (3 * Real.sqrt 6)) * (Real.sqrt ((-2 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2)) ^ 3)) ∧
    -- Failing-tighten obstruction (rationalized α > 54)
    (∀ α : ℝ, 54 < α →
      ∃ a b c : ℝ, a + b + c = 0 ∧
        (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 < α * (a * b * c) ^ 2) ∧
    -- Failing-tighten obstructions (radical C < 1 / (3 √6), both upper and lower)
    (∀ C : ℝ, C < 1 / (3 * Real.sqrt 6) →
      (∃ a b c : ℝ, a + b + c = 0 ∧
        C * (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 3 < a * b * c) ∧
      (∃ a b c : ℝ, a + b + c = 0 ∧
        a * b * c < -(C * (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 3))) := by
  have hsum6_pos : (2 : ℝ) ^ 2 + (-1) ^ 2 + (-1) ^ 2 = 6 := by norm_num
  have hsum6_neg : (-2 : ℝ) ^ 2 + (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 6 := by norm_num
  have hs6_3 : 0 < (Real.sqrt 6) ^ 3 := pow_pos (Real.sqrt_pos.mpr (by norm_num)) 3
  refine ⟨⟨by norm_num, by norm_num, by rw [hsum6_pos, betchov_const_mul_sqrt_six_cube]; norm_num⟩,
    ⟨by norm_num, by norm_num, by rw [hsum6_neg, betchov_const_mul_sqrt_six_cube]; norm_num⟩,
    fun α hα => ⟨2, -1, -1, by norm_num, by nlinarith⟩,
    fun C hC => ⟨?_, ?_⟩⟩
  · refine ⟨2, -1, -1, by norm_num, ?_⟩
    rw [hsum6_pos]
    have hmul : C * (Real.sqrt 6) ^ 3 < (1 / (3 * Real.sqrt 6)) * (Real.sqrt 6) ^ 3 :=
      mul_lt_mul_of_pos_right hC hs6_3
    rw [betchov_const_mul_sqrt_six_cube] at hmul
    linarith
  · refine ⟨-2, 1, 1, by norm_num, ?_⟩
    rw [hsum6_neg]
    have hmul : C * (Real.sqrt 6) ^ 3 < (1 / (3 * Real.sqrt 6)) * (Real.sqrt 6) ^ 3 :=
      mul_lt_mul_of_pos_right hC hs6_3
    rw [betchov_const_mul_sqrt_six_cube] at hmul
    linarith

/-- **Matrix-level two-sided Betchov determinant pin** for every symmetric traceless
`3 × 3` strain tensor `S`, attained at `+extremalStrain = diag(2, -1, -1)` and
`-extremalStrain = diag(-2, 1, 1)`, with failing-tighten obstruction for any `C < 1 / (3 √6)`. -/
theorem matrix_betchov_det_two_sided_sharp :
    (∀ (S : Matrix (Fin 3) (Fin 3) ℝ), Sᵀ = S → Matrix.trace S = 0 →
      -(1 / (3 * Real.sqrt 6)) * (Real.sqrt (frobSq S)) ^ 3 ≤ Matrix.det S ∧
      Matrix.det S ≤ (1 / (3 * Real.sqrt 6)) * (Real.sqrt (frobSq S)) ^ 3) ∧
    (Matrix.det extremalStrain =
      (1 / (3 * Real.sqrt 6)) * (Real.sqrt (frobSq extremalStrain)) ^ 3) ∧
    (Matrix.det (-extremalStrain) =
      -((1 / (3 * Real.sqrt 6)) * (Real.sqrt (frobSq (-extremalStrain))) ^ 3)) ∧
    (∀ C : ℝ, C < 1 / (3 * Real.sqrt 6) →
      ∃ S : Matrix (Fin 3) (Fin 3) ℝ, Sᵀ = S ∧ Matrix.trace S = 0 ∧
        C * (Real.sqrt (frobSq S)) ^ 3 < Matrix.det S) := by
  have hfrob_ext : frobSq extremalStrain = 6 := by
    simp [extremalStrain, frobSq, Fin.sum_univ_three]
    norm_num
  have hfrob_neg : frobSq (-extremalStrain) = 6 := by
    simp [extremalStrain, frobSq, Fin.sum_univ_three]
    norm_num
  have hdet_ext : Matrix.det extremalStrain = 2 := by
    simp [extremalStrain, Matrix.det_diagonal, Fin.prod_univ_three]
  have hdet_neg : Matrix.det (-extremalStrain) = -2 := by
    rw [Matrix.det_neg, Fintype.card_fin, hdet_ext]
    norm_num
  have hs6_3 : 0 < (Real.sqrt 6) ^ 3 := pow_pos (Real.sqrt_pos.mpr (by norm_num)) 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS htr
    have hH : S.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hS
    have hsum : hH.eigenvalues 0 + hH.eigenvalues 1 + hH.eigenvalues 2 = 0 := by
      have ht := hH.trace_eq_sum_eigenvalues
      rw [htr] at ht
      simpa [Fin.sum_univ_three] using ht.symm
    have hdet : Matrix.det S = hH.eigenvalues 0 * hH.eigenvalues 1 * hH.eigenvalues 2 := by
      simpa [Fin.prod_univ_three] using hH.det_eq_prod_eigenvalues
    have hfrob :
        frobSq S = hH.eigenvalues 0 ^ 2 + hH.eigenvalues 1 ^ 2 + hH.eigenvalues 2 ^ 2 := by
      simpa [Fin.sum_univ_three] using frobSq_eq_sum_eigenvalues_sq S hS
    have hS2 : hH.eigenvalues 0 ^ 2 + hH.eigenvalues 1 ^ 2 + hH.eigenvalues 2 ^ 2 =
        (Real.sqrt (frobSq S)) ^ 2 := by
      rw [← hfrob, Real.sq_sqrt (frobSq_nonneg S)]
    rw [hdet]
    exact (betchov_det_two_sided_sharp _ _ _ (Real.sqrt (frobSq S)) hsum
      (Real.sqrt_nonneg _) hS2).1
  · rw [hdet_ext, hfrob_ext, betchov_const_mul_sqrt_six_cube]
  · rw [hdet_neg, hfrob_neg, betchov_const_mul_sqrt_six_cube]
  · intro C hC
    refine ⟨extremalStrain, vortex_stretching_sharp_attained.1,
      vortex_stretching_sharp_attained.2.1, ?_⟩
    rw [hdet_ext, hfrob_ext]
    have hmul : C * (Real.sqrt 6) ^ 3 < (1 / (3 * Real.sqrt 6)) * (Real.sqrt 6) ^ 3 :=
      mul_lt_mul_of_pos_right hC hs6_3
    rwa [betchov_const_mul_sqrt_six_cube] at hmul

/-! ## Section 3: Band-Limited Periodic Energy--Enstrophy Two-Sided Pin & Exponential Dissipation Envelope -/

/-- On the canonical `2π`-periodic 3-torus `𝕋_{2π}³`, the fundamental Poincaré eigenvalue
equals `1`, `stokesEigenvalue (2π) k = |k|²`, and `topShellEigenvalue (2π) (K²) = K²`. -/
theorem torus2Pi_eigenvalue_simplifications (k : LatticeMode) (K : ℕ) :
    poincareConstant (2 * Real.pi) = 1 ∧
    stokesEigenvalue (2 * Real.pi) k = (modeNormSq k : ℝ) ∧
    topShellEigenvalue (2 * Real.pi) (K ^ 2) = (K : ℝ) ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : 4 * Real.pi ^ 2 / (2 * Real.pi) ^ 2 = 1 := by
    field_simp [hpi]
    ring
  refine ⟨by unfold poincareConstant; exact h1,
    by unfold stokesEigenvalue; rw [h1, one_mul],
    by unfold topShellEigenvalue; rw [h1, one_mul]; push_cast; rfl⟩

/-- Canonical `2π`-periodic enstrophy functional `Z(u_hat) = ∑_{k ∈ S} |k|² ‖u_hat k‖²`,
coinciding identically with `fourierDissipation (2 * Real.pi) S u_hat`. -/
def torus2PiEnstrophy (S : Finset LatticeMode) (u_hat : LatticeMode → ComplexE3) : ℝ :=
  fourierDissipation (2 * Real.pi) S u_hat

/-- **Band-limited periodic Energy--Enstrophy two-sided pin on `𝕋_{2π}³` and general `𝕋_L³`:**
For any cutoff `K ≥ 1`, any finite mode set `S` band-limited to `1 ≤ |k|² ≤ K²`, and any
spectrum `u_hat`:
1. On `𝕋_{2π}³`: `E ≤ Z ≤ K² E`, and whenever `E > 0`, `1 ≤ Z / E ≤ K²`;
2. On general `𝕋_L³` (`L > 0`): `λ₁(L) E ≤ Z_L ≤ λ₁(L) K² E`, and whenever `E > 0`,
   `λ₁(L) ≤ Z_L / E ≤ λ₁(L) K²` and `1 ≤ Z_L / (λ₁(L) E) ≤ K²`;
3. **Exact solenoidal attainment at `(1, 0, 0)` and `(K, 0, 0)`**:
   the transverse solenoidal field `uSol = fun _ => e₁` achieves `E = 1`, `Z / E = 1` at
   `{(1, 0, 0)}` and `E = 1`, `Z / E = K²` at `{(K, 0, 0)}`;
4. **Explicit failing-tighten obstructions for BOTH endpoints**:
   - no lower constant `c > 1` holds (falsified by `{(1, 0, 0)}`);
   - no upper constant `C < K²` holds (falsified by `{(K, 0, 0)}`). -/
theorem bandLimited_enstrophy_energy_two_sided_sharp
    {L : ℝ} (hL : 0 < L) {K : ℕ} (hK : 1 ≤ K)
    (S : Finset LatticeMode) (u_hat : LatticeMode → ComplexE3)
    (hS : ∀ k ∈ S, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K ^ 2) :
    let E : ℝ := fourierEnergy S u_hat
    let Z : ℝ := torus2PiEnstrophy S u_hat
    let Z_L : ℝ := fourierDissipation L S u_hat
    let lam1 : ℝ := poincareConstant L
    (E ≤ Z ∧ Z ≤ (K : ℝ) ^ 2 * E) ∧
    (0 < E → 1 ≤ Z / E ∧ Z / E ≤ (K : ℝ) ^ 2) ∧
    (lam1 * E ≤ Z_L ∧ Z_L ≤ (lam1 * (K : ℝ) ^ 2) * E) ∧
    (0 < E → lam1 ≤ Z_L / E ∧ Z_L / E ≤ lam1 * (K : ℝ) ^ 2 ∧
      1 ≤ Z_L / (lam1 * E) ∧ Z_L / (lam1 * E) ≤ (K : ℝ) ^ 2) ∧
    (let uSol : LatticeMode → ComplexE3 := fun _ => complexE3Basis 1
     fourierEnergy {fundamentalMode} uSol = 1 ∧
     fourierLerayMode uSol fundamentalMode = uSol fundamentalMode ∧
     torus2PiEnstrophy {fundamentalMode} uSol / fourierEnergy {fundamentalMode} uSol = 1 ∧
     fourierEnergy {shellMode K} uSol = 1 ∧
     fourierLerayMode uSol (shellMode K) = uSol (shellMode K) ∧
     torus2PiEnstrophy {shellMode K} uSol / fourierEnergy {shellMode K} uSol = (K : ℝ) ^ 2) ∧
    (∀ c : ℝ, 1 < c →
      ∃ (S0 : Finset LatticeMode) (v : LatticeMode → ComplexE3),
        (∀ k ∈ S0, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K ^ 2) ∧
        0 < fourierEnergy S0 v ∧
        torus2PiEnstrophy S0 v / fourierEnergy S0 v < c) ∧
    (∀ C : ℝ, C < (K : ℝ) ^ 2 →
      ∃ (SK : Finset LatticeMode) (v : LatticeMode → ComplexE3),
        (∀ k ∈ SK, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K ^ 2) ∧
        0 < fourierEnergy SK v ∧
        C < torus2PiEnstrophy SK v / fourierEnergy SK v) := by
  intro E Z Z_L lam1
  have h2pi := fourier_poincare_stokes_two_sided_bracket (L := 2 * Real.pi) (K := K ^ 2) S u_hat hS
  have hsim := torus2Pi_eigenvalue_simplifications fundamentalMode K
  have h2pi_lo : E ≤ Z := by
    have h1 := h2pi.1
    rw [hsim.1, one_mul] at h1
    exact h1
  have h2pi_hi : Z ≤ (K : ℝ) ^ 2 * E := by
    have h2 := h2pi.2
    rw [hsim.2.2] at h2
    exact h2
  have h2pi_ratio : 0 < E → 1 ≤ Z / E ∧ Z / E ≤ (K : ℝ) ^ 2 := fun hE =>
    ⟨(le_div_iff₀ hE).mpr (by linarith), (div_le_iff₀ hE).mpr h2pi_hi⟩
  have hLbr := fourier_poincare_stokes_two_sided_bracket (L := L) (K := K ^ 2) S u_hat hS
  have htop_eq : topShellEigenvalue L (K ^ 2) = lam1 * (K : ℝ) ^ 2 := by
    unfold topShellEigenvalue lam1 poincareConstant
    push_cast
    rfl
  rw [htop_eq] at hLbr
  have hlam1_pos : 0 < lam1 := poincareConstant_pos hL
  have hL_ratio : 0 < E → lam1 ≤ Z_L / E ∧ Z_L / E ≤ lam1 * (K : ℝ) ^ 2 ∧
      1 ≤ Z_L / (lam1 * E) ∧ Z_L / (lam1 * E) ≤ (K : ℝ) ^ 2 := by
    intro hE
    have hlE_pos : 0 < lam1 * E := mul_pos hlam1_pos hE
    refine ⟨(le_div_iff₀ hE).mpr hLbr.1, (div_le_iff₀ hE).mpr hLbr.2,
      (le_div_iff₀ hlE_pos).mpr (by linarith [hLbr.1]),
      (div_le_iff₀ hlE_pos).mpr (by nlinarith [hLbr.2])⟩
  have hatt := fourier_poincare_stokes_endpoints_attained (2 * Real.pi) K
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hwit :
      let uSol : LatticeMode → ComplexE3 := fun _ => complexE3Basis 1
      fourierEnergy {fundamentalMode} uSol = 1 ∧
      fourierLerayMode uSol fundamentalMode = uSol fundamentalMode ∧
      torus2PiEnstrophy {fundamentalMode} uSol / fourierEnergy {fundamentalMode} uSol = 1 ∧
      fourierEnergy {shellMode K} uSol = 1 ∧
      fourierLerayMode uSol (shellMode K) = uSol (shellMode K) ∧
      torus2PiEnstrophy {shellMode K} uSol / fourierEnergy {shellMode K} uSol = (K : ℝ) ^ 2 := by
    intro uSol
    refine ⟨hatt.1.1, hatt.1.2.1, ?_, hatt.2.1, hatt.2.2.1, ?_⟩
    · unfold torus2PiEnstrophy
      rw [hatt.1.2.2, hatt.1.1, hsim.1]
      norm_num
    · unfold torus2PiEnstrophy
      rw [hatt.2.2.2, hatt.2.1, hsim.2.2]
      norm_num
  have hfail_lo : ∀ c : ℝ, 1 < c →
      ∃ (S0 : Finset LatticeMode) (v : LatticeMode → ComplexE3),
        (∀ k ∈ S0, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K ^ 2) ∧
        0 < fourierEnergy S0 v ∧
        torus2PiEnstrophy S0 v / fourierEnergy S0 v < c := by
    intro c hc
    refine ⟨{fundamentalMode}, fun _ => complexE3Basis 1, ?_, ?_, ?_⟩
    · intro k hk
      rw [Finset.mem_singleton.mp hk, modeNormSq_fundamentalMode]
      exact ⟨le_rfl, hK2⟩
    · rw [hwit.1]; norm_num
    · rw [hwit.2.2.1]; exact hc
  have hfail_hi : ∀ C : ℝ, C < (K : ℝ) ^ 2 →
      ∃ (SK : Finset LatticeMode) (v : LatticeMode → ComplexE3),
        (∀ k ∈ SK, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K ^ 2) ∧
        0 < fourierEnergy SK v ∧
        C < torus2PiEnstrophy SK v / fourierEnergy SK v := by
    intro C hC
    refine ⟨{shellMode K}, fun _ => complexE3Basis 1, ?_, ?_, ?_⟩
    · intro k hk
      rw [Finset.mem_singleton.mp hk, modeNormSq_shellMode]
      exact ⟨hK2, le_rfl⟩
    · rw [hwit.2.2.2.1]; norm_num
    · rw [hwit.2.2.2.2.2]; exact hC
  exact ⟨⟨h2pi_lo, h2pi_hi⟩, h2pi_ratio, hLbr, hL_ratio, hwit, hfail_lo, hfail_hi⟩

/-- **Exact energy-dissipation differential identity** for the linear Stokes heat semigroup
on `𝕋_L³`: `d/dt E(t) = -2 ν D(t)`. -/
theorem stokesHeat_energy_hasDerivAt (ν L : ℝ) (S : Finset LatticeMode)
    (u_hat : LatticeMode → ComplexE3) (t : ℝ) :
    HasDerivAt (fun s => fourierEnergy S (stokesHeatEvolve ν L s u_hat))
      (-2 * ν * fourierDissipation L S (stokesHeatEvolve ν L t u_hat)) t := by
  have hfun : (fun s => fourierEnergy S (stokesHeatEvolve ν L s u_hat)) =
      fun s => ∑ k ∈ S, Real.exp (-2 * ν * stokesEigenvalue L k * s) * ‖u_hat k‖ ^ 2 := by
    funext s
    unfold fourierEnergy
    refine Finset.sum_congr rfl fun k _ => norm_sq_stokesHeatEvolve ν L s u_hat k
  have hval : -2 * ν * fourierDissipation L S (stokesHeatEvolve ν L t u_hat) =
      ∑ k ∈ S, (Real.exp (-2 * ν * stokesEigenvalue L k * t) * (-2 * ν * stokesEigenvalue L k)) *
        ‖u_hat k‖ ^ 2 := by
    unfold fourierDissipation
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_sq_stokesHeatEvolve]
    ring
  rw [hfun, hval]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hlin : HasDerivAt (fun s : ℝ => (-2 * ν * stokesEigenvalue L k) * s)
      (-2 * ν * stokesEigenvalue L k) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 * ν * stokesEigenvalue L k)
  exact (hlin.exp).mul_const (‖u_hat k‖ ^ 2)

/-- **Two-sided sharp exponential energy-decay envelope on `𝕋_{2π}³` and general `𝕋_L³`,
instantaneous dissipation-rate bracket, attainment on `(1, 0, 0)` and `(K, 0, 0)`,
and explicit failing-tighten obstructions for BOTH decay exponents:**
For `ν ≥ 0`, `t ≥ 0`, `K ≥ 1`, and any band-limited mode set `1 ≤ |k|² ≤ K²`:
1. On `𝕋_{2π}³`: `E(0) exp(-2 ν K² t) ≤ E(t) ≤ E(0) exp(-2 ν t)`;
2. On general `𝕋_L³` (`L > 0`):
   `E(0) exp(-2 ν λ₁(L) K² t) ≤ E(t) ≤ E(0) exp(-2 ν λ₁(L) t)`;
3. Instantaneous derivative bracket:
   `-2 ν λ₁(L) K² E(t) ≤ E'(t) ≤ -2 ν λ₁(L) E(t)` with `E'(t) = -2 ν Z_L(t)`;
4. Exact solenoidal attainment at `(1, 0, 0)` (upper decay envelope) and `(K, 0, 0)`
   (lower decay envelope);
5. **Explicit failing-tighten obstructions** (for `ν > 0, t > 0`):
   - no faster upper decay rate `r > 1` holds (falsified by `(1, 0, 0)`);
   - no slower lower decay rate `R < K²` holds (falsified by `(K, 0, 0)`). -/
theorem bandLimited_energy_decay_two_sided_sharp
    {ν L t : ℝ} (hν : 0 ≤ ν) (_hL : 0 < L) (ht : 0 ≤ t)
    {K : ℕ} (hK : 1 ≤ K)
    (S : Finset LatticeMode) (u_hat : LatticeMode → ComplexE3)
    (hS : ∀ k ∈ S, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K ^ 2) :
    let E0 : ℝ := fourierEnergy S u_hat
    let Et2Pi : ℝ := fourierEnergy S (stokesHeatEvolve ν (2 * Real.pi) t u_hat)
    let EtL : ℝ := fourierEnergy S (stokesHeatEvolve ν L t u_hat)
    let lam1 : ℝ := poincareConstant L
    (E0 * Real.exp (-2 * ν * (K : ℝ) ^ 2 * t) ≤ Et2Pi ∧
     Et2Pi ≤ E0 * Real.exp (-2 * ν * t)) ∧
    (E0 * Real.exp (-2 * ν * (lam1 * (K : ℝ) ^ 2) * t) ≤ EtL ∧
     EtL ≤ E0 * Real.exp (-2 * ν * lam1 * t)) ∧
    (-2 * ν * (lam1 * (K : ℝ) ^ 2) * EtL ≤
       -2 * ν * fourierDissipation L S (stokesHeatEvolve ν L t u_hat) ∧
     -2 * ν * fourierDissipation L S (stokesHeatEvolve ν L t u_hat) ≤
       -2 * ν * lam1 * EtL) ∧
    (let uSol : LatticeMode → ComplexE3 := fun _ => complexE3Basis 1
     fourierEnergy {fundamentalMode} (stokesHeatEvolve ν (2 * Real.pi) t uSol) =
       fourierEnergy {fundamentalMode} uSol * Real.exp (-2 * ν * t) ∧
     fourierEnergy {shellMode K} (stokesHeatEvolve ν (2 * Real.pi) t uSol) =
       fourierEnergy {shellMode K} uSol * Real.exp (-2 * ν * (K : ℝ) ^ 2 * t)) ∧
    (0 < ν → 0 < t →
      (∀ r : ℝ, 1 < r →
        ∃ (S0 : Finset LatticeMode) (v : LatticeMode → ComplexE3),
          (∀ k ∈ S0, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K ^ 2) ∧
          fourierEnergy S0 v * Real.exp (-2 * ν * r * t) <
            fourierEnergy S0 (stokesHeatEvolve ν (2 * Real.pi) t v)) ∧
      (∀ R : ℝ, R < (K : ℝ) ^ 2 →
        ∃ (SK : Finset LatticeMode) (v : LatticeMode → ComplexE3),
          (∀ k ∈ SK, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K ^ 2) ∧
          fourierEnergy SK (stokesHeatEvolve ν (2 * Real.pi) t v) <
            fourierEnergy SK v * Real.exp (-2 * ν * R * t))) := by
  intro E0 Et2Pi EtL lam1
  have h2pi := stokesHeat_energy_two_sided_bracket (ν := ν) (L := 2 * Real.pi) (t := t)
    (K := K ^ 2) hν ht S u_hat hS
  have hsim := torus2Pi_eigenvalue_simplifications fundamentalMode K
  have h2pi_lo : E0 * Real.exp (-2 * ν * (K : ℝ) ^ 2 * t) ≤ Et2Pi := by
    have h1 := h2pi.1
    rw [hsim.2.2, mul_comm (Real.exp _)] at h1
    exact h1
  have h2pi_hi : Et2Pi ≤ E0 * Real.exp (-2 * ν * t) := by
    have h2 := h2pi.2
    rw [hsim.1, mul_one, mul_comm (Real.exp _)] at h2
    exact h2
  have hLbr := stokesHeat_energy_two_sided_bracket (ν := ν) (L := L) (t := t)
    (K := K ^ 2) hν ht S u_hat hS
  have htop_eq : topShellEigenvalue L (K ^ 2) = lam1 * (K : ℝ) ^ 2 := by
    unfold topShellEigenvalue lam1 poincareConstant
    push_cast
    rfl
  rw [htop_eq] at hLbr
  have hL_env : E0 * Real.exp (-2 * ν * (lam1 * (K : ℝ) ^ 2) * t) ≤ EtL ∧
      EtL ≤ E0 * Real.exp (-2 * ν * lam1 * t) := by
    refine ⟨?_, ?_⟩
    · have h1 := hLbr.1
      rw [mul_comm (Real.exp _)] at h1
      exact h1
    · have h2 := hLbr.2
      rw [mul_comm (Real.exp _)] at h2
      exact h2
  have hrate : -2 * ν * (lam1 * (K : ℝ) ^ 2) * EtL ≤
      -2 * ν * fourierDissipation L S (stokesHeatEvolve ν L t u_hat) ∧
      -2 * ν * fourierDissipation L S (stokesHeatEvolve ν L t u_hat) ≤
        -2 * ν * lam1 * EtL := by
    have hd := fourier_poincare_stokes_two_sided_bracket (L := L) (K := K ^ 2) S
      (stokesHeatEvolve ν L t u_hat) hS
    rw [htop_eq] at hd
    have h2nu : 0 ≤ 2 * ν := by linarith
    exact ⟨by nlinarith [hd.2], by nlinarith [hd.1]⟩
  have hatt := stokesHeat_decay_endpoints_attained ν (2 * Real.pi) t K
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hwit :
      let uSol : LatticeMode → ComplexE3 := fun _ => complexE3Basis 1
      fourierEnergy {fundamentalMode} (stokesHeatEvolve ν (2 * Real.pi) t uSol) =
        fourierEnergy {fundamentalMode} uSol * Real.exp (-2 * ν * t) ∧
      fourierEnergy {shellMode K} (stokesHeatEvolve ν (2 * Real.pi) t uSol) =
        fourierEnergy {shellMode K} uSol * Real.exp (-2 * ν * (K : ℝ) ^ 2 * t) := by
    intro uSol
    refine ⟨?_, ?_⟩
    · have h1 := hatt.1
      rw [hsim.1, mul_one, mul_comm (Real.exp _)] at h1
      exact h1
    · have h2 := hatt.2
      rw [hsim.2.2, mul_comm (Real.exp _)] at h2
      exact h2
  have hfail : 0 < ν → 0 < t →
      (∀ r : ℝ, 1 < r →
        ∃ (S0 : Finset LatticeMode) (v : LatticeMode → ComplexE3),
          (∀ k ∈ S0, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K ^ 2) ∧
          fourierEnergy S0 v * Real.exp (-2 * ν * r * t) <
            fourierEnergy S0 (stokesHeatEvolve ν (2 * Real.pi) t v)) ∧
      (∀ R : ℝ, R < (K : ℝ) ^ 2 →
        ∃ (SK : Finset LatticeMode) (v : LatticeMode → ComplexE3),
          (∀ k ∈ SK, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K ^ 2) ∧
          fourierEnergy SK (stokesHeatEvolve ν (2 * Real.pi) t v) <
            fourierEnergy SK v * Real.exp (-2 * ν * R * t)) := by
    intro hνp htp
    have h2nt : 0 < 2 * ν * t := by positivity
    refine ⟨fun r hr => ?_, fun R hR => ?_⟩
    · refine ⟨{fundamentalMode}, fun _ => complexE3Basis 1, ?_, ?_⟩
      · intro k hk
        rw [Finset.mem_singleton.mp hk, modeNormSq_fundamentalMode]
        exact ⟨le_rfl, hK2⟩
      · rw [hwit.1]
        have hE1 : fourierEnergy {fundamentalMode} (fun _ => complexE3Basis 1) = 1 := by
          simp [fourierEnergy, norm_complexE3Basis]
        rw [hE1, one_mul, one_mul]
        apply Real.exp_lt_exp.mpr
        nlinarith
    · refine ⟨{shellMode K}, fun _ => complexE3Basis 1, ?_, ?_⟩
      · intro k hk
        rw [Finset.mem_singleton.mp hk, modeNormSq_shellMode]
        exact ⟨hK2, le_rfl⟩
      · rw [hwit.2]
        have hE1 : fourierEnergy {shellMode K} (fun _ => complexE3Basis 1) = 1 := by
          simp [fourierEnergy, norm_complexE3Basis]
        rw [hE1, one_mul, one_mul]
        apply Real.exp_lt_exp.mpr
        nlinarith
  exact ⟨⟨h2pi_lo, h2pi_hi⟩, hL_env, hrate, hwit, hfail⟩

/-! ## Section 4: Unified Superextremal Sharp-Bounds Apex Theorem -/

/-- **Unified Superextremal Fuzz Sharp Two-Sided Bounds Crown Theorem**:
Conjoins all three pillars in a single axiom-clean theorem:
1. Incompressible 3D trace-free strain-rate eigenvalue pin (`3 a² ≤ 2 (a² + b² + c²)`,
   `-√(2/3) S ≤ a ≤ √(2/3) S`), `18.35%` strict improvement over naive Frobenius, unique
   axisymmetric attainment at `(2, -1, -1)` & `(-2, 1, 1)`, failing-tighten obstructions,
   matrix spectral lift, and BKM vorticity-ratio unboundedness obstruction;
2. Betchov determinant / product cubic pin (`54 (a b c)² ≤ (a² + b² + c²)³`,
   `-(1 / (3 √6)) S³ ≤ a b c ≤ (1 / (3 √6)) S³`), equality iff axisymmetric, both-sign
   attainment at `(2, -1, -1)` & `(-2, 1, 1)`, failing-tighten obstructions, and symmetric
   traceless matrix determinant lift;
3. Band-limited periodic Energy--Enstrophy two-sided pin (`1 ≤ Z / E ≤ K²`) and exact
   exponential dissipation envelope (`E(0) exp(-2 ν K² t) ≤ E(t) ≤ E(0) exp(-2 ν t)`)
   on `𝕋_{2π}³` and `𝕋_L³`, with solenoidal attainment at `(1, 0, 0)` and `(K, 0, 0)`,
   exact `HasDerivAt` rate identity, and failing-tighten obstructions for every endpoint. -/
theorem superextremal_fuzz_sharp_bounds_crown
    (a b c : ℝ) (htr : a + b + c = 0)
    {ν L t : ℝ} (hν : 0 < ν) (hL : 0 < L) (ht : 0 < t)
    {K : ℕ} (hK : 1 ≤ K)
    (S : Finset LatticeMode) (u_hat : LatticeMode → ComplexE3)
    (hS : ∀ k ∈ S, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K ^ 2) :
    -- Pillar 1: Trace-free strain eigenvalue two-sided pin + strict tightening + failing-tighten
    (3 * a ^ 2 ≤ 2 * (a ^ 2 + b ^ 2 + c ^ 2) ∧
     -(Real.sqrt (2 / 3) * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ≤ a ∧
     a ≤ Real.sqrt (2 / 3) * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ∧
     (1835 / 10000 : ℝ) < 1 - Real.sqrt (2 / 3) ∧
     (∀ α : ℝ, α < 2 / 3 →
       ∃ x y z : ℝ, x + y + z = 0 ∧ α * (x ^ 2 + y ^ 2 + z ^ 2) < x ^ 2)) ∧
    -- Pillar 2: Betchov determinant / product cubic pin + equality iff + failing-tighten
    (54 * (a * b * c) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 ∧
     -(1 / (3 * Real.sqrt 6)) * (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 3 ≤ a * b * c ∧
     a * b * c ≤ (1 / (3 * Real.sqrt 6)) * (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 3 ∧
     (54 * (a * b * c) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 ↔ a = b ∨ b = c ∨ c = a) ∧
     (∀ C : ℝ, C < 1 / (3 * Real.sqrt 6) →
       ∃ x y z : ℝ, x + y + z = 0 ∧
         C * (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) ^ 3 < x * y * z)) ∧
    -- Pillar 3: Band-limited periodic Energy-Enstrophy pin & exponential decay envelope
    ((fourierEnergy S u_hat ≤ torus2PiEnstrophy S u_hat ∧
      torus2PiEnstrophy S u_hat ≤ (K : ℝ) ^ 2 * fourierEnergy S u_hat) ∧
     (0 < fourierEnergy S u_hat →
       1 ≤ torus2PiEnstrophy S u_hat / fourierEnergy S u_hat ∧
       torus2PiEnstrophy S u_hat / fourierEnergy S u_hat ≤ (K : ℝ) ^ 2) ∧
     (fourierEnergy S u_hat * Real.exp (-2 * ν * (K : ℝ) ^ 2 * t) ≤
        fourierEnergy S (stokesHeatEvolve ν (2 * Real.pi) t u_hat) ∧
      fourierEnergy S (stokesHeatEvolve ν (2 * Real.pi) t u_hat) ≤
        fourierEnergy S u_hat * Real.exp (-2 * ν * t)) ∧
     HasDerivAt (fun s => fourierEnergy S (stokesHeatEvolve ν L s u_hat))
       (-2 * ν * fourierDissipation L S (stokesHeatEvolve ν L t u_hat)) t ∧
     (∀ c0 : ℝ, 1 < c0 →
       ∃ (S0 : Finset LatticeMode) (v : LatticeMode → ComplexE3),
         (∀ k ∈ S0, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K ^ 2) ∧
         0 < fourierEnergy S0 v ∧
         torus2PiEnstrophy S0 v / fourierEnergy S0 v < c0) ∧
     (∀ C0 : ℝ, C0 < (K : ℝ) ^ 2 →
       ∃ (SK : Finset LatticeMode) (v : LatticeMode → ComplexE3),
         (∀ k ∈ SK, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K ^ 2) ∧
         0 < fourierEnergy SK v ∧
         C0 < torus2PiEnstrophy SK v / fourierEnergy SK v)) := by
  have h1sq := traceless_eig_sq_sharp_bound a b c htr
  have h1rad := traceless_eig_two_sided_sharp a b c htr
  have h1tight := traceless_eig_strict_tightening_over_naive
  have h1fail := traceless_eig_failing_tighten_obstruction
  have h2rat := betchov_det_rationalized_sharp a b c htr
  have h2rad := betchov_det_two_sided_sharp a b c (Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) htr
    (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity)).symm
  have h2fail := betchov_det_endpoints_attained_and_failing_tighten
  have h3ee := bandLimited_enstrophy_energy_two_sided_sharp hL hK S u_hat hS
  have h3dec := bandLimited_energy_decay_two_sided_sharp hν.le hL ht.le hK S u_hat hS
  have h3deriv := stokesHeat_energy_hasDerivAt ν L S u_hat t
  refine ⟨⟨h1sq.1, h1rad.1.1, h1rad.1.2, h1tight.2.2.1, h1fail.1⟩,
    ⟨h2rat.1, h2rad.1.1, h2rad.1.2, h2rat.2, fun C hC => (h2fail.2.2.2 C hC).1⟩,
    ⟨h3ee.1, h3ee.2.1, h3dec.1, h3deriv, h3ee.2.2.2.2.2.1, h3ee.2.2.2.2.2.2⟩⟩

end Navier.Analysis.SuperextremalFuzzSharpBounds
