import Navier.Analysis.BealeKatoMajda
import Navier.Analysis.ComplexLerayNorm
import Navier.Analysis.CriticalMildSeries
import Navier.Analysis.LerayProjection
import Navier.Analysis.PeriodicEnstrophyControl
import Navier.Analysis.PeriodicHeatKernelPoissonDuality
import Navier.Analysis.TorusHelicityTransport
import Navier.Analysis.VorticityStretchingDeWitt
import Navier.Scaling

/-!
# Unified 2D / 3D / 4D Navier--Stokes Criticality, Curl Algebra, and Millennium Spine

This file extends `Navier.Analysis.VorticityStretchingDeWitt`,
`Navier.Analysis.PeriodicEnstrophyControl`, and `Navier.Scaling` to establish a
unified algebraic, analytic, and dimensional criticality bridge linking 3D
incompressible Navier--Stokes to its 2D critical counterpart and to the 4D
Yang--Mills / General Relativity / Topological QEC / Differential Topology
thresholds:

1. **Navier--Stokes Criticality Ladder & Prodi--Serrin Scaling**:
   - `nsCriticalSobolev d = (d - 2) / 2` and `nsEnergySupercriticality d = d - 2`.
   - `ns_criticality_ladder`: `d = 2` is `L²`-critical (`s_c = 0`), `d = 3` is
     `L²`-supercritical (`s_c = 1 / 2`), `d = 4` is `Ḣ¹`-critical (`s_c = 1`),
     `s_c(d) = 0 ↔ d = 2`, and `3 ≤ d → 0 < s_c(d)`.
   - `prodi_serrin_symmetric_exponent`: for `p ≠ 0`, `2 / p + d / p = 1 ↔ p = d + 2`
     (`L⁴` in 2D, `L⁵` in 3D, `L⁶` in 4D), `prodi_serrin_energy_critical_iff_dim2`
     (`d / 2 = 1 ↔ d = 2`), and `prodi_serrin_3d_matches_scaling` bridging directly
     to `Navier.Scaling.CriticalLine` and `Navier.Scaling.mixedNormExponent`.

2. **Uniqueness of 3D Curl / Vorticity-Vector Rank & Beltrami--Helicity Operator**:
   - `two_form_eq_one_form_iff_dim3`: for `1 ≤ d`, `Nat.choose d 2 = d ↔ d = 3`.
   - Fourier curl symbol `curlMat k` (`k × ·`): skew-symmetry `curlMat_skew`,
     characteristic cubic `curlMat_cube` / `curlMat_cube_euclidSq`, Leray/Hodge
     longitudinal kernel `curlMat_mulVec_self_zero` (`k × k = 0`), and solenoidal
     complex-structure identity `curlMat_sq_on_perp` (`(C(k)/‖k‖)² = -I` on `k^⊥`,
     splitting divergence-free modes into `±i` helical Beltrami eigenmodes — the
     exact 3D counterpart of the 4D Lorentzian Hodge involution `⋆_L² = -I_6`).

3. **General `d`-Dimensional Traceless Stretching Optimal Bound `√((d - 1) / d)`
   (Two-Sided Certification + Explicit Witness) & 3D Stretching--Beltrami Dichotomy**:
   - `traceless_stretching_constant_sq`: for `0 < d`,
     `‖w wᵀ - (‖w‖₂² / d) I_d‖_F² = ((d - 1) / d) ‖w‖₂⁴`, specializing to `2 / 3`
     in 3D and `3 / 4` in 4D.
   - `traceless_stretching_sharp_abs_d`: for `0 < d` and every traceless `d × d`
     matrix `S`, `|⟨w, S w⟩| ≤ √((d - 1) / d) * ‖S‖_F * ‖w‖₂²`.
   - `extremalStrainD d = diag(d - 1, -1, ..., -1)` and `extremalVecD d = e₀`:
     explicit symmetric traceless attainment witness for every `d ≥ 2`
     (`traceless_stretching_sharp_attained_d`), certifying the matching lower bound
     (`traceless_stretching_optimal_constant_lower_d`) and pinning the exact
     optimal constant two-sided (`traceless_stretching_optimal_constant_d`).
   - `stretching_beltrami_dichotomy_3d`: directly combines
     `VorticityStretchingDeWitt.vortex_stretching_sharp_sq`,
     `VorticityStretchingDeWitt.vortex_stretching_sharp_attained`,
     `VorticityStretchingDeWitt.beltrami_constant_speed_stretching_zero`, and
     `VorticityStretchingDeWitt.twoD_incompressible_stretching_zero`.

4. **Sharp `√(2/3)` Periodic Unit-Cell Enstrophy Control & 2D Viscous Decay**:
   Bridging `VorticityStretchingDeWitt` directly into `PeriodicEnstrophyControl`
   on native periodic classical solutions `IsPeriodicClassicalSolution`:
   - `unitCellVortexStretching_sharp_le` and
     `unitCellEnstrophy_deriv_add_dissipation_sharp_le`: improves the unit-cell
     stretching bound from naive operator norm `2 G Z` to the sharp traceless
     strain bound `2 √(2 / 3) M Z`.
   - `unitCellVortexStretching_zero_of_twoD` and `unitCellEnstrophy_hasDerivAt_twoD`:
     for planar `z`-invariant periodic classical solutions, unit-cell vortex
     stretching vanishes identically and enstrophy obeys pure monotone viscous
     decay `Z'(t) = -ν Dω(t) ≤ 0`.

5. **Unified 2D / 3D / 4D Millennium & Physics Criticality Spine (`unified_dim234_criticality_spine`)**:
   Simultaneously certifies dimensional invariants across Navier--Stokes
   (`nsEnergySupercriticality d = d - 2`), Yang--Mills (`ymCouplingDim d = 4 - d`),
   General Relativity (`grCouplingDim d = 2 - d`, `nWeyl D`, `nGraviton D`),
   Topological QEC (`(∃ p, 1 ≤ p - 1 ∧ 1 ≤ d - p - 1) ↔ 4 ≤ d`), and Differential
   Topology (`whitneyCodim d = d - 4 = 0 ↔ d = 4`).

## Honest Boundary Documentation

The theorems in this file certify exact dimensional scaling, finite-dimensional
Fourier curl algebra, two-sided sharp pointwise and periodic unit-cell
vortex-stretching constants, 2D viscous enstrophy decay, and cross-domain
dimensional equivalences. They do **not** resolve the open Clay Millennium
PDE/QFT questions:
- **3D Navier--Stokes**: UV-supercritical (`s_c(3) = 1 / 2 > 0`, energy
  supercriticality gap `+1`); global smooth regularity for arbitrary finite-energy
  3D initial data (`Navier.Problem` / Fefferman problem A) remains open.
- **4D Yang--Mills**: classically marginal / scale-invariant (`[g²] = 4 - 4 = 0`)
  and UV-asymptotically free; non-perturbative IR confinement and the rigorous
  4D mass gap remain open.
- **4D General Relativity**: UV-non-renormalizable (`[G_N] = 2 - 4 = -2`) and
  the first spacetime dimension with propagating Weyl curvature (`nWeyl 4 = 10`)
  and graviton polarizations (`nGraviton 4 = 2`).

## Part II (consolidated 2026-12-10): Hodge–Helmholtz / Leray spectral splitting
and exact two-sided Stokes brackets on `𝕋_L³` (`namespace Navier.Analysis.HodgeLeraySpectralPhaseTransition`)

Merged 2→1 from the abandoned seat `NEON-NAVIER-HODGE-LERAY-2D3D-1209` (whose parent
lane died mid-verification): exact real/complex Hodge–Helmholtz / Leray orthogonal
energy splitting, the two-sided Poincaré / Stokes-Laplacian dissipation bracket
`λ₁(L) E ≤ D ≤ λ_max(L,K) E` with exact constant `λ₁(L) = 4π²/L²` and solenoidal
attainment witnesses at both shell endpoints, the two-sided Stokes heat-semigroup
decay bracket `exp(-2ν λ_max t) E(0) ≤ E(t) ≤ exp(-2ν λ₁ t) E(0)` with exact endpoint
attainment, the finite-box Stokes heat trace two-sidedly bracketed against
`PeriodicHeatKernelPoissonDuality.heatTrace3D`, and zero helicity of planar 2D
fields. The seat's two duplicated 2D enstrophy proofs were replaced by
predicate-API corollaries derived from the Part I sharp `√(2/3)` theorems, and its
unfinished, unproven
`unitCellEnstrophy_continuousOn` stub was dropped
(open work, see Part II honest boundary). Apex: `unified_spectral_dim234_crown`,
conjoining the two-sided spectral bracket system with the Part I unified
dimensional spine `unified_dim234_criticality_spine`.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators Matrix InnerProductSpace

namespace Navier.Analysis.UnifiedDimCriticalityBridge

open Navier
open Navier.Analysis.OfficialABEncoding
open Navier.Analysis.Vorticity
open Navier.Analysis.VorticityStretchingDeWitt
open Navier.Analysis.PeriodicEnstrophyControl

/-! ## Section 1: Navier--Stokes Criticality Ladder & Prodi--Serrin Scaling -/

/-- Scaling-critical homogeneous Sobolev regularity index `s_c(d) = (d - 2) / 2`
for the `d`-dimensional incompressible Navier--Stokes equations under the
parabolic rescaling `u_λ(t, x) = λ u(λ² t, λ x)`. -/
def nsCriticalSobolev (d : ℕ) : ℚ := ((d : ℚ) - 2) / 2

/-- Integer kinetic-energy supercriticality gap `d - 2 = 2 s_c(d)`. -/
def nsEnergySupercriticality (d : ℕ) : ℤ := (d : ℤ) - 2

/-- Exact rational relation between the critical Sobolev index and the integer
energy supercriticality gap: `s_c(d) = (d - 2) / 2`. -/
theorem nsCriticalSobolev_eq_half_supercriticality (d : ℕ) :
    nsCriticalSobolev d = (nsEnergySupercriticality d : ℚ) / 2 := by
  unfold nsCriticalSobolev nsEnergySupercriticality
  push_cast
  rfl

/-- Navier--Stokes criticality ladder across spatial dimensions:
- `d = 2`: `L²`-critical (`s_c = 0`),
- `d = 3`: `L²`-supercritical (`s_c = 1 / 2`),
- `d = 4`: `Ḣ¹`-critical (`s_c = 1`),
- `s_c(d) = 0` uniquely at `d = 2`,
- strictly supercritical (`0 < s_c(d)`) for every `d ≥ 3`. -/
theorem ns_criticality_ladder :
    nsCriticalSobolev 2 = 0 ∧
    nsCriticalSobolev 3 = 1 / 2 ∧
    nsCriticalSobolev 4 = 1 ∧
    (∀ d : ℕ, nsCriticalSobolev d = 0 ↔ d = 2) ∧
    (∀ d : ℕ, 3 ≤ d → 0 < nsCriticalSobolev d) := by
  refine ⟨by norm_num [nsCriticalSobolev],
    by norm_num [nsCriticalSobolev],
    by norm_num [nsCriticalSobolev], ?_, ?_⟩
  · intro d
    constructor
    · intro h
      have hq : (d : ℚ) = 2 := by
        unfold nsCriticalSobolev at h
        linarith
      exact_mod_cast hq
    · rintro rfl
      norm_num [nsCriticalSobolev]
  · intro d hd
    have hq : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    unfold nsCriticalSobolev
    linarith

/-- Symmetric Prodi--Serrin scaling exponent: for `p ≠ 0`, the spacetime `L^p_t L^p_x`
norm satisfies the Ladyzhenskaya--Prodi--Serrin criticality relation
`2 / p + d / p = 1` if and only if `p = d + 2` (`L⁴` in 2D, `L⁵` in 3D, `L⁶` in 4D). -/
theorem prodi_serrin_symmetric_exponent (d : ℕ) (p : ℚ) (hp : p ≠ 0) :
    (2 : ℚ) / p + (d : ℚ) / p = 1 ↔ p = (d : ℚ) + 2 := by
  rw [← add_div, div_eq_one_iff_eq hp]
  constructor <;> intro h <;> linarith

/-- Explicit symmetric Prodi--Serrin critical exponents in dimensions 2, 3, and 4:
`L⁴` in 2D, `L⁵` in 3D, and `L⁶` in 4D. -/
theorem prodi_serrin_symmetric_234 :
    (2 : ℚ) / 4 + (2 : ℚ) / 4 = 1 ∧
    (2 : ℚ) / 5 + (3 : ℚ) / 5 = 1 ∧
    (2 : ℚ) / 6 + (4 : ℚ) / 6 = 1 := by
  norm_num

/-- The Leray--Hopf kinetic energy space `L^∞_t L²_x` (`q = ∞, p = 2`) satisfies
the Prodi--Serrin criticality condition `d / 2 = 1` if and only if `d = 2`. -/
theorem prodi_serrin_energy_critical_iff_dim2 (d : ℕ) :
    (d : ℚ) / 2 = 1 ↔ d = 2 := by
  constructor
  · intro h
    have hq : (d : ℚ) = 2 := by linarith
    exact_mod_cast hq
  · rintro rfl
    norm_num

/-- Direct bridge to `Navier.Scaling`: in `d = 3`, the symmetric Prodi--Serrin
exponent `p = 3 + 2 = 5` is the unique diagonal point on `Navier.Scaling.CriticalLine`
and annihilates `Navier.Scaling.mixedNormExponent`. -/
theorem prodi_serrin_3d_matches_scaling :
    (∀ p : ℝ, p ≠ 0 → (Navier.Scaling.CriticalLine p p ↔ p = 5)) ∧
    Navier.Scaling.CriticalLine 5 5 ∧
    Navier.Scaling.mixedNormExponent 5 5 = 0 := by
  refine ⟨?_, by norm_num [Navier.Scaling.CriticalLine],
    by norm_num [Navier.Scaling.mixedNormExponent]⟩
  intro p hp
  unfold Navier.Scaling.CriticalLine
  rw [← add_div, div_eq_one_iff_eq hp]
  constructor <;> intro h <;> linarith

/-! ## Section 2: Uniqueness of 3D Curl / Vorticity-Vector Rank & Beltrami--Helicity Operator -/

/-- For spatial dimension `1 ≤ d`, the vorticity 2-form bundle `Λ²(ℝ^d)` has the
same rank `Nat.choose d 2` as the velocity 1-form bundle `Λ¹(ℝ^d)` (so curl maps
vectors to vectors and Beltrami alignment `ω = λ u` is well-typed) if and only
if `d = 3`. -/
theorem two_form_eq_one_form_iff_dim3 (d : ℕ) (hd : 1 ≤ d) :
    Nat.choose d 2 = d ↔ d = 3 := by
  rw [Nat.choose_two_right]
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · interval_cases d <;> norm_num at h
    · have h4 : 4 ≤ d := hgt
      have hmul : 3 * d ≤ d * (d - 1) := by
        calc
          3 * d = d * 3 := Nat.mul_comm 3 d
          _ ≤ d * (d - 1) := Nat.mul_le_mul_left d (by omega)
      have hdiv : (3 * d) / 2 ≤ d * (d - 1) / 2 := Nat.div_le_div_right hmul
      omega
  · rintro rfl
    decide

/-- The 3D Fourier curl symbol matrix `C(k)` acting as the cross product
`C(k) v = k × v` (the real skew-symmetric factor of `i k × v`). -/
def curlMat (k : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, -k 2, k 1],
    ![k 2, 0, -k 0],
    ![-k 1, k 0, 0]]

/-- Action of `curlMat k` coincides with the 3D cross product `k ⨯₃ v`. -/
theorem curlMat_mulVec_eq_cross (k v : Fin 3 → ℝ) :
    (curlMat k).mulVec v = k ⨯₃ v := by
  ext i
  fin_cases i <;>
    simp [curlMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;>
    ring

/-- The 3D Fourier curl symbol matrix is skew-symmetric: `C(k)ᵀ = -C(k)`. -/
theorem curlMat_skew (k : Fin 3 → ℝ) : (curlMat k)ᵀ = -(curlMat k) := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp [curlMat]

/-- Exact divergence-free Leray / Hodge longitudinal kernel condition:
`C(k) k = k × k = 0`. -/
theorem curlMat_mulVec_self_zero (k : Fin 3 → ℝ) :
    curlMat k *ᵥ k = 0 := by
  ext i
  fin_cases i <;>
    simp [curlMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The image of `curlMat k` is automatically divergence-free (orthogonal to `k`):
`k · (C(k) v) = 0`. -/
theorem curlMat_dot_self_zero (k v : Fin 3 → ℝ) :
    dotProduct k ((curlMat k).mulVec v) = 0 := by
  simp [curlMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Exact vector triple product (BAC--CAB) identity for the squared curl symbol:
`C(k)(C(k) v) = (k · v) k - (k · k) v`. -/
theorem curlMat_sq_mulVec (k v : Fin 3 → ℝ) :
    (curlMat k).mulVec ((curlMat k).mulVec v) =
      (dotProduct k v) • k - (dotProduct k k) • v := by
  ext i
  fin_cases i <;>
    simp [curlMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- On incompressible (solenoidal) Fourier modes `k · v = 0`, the squared 3D curl
symbol satisfies `C(k)² v = -‖k‖² v`. Thus on `k^⊥`, the normalized helicity
operator `C(k) / ‖k‖` squares to `-I`, splitting incompressible modes into `±i`
helical Beltrami modes (exact 3D counterpart of 4D Lorentzian Hodge `⋆_L² = -I_6`). -/
theorem curlMat_sq_on_perp (k v : Fin 3 → ℝ) (hperp : dotProduct k v = 0) :
    (curlMat k).mulVec ((curlMat k).mulVec v) = -(dotProduct k k) • v := by
  rw [curlMat_sq_mulVec, hperp, zero_smul, zero_sub, ← neg_smul]

/-- Exact Cayley--Hamilton cubic identity for the 3D Fourier curl symbol:
`C(k)³ = -‖k‖² C(k)`, fixing its spectrum to `{0, +i‖k‖, -i‖k‖}`. -/
theorem curlMat_cube (k : Fin 3 → ℝ) :
    curlMat k * curlMat k * curlMat k =
      -(k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) • curlMat k := by
  ext i j
  have hcol :
      (curlMat k * curlMat k * curlMat k).mulVec (Pi.single j 1) =
        (-(k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) • curlMat k).mulVec (Pi.single j 1) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      curlMat_sq_on_perp k _ (curlMat_dot_self_zero k _), ← Matrix.smul_mulVec]
    simp only [dotProduct, Fin.sum_univ_three, pow_two, sq]
  have hi := congrFun hcol i
  simpa only [Matrix.col_apply, Matrix.mulVec_single_one] using hi

/-- Equivalent form of `curlMat_cube` written in terms of `VorticityStretchingDeWitt.euclidSq`. -/
theorem curlMat_cube_euclidSq (k : Space) :
    curlMat k * curlMat k * curlMat k = -(euclidSq k) • curlMat k := by
  rw [curlMat_cube k, euclidSq_eq_sum_sq, Fin.sum_univ_three]

/-! ## Section 3: General `d`-Dimensional Traceless Stretching Optimal Bound `√((d - 1) / d)` -/

/-- General `d`-dimensional squared Euclidean norm `‖w‖₂² = ∑ i, (w i)²`. -/
def euclidSqD {d : ℕ} (w : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (w i) ^ 2

/-- General `d`-dimensional squared Frobenius norm `‖A‖_F² = ∑ i j, (A i j)²`. -/
def frobSqD {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2

/-- General `d`-dimensional Frobenius inner product `∑ i j, A i j * B i j`. -/
def frobInnerD {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * B i j

/-- General `d`-dimensional traceless rank-1 outer projection
`P_w = w wᵀ - (‖w‖₂² / d) I_d`. -/
def tracelessOuterD {d : ℕ} (w : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => w i * w j - if i = j then euclidSqD w / (d : ℝ) else 0

theorem euclidSqD_nonneg {d : ℕ} (w : Fin d → ℝ) : 0 ≤ euclidSqD w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobSqD_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobSqD A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem euclidSqD_three_eq (w : Space) : euclidSqD w = euclidSq w :=
  (euclidSq_eq_sum_sq w).symm

theorem frobSqD_three_eq (A : Matrix (Fin 3) (Fin 3) ℝ) : frobSqD A = frobSq A := rfl

theorem tracelessOuterD_three_eq (w : Space) : tracelessOuterD w = tracelessOuter w := by
  ext i j
  simp [tracelessOuterD, tracelessOuter, euclidSqD_three_eq]

/-- `tracelessOuterD w` is strictly traceless in every dimension `d > 0`. -/
theorem trace_tracelessOuterD (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ) :
    Matrix.trace (tracelessOuterD w) = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  simp only [Matrix.trace, Matrix.diag_apply, tracelessOuterD, Matrix.of_apply,
    ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hsq : (∑ i : Fin d, w i * w i) = euclidSqD w := by
    simp only [euclidSqD, sq]
  rw [hsq]
  field_simp [hd0]
  ring

/-- Exact `d`-dimensional squared Frobenius norm of the traceless rank-1 outer
projection `P_w = w wᵀ - (‖w‖₂² / d) I_d`:
`‖P_w‖_F² = ((d - 1) / d) ‖w‖₂⁴`. -/
theorem traceless_stretching_constant_sq (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ) :
    frobSqD (tracelessOuterD w) = ((d : ℝ) - 1) / (d : ℝ) * (euclidSqD w) ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  set c : ℝ := euclidSqD w / (d : ℝ)
  have hpoint : ∀ i j : Fin d,
      (tracelessOuterD w i j) ^ 2 =
        (w i) ^ 2 * (w j) ^ 2 -
        (if i = j then 2 * (w i) ^ 2 * c else 0) +
        (if i = j then c ^ 2 else 0) := by
    intro i j
    simp only [tracelessOuterD, Matrix.of_apply]
    split_ifs with h
    · subst h; ring
    · ring
  have hsum :
      frobSqD (tracelessOuterD w) =
        (∑ i : Fin d, ∑ j : Fin d, (w i) ^ 2 * (w j) ^ 2) -
        (∑ i : Fin d, ∑ j : Fin d, if i = j then 2 * (w i) ^ 2 * c else 0) +
        (∑ i : Fin d, ∑ j : Fin d, if i = j then c ^ 2 else 0) := by
    unfold frobSqD
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, (w i) ^ 2 * (w j) ^ 2) = (euclidSqD w) ^ 2 := by
    simp only [euclidSqD, sq, ← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : (∑ i : Fin d, ∑ j : Fin d, if i = j then 2 * (w i) ^ 2 * c else 0) =
      2 * euclidSqD w * c := by
    have hinner : ∀ i : Fin d,
        (∑ j : Fin d, if i = j then 2 * (w i) ^ 2 * c else 0) = 2 * (w i) ^ 2 * c := by
      intro i
      simp
    simp_rw [hinner]
    calc
      ∑ i : Fin d, 2 * (w i) ^ 2 * c = ∑ i : Fin d, (w i) ^ 2 * (2 * c) := by
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ = (∑ i : Fin d, (w i) ^ 2) * (2 * c) := (Finset.sum_mul _ _ _).symm
      _ = 2 * euclidSqD w * c := by unfold euclidSqD; ring
  have h3 : (∑ i : Fin d, ∑ j : Fin d, if i = j then c ^ 2 else 0) = (d : ℝ) * c ^ 2 := by
    have hinner : ∀ i : Fin d,
        (∑ j : Fin d, if i = j then c ^ 2 else 0) = c ^ 2 := by
      intro i
      simp
    simp_rw [hinner]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, h1, h2, h3]
  dsimp only [c]
  field_simp [hd0]
  ring

/-- For every traceless `d × d` real matrix `S`, Frobenius pairing against
`tracelessOuterD w` recovers the quadratic form `⟨w, S w⟩`. -/
theorem frobInnerD_tracelessOuterD (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → ℝ) (htr : Matrix.trace S = 0) :
    frobInnerD S (tracelessOuterD w) = w ⬝ᵥ S.mulVec w := by
  have hpoint : ∀ i j : Fin d,
      S i j * tracelessOuterD w i j =
        S i j * (w i * w j) - if i = j then S i j * (euclidSqD w / (d : ℝ)) else 0 := by
    intro i j
    simp only [tracelessOuterD, Matrix.of_apply]
    split_ifs <;> ring
  have hsum :
      frobInnerD S (tracelessOuterD w) =
        (∑ i : Fin d, ∑ j : Fin d, S i j * (w i * w j)) -
        (∑ i : Fin d, ∑ j : Fin d, if i = j then S i j * (euclidSqD w / (d : ℝ)) else 0) := by
    unfold frobInnerD
    simp_rw [hpoint, Finset.sum_sub_distrib]
  have hdiag :
      (∑ i : Fin d, ∑ j : Fin d, if i = j then S i j * (euclidSqD w / (d : ℝ)) else 0) = 0 := by
    have hinner : ∀ i : Fin d,
        (∑ j : Fin d, if i = j then S i j * (euclidSqD w / (d : ℝ)) else 0) =
          S i i * (euclidSqD w / (d : ℝ)) := by
      intro i; simp
    simp_rw [hinner]
    rw [← Finset.sum_mul]
    have htr' : (∑ i : Fin d, S i i) = 0 := by
      simpa [Matrix.trace, Matrix.diag_apply] using htr
    rw [htr', zero_mul]
  have hquad :
      (∑ i : Fin d, ∑ j : Fin d, S i j * (w i * w j)) = w ⬝ᵥ S.mulVec w := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum, hdiag, sub_zero, hquad]

/-- General `d`-dimensional sharp traceless quadratic-form bound (squared form):
`(⟨w, S w⟩)² ≤ ((d - 1) / d) ‖S‖_F² ‖w‖₂⁴` for every traceless `S`. -/
theorem traceless_stretching_sharp_sq_d (d : ℕ) (hd : 0 < d)
    (S : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) (htr : Matrix.trace S = 0) :
    (w ⬝ᵥ S.mulVec w) ^ 2 ≤
      ((d : ℝ) - 1) / (d : ℝ) * frobSqD S * (euclidSqD w) ^ 2 := by
  rw [← frobInnerD_tracelessOuterD d S w htr]
  have hcs : (frobInnerD S (tracelessOuterD w)) ^ 2 ≤
      frobSqD S * frobSqD (tracelessOuterD w) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p => S p.1 p.2) (fun p => tracelessOuterD w p.1 p.2)
    simpa only [frobInnerD, frobSqD, Fintype.sum_prod_type] using h
  calc
    (frobInnerD S (tracelessOuterD w)) ^ 2
        ≤ frobSqD S * frobSqD (tracelessOuterD w) := hcs
    _ = frobSqD S * (((d : ℝ) - 1) / (d : ℝ) * (euclidSqD w) ^ 2) := by
      rw [traceless_stretching_constant_sq d hd w]
    _ = ((d : ℝ) - 1) / (d : ℝ) * frobSqD S * (euclidSqD w) ^ 2 := by ring

/-- General `d`-dimensional sharp traceless quadratic-form bound (`√((d - 1) / d)` form):
`|⟨w, S w⟩| ≤ √((d - 1) / d) * ‖S‖_F * ‖w‖₂²` for every `d ≥ 1` and traceless `S`. -/
theorem traceless_stretching_sharp_abs_d (d : ℕ) (hd : 0 < d)
    (S : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) (htr : Matrix.trace S = 0) :
    |w ⬝ᵥ S.mulVec w| ≤
      Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) * Real.sqrt (frobSqD S) * euclidSqD w := by
  have hS : 0 ≤ frobSqD S := frobSqD_nonneg S
  have hw : 0 ≤ euclidSqD w := euclidSqD_nonneg w
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc_nonneg : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) := by
    apply div_nonneg <;> linarith
  have hrhs :
      0 ≤ Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) * Real.sqrt (frobSqD S) * euclidSqD w := by
    positivity
  rw [← Real.sqrt_sq_eq_abs]
  calc
    Real.sqrt ((w ⬝ᵥ S.mulVec w) ^ 2)
        ≤ Real.sqrt (((d : ℝ) - 1) / (d : ℝ) * frobSqD S * (euclidSqD w) ^ 2) :=
      Real.sqrt_le_sqrt (traceless_stretching_sharp_sq_d d hd S w htr)
    _ = Real.sqrt
          ((Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) * Real.sqrt (frobSqD S) * euclidSqD w) ^ 2) := by
      congr 1
      rw [mul_pow, mul_pow, Real.sq_sqrt hc_nonneg, Real.sq_sqrt hS]
    _ = Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) * Real.sqrt (frobSqD S) * euclidSqD w :=
      Real.sqrt_sq hrhs

/-- Explicit `d`-dimensional axisymmetric extremal traceless symmetric strain witness
`S_d = diag(d - 1, -1, ..., -1)`. For `d = 3` this is `diag(2, -1, -1) = extremalStrain`. -/
def extremalStrainD (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i : Fin d => if i.val = 0 then (d : ℝ) - 1 else -1

/-- Explicit `d`-dimensional extremal unit vector `e₀ = (1, 0, ..., 0)`. -/
def extremalVecD (d : ℕ) : Fin d → ℝ :=
  fun i : Fin d => if i.val = 0 then 1 else 0

theorem extremalStrainD_transpose (d : ℕ) :
    (extremalStrainD d)ᵀ = extremalStrainD d := by
  ext i j
  rw [Matrix.transpose_apply]
  unfold extremalStrainD
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem trace_extremalStrainD (d : ℕ) (hd : 0 < d) :
    Matrix.trace (extremalStrainD d) = 0 := by
  let i0 : Fin d := ⟨0, hd⟩
  have hsum :
      Matrix.trace (extremalStrainD d) =
        ∑ i : Fin d, if i = i0 then (d : ℝ) - 1 else -1 := by
    simp only [Matrix.trace, Matrix.diag_apply, extremalStrainD, Matrix.diagonal_apply_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : (i.val = 0) ↔ (i = i0) := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; simp [h, i0]
    simp [hiff]
  rw [hsum, Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_singleton,
    Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [hcast]
  ring

theorem euclidSqD_extremalVecD (d : ℕ) (hd : 0 < d) :
    euclidSqD (extremalVecD d) = 1 := by
  let i0 : Fin d := ⟨0, hd⟩
  unfold euclidSqD extremalVecD
  have hsum :
      (∑ i : Fin d, (if i.val = 0 then (1 : ℝ) else 0) ^ 2) =
        ∑ i : Fin d, if i = i0 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i = i0
    · subst h; simp [i0]
    · have hval : i.val ≠ 0 := fun hv => h (Fin.ext hv)
      simp [h, hval]
  rw [hsum]
  simp

theorem frobSqD_extremalStrainD (d : ℕ) (hd : 0 < d) :
    frobSqD (extremalStrainD d) = ((d : ℝ) - 1) * (d : ℝ) := by
  let i0 : Fin d := ⟨0, hd⟩
  unfold frobSqD extremalStrainD
  have hinner : ∀ i : Fin d,
      (∑ j : Fin d, (Matrix.diagonal (fun k : Fin d =>
          if k.val = 0 then (d : ℝ) - 1 else -1) i j) ^ 2) =
        if i = i0 then ((d : ℝ) - 1) ^ 2 else 1 := by
    intro i
    have hdiag :
        (∑ j : Fin d, (Matrix.diagonal (fun k : Fin d =>
            if k.val = 0 then (d : ℝ) - 1 else -1) i j) ^ 2) =
          (if i.val = 0 then (d : ℝ) - 1 else -1) ^ 2 := by
      have hsingle : ∀ j : Fin d,
          (Matrix.diagonal (fun k : Fin d =>
              if k.val = 0 then (d : ℝ) - 1 else -1) i j) ^ 2 =
            if i = j then (if i.val = 0 then (d : ℝ) - 1 else -1) ^ 2 else 0 := by
        intro j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      simp_rw [hsingle]
      simp
    rw [hdiag]
    by_cases h : i = i0
    · subst h; simp [i0]
    · have hval : i.val ≠ 0 := fun hv => h (Fin.ext hv)
      simp [h, hval]
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_singleton,
    Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [hcast]
  ring

theorem extremal_stretching_val_d (d : ℕ) (hd : 0 < d) :
    extremalVecD d ⬝ᵥ (extremalStrainD d).mulVec (extremalVecD d) = (d : ℝ) - 1 := by
  let i0 : Fin d := ⟨0, hd⟩
  have hmul : (extremalStrainD d).mulVec (extremalVecD d) =
      fun i : Fin d => if i = i0 then (d : ℝ) - 1 else 0 := by
    ext i
    simp only [extremalStrainD, Matrix.mulVec_diagonal, extremalVecD]
    by_cases h : i = i0
    · subst h; simp [i0]
    · have hval : i.val ≠ 0 := fun hv => h (Fin.ext hv)
      simp [h, hval]
  rw [hmul]
  unfold dotProduct extremalVecD
  have hsum :
      (∑ i : Fin d, (if i.val = 0 then (1 : ℝ) else 0) *
          (if i = i0 then (d : ℝ) - 1 else 0)) =
        ∑ i : Fin d, if i = i0 then (d : ℝ) - 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i = i0
    · subst h; simp [i0]
    · have hval : i.val ≠ 0 := fun hv => h (Fin.ext hv)
      simp [h, hval]
  rw [hsum]
  simp

/-- Explicit attainment of the general `d`-dimensional traceless symmetric stretching
bound `√((d - 1) / d)` for every `d ≥ 2`: `extremalStrainD d = diag(d - 1, -1, ..., -1)`
and `extremalVecD d = e₀` are symmetric, traceless, strictly nonzero, and attain exact
equality in both squared and absolute-value (`√((d - 1) / d)`) forms. -/
theorem traceless_stretching_sharp_attained_d (d : ℕ) (hd : 2 ≤ d) :
    (extremalStrainD d)ᵀ = extremalStrainD d ∧
    Matrix.trace (extremalStrainD d) = 0 ∧
    0 < frobSqD (extremalStrainD d) ∧
    0 < euclidSqD (extremalVecD d) ∧
    0 < extremalVecD d ⬝ᵥ (extremalStrainD d).mulVec (extremalVecD d) ∧
    (extremalVecD d ⬝ᵥ (extremalStrainD d).mulVec (extremalVecD d)) ^ 2 =
      ((d : ℝ) - 1) / (d : ℝ) * frobSqD (extremalStrainD d) *
        (euclidSqD (extremalVecD d)) ^ 2 ∧
    |extremalVecD d ⬝ᵥ (extremalStrainD d).mulVec (extremalVecD d)| =
      Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) * Real.sqrt (frobSqD (extremalStrainD d)) *
        euclidSqD (extremalVecD d) := by
  have hd0 : 0 < d := by omega
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have htr := trace_extremalStrainD d hd0
  have heuc := euclidSqD_extremalVecD d hd0
  have hfrob := frobSqD_extremalStrainD d hd0
  have hval := extremal_stretching_val_d d hd0
  have hsq_eq :
      (extremalVecD d ⬝ᵥ (extremalStrainD d).mulVec (extremalVecD d)) ^ 2 =
        ((d : ℝ) - 1) / (d : ℝ) * frobSqD (extremalStrainD d) *
          (euclidSqD (extremalVecD d)) ^ 2 := by
    rw [hval, hfrob, heuc]
    field_simp [hd_ne]
  have habs_eq :
      |extremalVecD d ⬝ᵥ (extremalStrainD d).mulVec (extremalVecD d)| =
        Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) * Real.sqrt (frobSqD (extremalStrainD d)) *
          euclidSqD (extremalVecD d) := by
    have hc_nn : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) := div_nonneg (by linarith) (by linarith)
    have hf_nn : 0 ≤ frobSqD (extremalStrainD d) := frobSqD_nonneg _
    have hrhs_nn :
        0 ≤ Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) *
          Real.sqrt (frobSqD (extremalStrainD d)) * euclidSqD (extremalVecD d) := by
      rw [heuc]; positivity
    rw [← Real.sqrt_sq_eq_abs, hsq_eq]
    calc
      Real.sqrt (((d : ℝ) - 1) / (d : ℝ) * frobSqD (extremalStrainD d) *
          (euclidSqD (extremalVecD d)) ^ 2)
          = Real.sqrt ((Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) *
              Real.sqrt (frobSqD (extremalStrainD d)) * euclidSqD (extremalVecD d)) ^ 2) := by
        congr 1
        rw [mul_pow, mul_pow, Real.sq_sqrt hc_nn, Real.sq_sqrt hf_nn]
      _ = Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) *
            Real.sqrt (frobSqD (extremalStrainD d)) * euclidSqD (extremalVecD d) :=
        Real.sqrt_sq hrhs_nn
  refine ⟨extremalStrainD_transpose d, htr, ?_, ?_, ?_, hsq_eq, habs_eq⟩
  · rw [hfrob]; nlinarith
  · rw [heuc]; norm_num
  · rw [hval]; linarith

/-- Matching lower bound (tightness) for the optimal `d`-dimensional traceless
symmetric stretching constant: any constant `C` valid for all symmetric traceless
`d × d` matrices and vectors satisfies `√((d - 1) / d) ≤ C`. -/
theorem traceless_stretching_optimal_constant_lower_d (d : ℕ) (hd : 2 ≤ d) (C : ℝ)
    (hC : ∀ (S : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ),
      Sᵀ = S → Matrix.trace S = 0 →
      |w ⬝ᵥ S.mulVec w| ≤ C * Real.sqrt (frobSqD S) * euclidSqD w) :
    Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) ≤ C := by
  obtain ⟨hsym, htr, hfrob_pos, heuc_pos, _, _, habs_eq⟩ :=
    traceless_stretching_sharp_attained_d d hd
  have hbound := hC (extremalStrainD d) (extremalVecD d) hsym htr
  rw [habs_eq] at hbound
  have hden_pos : 0 < Real.sqrt (frobSqD (extremalStrainD d)) * euclidSqD (extremalVecD d) :=
    mul_pos (Real.sqrt_pos.mpr hfrob_pos) heuc_pos
  have hmul :
      Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) *
          (Real.sqrt (frobSqD (extremalStrainD d)) * euclidSqD (extremalVecD d)) ≤
        C * (Real.sqrt (frobSqD (extremalStrainD d)) * euclidSqD (extremalVecD d)) := by
    linarith
  exact le_of_mul_le_mul_right hmul hden_pos

/-- Two-sided certification pinning the exact optimal traceless symmetric stretching
constant `C_opt(d) = √((d - 1) / d)` for every dimension `d ≥ 2`:
1. **Upper bound**: every traceless `d × d` matrix satisfies the `√((d - 1) / d)` bound.
2. **Lower bound (tightness)**: every valid constant `C` on symmetric traceless
   matrices satisfies `√((d - 1) / d) ≤ C`.
3. **Explicit attainment witness**: `(extremalStrainD d, extremalVecD d)` attains
   exact equality.
4. **Strict improvement over naive Frobenius Cauchy--Schwarz**: `√((d - 1) / d) < 1`. -/
theorem traceless_stretching_optimal_constant_d (d : ℕ) (hd : 2 ≤ d) :
    (∀ (S : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ),
      Matrix.trace S = 0 →
      |w ⬝ᵥ S.mulVec w| ≤
        Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) * Real.sqrt (frobSqD S) * euclidSqD w) ∧
    (∀ C : ℝ,
      (∀ (S : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ),
        Sᵀ = S → Matrix.trace S = 0 →
        |w ⬝ᵥ S.mulVec w| ≤ C * Real.sqrt (frobSqD S) * euclidSqD w) →
      Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) ≤ C) ∧
    ((extremalStrainD d)ᵀ = extremalStrainD d ∧
      Matrix.trace (extremalStrainD d) = 0 ∧
      |extremalVecD d ⬝ᵥ (extremalStrainD d).mulVec (extremalVecD d)| =
        Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) * Real.sqrt (frobSqD (extremalStrainD d)) *
          euclidSqD (extremalVecD d)) ∧
    Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) < 1 := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  obtain ⟨hsym, htr, _, _, _, _, habs_eq⟩ := traceless_stretching_sharp_attained_d d hd
  refine ⟨traceless_stretching_sharp_abs_d d hd0,
    traceless_stretching_optimal_constant_lower_d d hd,
    ⟨hsym, htr, habs_eq⟩, ?_⟩
  have hlt1 : ((d : ℝ) - 1) / (d : ℝ) < 1 := by
    rw [div_lt_one hd_pos]
    linarith
  have hc_nn : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) := div_nonneg (by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith) hd_pos.le
  calc
    Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) < Real.sqrt 1 := Real.sqrt_lt_sqrt hc_nn hlt1
    _ = 1 := Real.sqrt_one

/-- Exact specialization of `traceless_stretching_constant_sq` to `d = 3`:
constant `2 / 3` (matching `VorticityStretchingDeWitt.frobSq_tracelessOuter`). -/
theorem traceless_stretching_constant_sq_3d (w : Fin 3 → ℝ) :
    frobSqD (tracelessOuterD w) = (2 / 3 : ℝ) * (euclidSqD w) ^ 2 := by
  have h := traceless_stretching_constant_sq 3 (by decide) w
  norm_num at h ⊢
  exact h

/-- Exact specialization of `traceless_stretching_constant_sq` to `d = 4`:
constant `3 / 4`. -/
theorem traceless_stretching_constant_sq_4d (w : Fin 4 → ℝ) :
    frobSqD (tracelessOuterD w) = (3 / 4 : ℝ) * (euclidSqD w) ^ 2 := by
  have h := traceless_stretching_constant_sq 4 (by decide) w
  norm_num at h ⊢
  exact h

/-- Unified 3D vortex-stretching vs. Beltrami / 2D dichotomy, bridging directly
to `Navier.Analysis.VorticityStretchingDeWitt`:
1. Every traceless 3D strain obeys the sharp `(2 / 3)` stretching bound
   (`vortex_stretching_sharp_sq`).
2. Generic traceless 3D strain attains the exact sharp constant `√(2 / 3)` with
   strictly positive stretching (`vortex_stretching_sharp_attained`).
3. Constant-speed 3D Beltrami eigenflows (`ω = λ u`, the 3D single-chirality
   analog of 4D self-dual Yang--Mills instantons `F = ±⋆_4 F`) have identically
   zero pointwise vortex stretching (`beltrami_constant_speed_stretching_zero`).
4. 2D planar incompressible flows have scalar vorticity (`C(2, 2) = 1`),
   critical `L²` energy (`s_c(2) = 0`), and identically zero vortex stretching
   (`twoD_incompressible_stretching_zero`). -/
theorem stretching_beltrami_dichotomy_3d :
    (∀ (S : Matrix (Fin 3) (Fin 3) ℝ) (ω : Space), Matrix.trace S = 0 →
      (ω ⬝ᵥ S.mulVec ω) ^ 2 ≤ (2 / 3 : ℝ) * frobSq S * (euclidSq ω) ^ 2) ∧
    (extremalStrainᵀ = extremalStrain ∧
      Matrix.trace extremalStrain = 0 ∧
      0 < extremalVorticity ⬝ᵥ extremalStrain.mulVec extremalVorticity ∧
      (extremalVorticity ⬝ᵥ extremalStrain.mulVec extremalVorticity) ^ 2 =
        (2 / 3 : ℝ) * frobSq extremalStrain * (euclidSq extremalVorticity) ^ 2) ∧
    (∀ (u : VelocityField) (x : Space) (lam c : ℝ),
      DifferentiableAt ℝ u x →
      staticCurl u x = lam • u x →
      (∀ y : Space, euclidSq (u y) = c) →
      staticCurl u x ⬝ᵥ fderiv ℝ u x (staticCurl u x) = 0) ∧
    (Nat.choose 2 2 = 1 ∧
      nsCriticalSobolev 2 = 0 ∧
      ∀ (u : VelocityField) (x : Space),
        (∀ y : Space, u y 2 = 0) →
        (∀ (y : Space) (s : ℝ), u (y + s • basisVector 2) = u y) →
        staticDivergence u x = 0 →
        staticCurl u x ⬝ᵥ fderiv ℝ u x (staticCurl u x) = 0) := by
  obtain ⟨hsym, htr, hval, hatt⟩ := vortex_stretching_sharp_attained
  refine ⟨vortex_stretching_sharp_sq,
    ⟨hsym, htr, by linarith, hatt⟩,
    beltrami_constant_speed_stretching_zero,
    ⟨by decide, by norm_num [nsCriticalSobolev], ?_⟩⟩
  intro u x hu3 hz hdiv
  exact (twoD_incompressible_stretching_zero u x hu3 hz hdiv).2.2.2.2.2

/-! ## Section 4: Sharp `√(2/3)` Periodic Unit-Cell Enstrophy Control & 2D Viscous Decay -/

private theorem inner_euclidean_eq_dot_toNative
    (a b : Navier.Analysis.EuclideanPDETransport.ESpace) :
    ⟪a, b⟫_ℝ =
      Navier.Analysis.EuclideanPDETransport.toNative a ⬝ᵥ
        Navier.Analysis.EuclideanPDETransport.toNative b := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Navier.Analysis.EuclideanPDETransport.toNative_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem norm_sq_euclidean_eq_officialNorm_sq
    (a : Navier.Analysis.EuclideanPDETransport.ESpace) :
    ‖a‖ ^ 2 = officialEuclideanNorm (Navier.Analysis.EuclideanPDETransport.toNative a) ^ 2 := by
  rw [← euclidSq_eq_officialEuclideanNorm_sq, euclidSq, ← inner_euclidean_eq_dot_toNative,
    real_inner_self_eq_norm_sq]

private theorem pointwise_euclidean_stretching_eq_native
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {t : ℝ} (ht : 0 ≤ t) (x : Navier.Analysis.EuclideanPDETransport.ESpace) :
    ⟪euclideanVorticity u (t, x),
        Navier.Construction.ProblemStatement.spatialDerivative
          (Navier.Analysis.EuclideanPDETransport.euclideanVelocity u) t x
          (euclideanVorticity u (t, x))⟫_ℝ =
      vorticity u t (Navier.Analysis.EuclideanPDETransport.toNative x) ⬝ᵥ
        spatialDerivative u t (Navier.Analysis.EuclideanPDETransport.toNative x)
          (vorticity u t (Navier.Analysis.EuclideanPDETransport.toNative x)) := by
  let eu := Navier.Analysis.EuclideanPDETransport.euclideanVelocity u
  have heuSmooth := Navier.Analysis.EuclideanPDETransport.euclideanVelocity_smoothOnNonnegativeTime
    hsol.velocity_smooth
  have hsu := Navier.Analysis.EuclideanPDETransport.eFutureSpatialSlice_contDiff heuSmooth ht
  have hd := Navier.Analysis.EuclideanPDETransport.spatialDerivative_nativeVelocity eu
    (hsu.differentiable (by simp) x)
  rw [Navier.Analysis.EuclideanPDETransport.nativeVelocity_euclideanVelocity] at hd
  rw [inner_euclidean_eq_dot_toNative]
  have hw : Navier.Analysis.EuclideanPDETransport.toNative (euclideanVorticity u (t, x)) =
      vorticity u t (Navier.Analysis.EuclideanPDETransport.toNative x) := by
    simp [euclideanVorticity, Navier.Analysis.EuclideanPDETransport.euclideanVelocity]
  have hderiv :
      Navier.Analysis.EuclideanPDETransport.toNative
          (Navier.Construction.ProblemStatement.spatialDerivative eu t x
            (euclideanVorticity u (t, x))) =
        spatialDerivative u t (Navier.Analysis.EuclideanPDETransport.toNative x)
          (vorticity u t (Navier.Analysis.EuclideanPDETransport.toNative x)) := by
    rw [hd]
    rfl
  rw [hw, hderiv]

/-- Sharp `√(2/3)` periodic unit-cell vortex-stretching bound extending
`PeriodicEnstrophyControl.unitCellVortexStretching_le` via
`VorticityStretchingDeWitt.evolution_enstrophy_production_sharp_bound`:
a uniform bound `‖S(t, x)‖_F ≤ M` on the symmetric strain Frobenius norm over the
unit cell controls exact stretching production by `2 √(2 / 3) M Z(t)`. -/
theorem unitCellVortexStretching_sharp_le
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {t M : ℝ} (ht : 0 ≤ t)
    (hstrain : ∀ y ∈ Navier.Construction.PeriodicIntegration.cube,
      Real.sqrt (frobSq (strainAt (u t)
        (Navier.Analysis.EuclideanPDETransport.toNative
          (Navier.Construction.PeriodicIntegration.toSpace y)))) ≤ M) :
    unitCellVortexStretching u t ≤
      2 * Real.sqrt (2 / 3) * M * unitCellEnstrophy u t := by
  let ew : Navier.Construction.ProblemStatement.VelocityField := euclideanVorticity u
  let eu : Navier.Construction.ProblemStatement.VelocityField :=
    Navier.Analysis.EuclideanPDETransport.euclideanVelocity u
  have hewSmooth := Navier.Analysis.EuclideanPDETransport.euclideanVelocity_smoothOnNonnegativeTime
    (vorticity_smoothOnNonnegativeTime hsol)
  have heuSmooth := Navier.Analysis.EuclideanPDETransport.euclideanVelocity_smoothOnNonnegativeTime
    hsol.velocity_smooth
  have hsw := Navier.Analysis.EuclideanPDETransport.eFutureSpatialSlice_contDiff hewSmooth ht
  have hsu := Navier.Analysis.EuclideanPDETransport.eFutureSpatialSlice_contDiff heuSmooth ht
  have hleft := (hsw.inner ℝ ((hsu.fderiv_right (by simp)).clm_apply hsw)).continuous
  have hright : Continuous (fun x => (Real.sqrt (2 / 3) * M) * ‖ew (t, x)‖ ^ 2) :=
    continuous_const.mul (hsw.norm_sq ℝ).continuous
  have hint :
      Navier.Construction.PeriodicIntegration.cubeIntegral (fun x =>
        ⟪ew (t, x), Navier.Construction.ProblemStatement.spatialDerivative eu t x
          (ew (t, x))⟫_ℝ) ≤
      Navier.Construction.PeriodicIntegration.cubeIntegral (fun x =>
        (Real.sqrt (2 / 3) * M) * ‖ew (t, x)‖ ^ 2) := by
    apply Navier.Construction.PeriodicIntegration.cubeIntegral_mono_on_cube hleft hright
    intro y hy
    let x := Navier.Construction.PeriodicIntegration.toSpace y
    have hpt := pointwise_euclidean_stretching_eq_native hsol ht x
    have hsharp := evolution_enstrophy_production_sharp_bound u t
      (Navier.Analysis.EuclideanPDETransport.toNative x)
      (hsol.incompressible t ht (Navier.Analysis.EuclideanPDETransport.toNative x))
    have hnorm : ‖ew (t, x)‖ ^ 2 =
        officialEuclideanNorm
          (vorticity u t (Navier.Analysis.EuclideanPDETransport.toNative x)) ^ 2 := by
      have hn := norm_sq_euclidean_eq_officialNorm_sq (ew (t, x))
      have hw : Navier.Analysis.EuclideanPDETransport.toNative (ew (t, x)) =
          vorticity u t (Navier.Analysis.EuclideanPDETransport.toNative x) := by
        simp [ew, euclideanVorticity, Navier.Analysis.EuclideanPDETransport.euclideanVelocity]
      rw [hw] at hn
      exact hn
    have hle_M := hstrain y hy
    have hnn_sqrt : 0 ≤ Real.sqrt (2 / 3) := Real.sqrt_nonneg _
    have hnn_norm : 0 ≤ officialEuclideanNorm
        (vorticity u t (Navier.Analysis.EuclideanPDETransport.toNative x)) ^ 2 := sq_nonneg _
    calc
      ⟪ew (t, x), Navier.Construction.ProblemStatement.spatialDerivative eu t x (ew (t, x))⟫_ℝ
          = vorticity u t (Navier.Analysis.EuclideanPDETransport.toNative x) ⬝ᵥ
              spatialDerivative u t (Navier.Analysis.EuclideanPDETransport.toNative x)
                (vorticity u t (Navier.Analysis.EuclideanPDETransport.toNative x)) := hpt
      _ ≤ |vorticity u t (Navier.Analysis.EuclideanPDETransport.toNative x) ⬝ᵥ
            spatialDerivative u t (Navier.Analysis.EuclideanPDETransport.toNative x)
              (vorticity u t (Navier.Analysis.EuclideanPDETransport.toNative x))| := le_abs_self _
      _ ≤ Real.sqrt (2 / 3) *
            Real.sqrt (frobSq (strainAt (u t) (Navier.Analysis.EuclideanPDETransport.toNative x))) *
            officialEuclideanNorm
              (vorticity u t (Navier.Analysis.EuclideanPDETransport.toNative x)) ^ 2 := hsharp
      _ ≤ Real.sqrt (2 / 3) * M *
            officialEuclideanNorm
              (vorticity u t (Navier.Analysis.EuclideanPDETransport.toNative x)) ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle_M hnn_sqrt) hnn_norm
      _ = (Real.sqrt (2 / 3) * M) * ‖ew (t, x)‖ ^ 2 := by rw [hnorm]
  rw [Navier.Construction.PeriodicIntegration.cubeIntegral_const_mul] at hint
  unfold unitCellVortexStretching unitCellEnstrophy
  have henergy : Navier.Construction.PeriodicUniqueness.energy ew 0 t =
      Navier.Construction.PeriodicIntegration.cubeIntegral (fun x => ‖ew (t, x)‖ ^ 2) := by
    simp [Navier.Construction.PeriodicUniqueness.energy]
  change Navier.Construction.PeriodicIntegration.cubeIntegral (fun x =>
      ⟪ew (t, x), Navier.Construction.ProblemStatement.spatialDerivative eu t x (ew (t, x))⟫_ℝ) ≤
    2 * Real.sqrt (2 / 3) * M * ((1 / 2 : ℝ) *
      Navier.Construction.PeriodicUniqueness.energy ew 0 t)
  rw [henergy]
  nlinarith

/-- Sharp `√(2/3)` periodic unit-cell enstrophy differential inequality extending
`PeriodicEnstrophyControl.unitCellEnstrophy_deriv_add_dissipation_le`. -/
theorem unitCellEnstrophy_deriv_add_dissipation_sharp_le
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {t M : ℝ} (ht : 0 < t)
    (hstrain : ∀ y ∈ Navier.Construction.PeriodicIntegration.cube,
      Real.sqrt (frobSq (strainAt (u t)
        (Navier.Analysis.EuclideanPDETransport.toNative
          (Navier.Construction.PeriodicIntegration.toSpace y)))) ≤ M) :
    deriv (unitCellEnstrophy u) t + ν * unitCellVorticityDissipation u t ≤
      2 * Real.sqrt (2 / 3) * M * unitCellEnstrophy u t := by
  rw [(unitCellEnstrophy_hasDerivAt hsol ht).deriv]
  have hs := unitCellVortexStretching_sharp_le hsol ht.le hstrain
  linarith

/-- For any planar (`u₃ ≡ 0`), `z`-invariant periodic classical solution, exact
unit-cell vortex stretching vanishes identically at time `t ≥ 0`. -/
theorem unitCellVortexStretching_zero_of_twoD
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {t : ℝ} (ht : 0 ≤ t)
    (hu3 : ∀ y : Space, u t y 2 = 0)
    (hz : ∀ (y : Space) (s : ℝ), u t (y + s • basisVector 2) = u t y) :
    unitCellVortexStretching u t = 0 := by
  unfold unitCellVortexStretching
  have hfun :
      (fun x : Navier.Analysis.EuclideanPDETransport.ESpace =>
        ⟪euclideanVorticity u (t, x),
          Navier.Construction.ProblemStatement.spatialDerivative
            (Navier.Analysis.EuclideanPDETransport.euclideanVelocity u) t x
            (euclideanVorticity u (t, x))⟫_ℝ) = fun _ => (0 : ℝ) := by
    funext x
    rw [pointwise_euclidean_stretching_eq_native hsol ht x]
    exact (twoD_incompressible_stretching_zero (u t)
      (Navier.Analysis.EuclideanPDETransport.toNative x) hu3 hz
      (hsol.incompressible t ht (Navier.Analysis.EuclideanPDETransport.toNative x))).2.2.2.2.2
  rw [hfun]
  unfold Navier.Construction.PeriodicIntegration.cubeIntegral
  exact MeasureTheory.integral_zero _ _

/-- In 2D (planar, `z`-invariant) periodic classical Navier--Stokes flow, unit-cell
enstrophy has exact derivative `-ν Dω(t)` with zero stretching, yielding monotone
viscous enstrophy decay `Z'(t) ≤ 0` for `ν ≥ 0`. -/
theorem unitCellEnstrophy_hasDerivAt_twoD
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {t : ℝ} (ht : 0 < t)
    (hu3 : ∀ y : Space, u t y 2 = 0)
    (hz : ∀ (y : Space) (s : ℝ), u t (y + s • basisVector 2) = u t y) :
    HasDerivAt (unitCellEnstrophy u) (-ν * unitCellVorticityDissipation u t) t ∧
    (0 ≤ ν → deriv (unitCellEnstrophy u) t ≤ 0) := by
  have hd := unitCellEnstrophy_hasDerivAt hsol ht
  rw [unitCellVortexStretching_zero_of_twoD hsol ht.le hu3 hz] at hd
  have hder : HasDerivAt (unitCellEnstrophy u) (-ν * unitCellVorticityDissipation u t) t := by
    simpa [zero_sub, neg_mul] using hd
  refine ⟨hder, fun hν => ?_⟩
  rw [hder.deriv]
  have hdiss := unitCellVorticityDissipation_nonneg u t
  nlinarith

/-! ## Section 5: Unified 2D / 3D / 4D Millennium & Physics Criticality Spine -/

/-- Mass dimension of the squared Yang--Mills coupling `[g²] = 4 - d` in `d`
spacetime dimensions: super-renormalizable for `d < 4`, classically marginal
(scale-invariant) uniquely at `d = 4`. -/
def ymCouplingDim (d : ℕ) : ℤ := 4 - (d : ℤ)

/-- Mass dimension of Newton's gravitational constant `[G_N] = 2 - d` in `d`
spacetime dimensions: marginal at `d = 2`, UV-non-renormalizable (`[G_N] < 0`)
for `d ≥ 3` (`[G_N] = -2` in `d = 4`). -/
def grCouplingDim (d : ℕ) : ℤ := 2 - (d : ℤ)

/-- Independent algebraic components of the Weyl curvature tensor in `D`
spacetime dimensions: `D (D + 1) (D + 2) (D - 3) / 12`.
Vanishes identically for `D ≤ 3` and equals `10` in `D = 4`. -/
def nWeyl (D : ℕ) : ℕ := D * (D + 1) * (D + 2) * (D - 3) / 12

/-- Propagating massless graviton helicity degrees of freedom in `D` spacetime
dimensions: `D (D - 3) / 2`. Vanishes for `D ≤ 3` and equals `2` in `D = 4`. -/
def nGraviton (D : ℕ) : ℕ := D * (D - 3) / 2

/-- Whitney trick transverse codimension `d - 4` for 2-disks in a `d`-manifold:
vanishes uniquely at `d = 4` (the unique dimension carrying exotic `ℝ^4`
smooth structures). -/
def whitneyCodim (d : ℕ) : ℤ := (d : ℤ) - 4

/-- Topological QEC self-correcting membrane threshold: a `d`-dimensional homological
code admits a `(p, d - p)` pair of logical operators both of dimension at least 2
(no string-like 1D logical operators, i.e., `1 ≤ p - 1` and `1 ≤ d - p - 1`) if
and only if `4 ≤ d`. -/
theorem topological_qec_membrane_iff_dim_ge4 (d : ℕ) :
    (∃ p : ℕ, 1 ≤ p - 1 ∧ 1 ≤ d - p - 1) ↔ 4 ≤ d := by
  constructor
  · rintro ⟨p, hp1, hp2⟩
    omega
  · intro hd
    exact ⟨2, by omega, by omega⟩

/-- The Weyl curvature tensor has nonzero independent components (`0 < nWeyl D`)
if and only if spacetime dimension satisfies `4 ≤ D`. -/
theorem nWeyl_pos_iff_dim_ge4 (D : ℕ) : 0 < nWeyl D ↔ 4 ≤ D := by
  unfold nWeyl
  constructor
  · intro h
    by_contra hlt
    have hsub : D - 3 = 0 := by omega
    rw [hsub, mul_zero, Nat.zero_div] at h
    exact Nat.lt_irrefl 0 h
  · intro hD
    have hmul : 4 * 5 * 6 * 1 ≤ D * (D + 1) * (D + 2) * (D - 3) :=
      Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul hD (by omega)) (by omega))
        (by omega)
    omega

/-- Propagating massless graviton degrees of freedom exist (`0 < nGraviton D`)
if and only if spacetime dimension satisfies `4 ≤ D`. -/
theorem nGraviton_pos_iff_dim_ge4 (D : ℕ) : 0 < nGraviton D ↔ 4 ≤ D := by
  unfold nGraviton
  constructor
  · intro h
    by_contra hlt
    have hsub : D - 3 = 0 := by omega
    rw [hsub, mul_zero, Nat.zero_div] at h
    exact Nat.lt_irrefl 0 h
  · intro hD
    have hmul : 4 * 1 ≤ D * (D - 3) := Nat.mul_le_mul hD (by omega)
    omega

/-- Unified 2D / 3D / 4D Millennium and physics criticality spine certifying
simultaneously:
- exact sign duality `nsEnergySupercriticality d + grCouplingDim d = 0` and
  `nsEnergySupercriticality d + ymCouplingDim d = 2`;
- Navier--Stokes criticality threshold (`nsEnergySupercriticality d = 0 ↔ d = 2`);
- Yang--Mills classical marginality threshold (`ymCouplingDim d = 0 ↔ d = 4`);
- General Relativity coupling criticality (`grCouplingDim d = 0 ↔ d = 2`) and
  propagating Weyl/graviton onset (`0 < nWeyl d ↔ 4 ≤ d`, `0 < nGraviton d ↔ 4 ≤ d`,
  with `nWeyl 4 = 10` and `nGraviton 4 = 2`, vanishing in `d = 2, 3`);
- Topological QEC membrane threshold (`(∃ p, 1 ≤ p - 1 ∧ 1 ≤ d - p - 1) ↔ 4 ≤ d`);
- Differential-topology Whitney codimension threshold (`whitneyCodim d = 0 ↔ d = 4`). -/
theorem unified_dim234_criticality_spine :
    (∀ d : ℕ, nsEnergySupercriticality d + grCouplingDim d = 0) ∧
    (∀ d : ℕ, nsEnergySupercriticality d + ymCouplingDim d = 2) ∧
    (∀ d : ℕ, nsEnergySupercriticality d = 0 ↔ d = 2) ∧
    (∀ d : ℕ, ymCouplingDim d = 0 ↔ d = 4) ∧
    (∀ d : ℕ, grCouplingDim d = 0 ↔ d = 2) ∧
    (∀ d : ℕ, whitneyCodim d = 0 ↔ d = 4) ∧
    (∀ d : ℕ, (∃ p : ℕ, 1 ≤ p - 1 ∧ 1 ≤ d - p - 1) ↔ 4 ≤ d) ∧
    (∀ D : ℕ, 0 < nWeyl D ↔ 4 ≤ D) ∧
    (∀ D : ℕ, 0 < nGraviton D ↔ 4 ≤ D) ∧
    (nsEnergySupercriticality 2 = 0 ∧ ymCouplingDim 2 = 2 ∧ grCouplingDim 2 = 0 ∧
      nWeyl 2 = 0 ∧ nGraviton 2 = 0) ∧
    (nsEnergySupercriticality 3 = 1 ∧ ymCouplingDim 3 = 1 ∧ grCouplingDim 3 = -1 ∧
      nWeyl 3 = 0 ∧ nGraviton 3 = 0) ∧
    (nsEnergySupercriticality 4 = 2 ∧ ymCouplingDim 4 = 0 ∧ grCouplingDim 4 = -2 ∧
      nWeyl 4 = 10 ∧ nGraviton 4 = 2 ∧ whitneyCodim 4 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    topological_qec_membrane_iff_dim_ge4,
    nWeyl_pos_iff_dim_ge4,
    nGraviton_pos_iff_dim_ge4,
    by decide, by decide, by decide⟩
  · intro d; unfold nsEnergySupercriticality grCouplingDim; omega
  · intro d; unfold nsEnergySupercriticality ymCouplingDim; omega
  · intro d; unfold nsEnergySupercriticality; omega
  · intro d; unfold ymCouplingDim; omega
  · intro d; unfold grCouplingDim; omega
  · intro d; unfold whitneyCodim; omega

/-! ## Section 6: Crown Theorem -/

/-- Crown theorem conjoining:
1. Navier--Stokes criticality ladder, Prodi--Serrin scaling, and `Navier.Scaling` 3D bridge;
2. Uniqueness of 3D curl rank (`C(d, 2) = d ↔ d = 3`) and Fourier curl/Beltrami algebra;
3. Two-sided certification of the optimal `d`-dimensional traceless symmetric stretching
   constant `√((d - 1) / d)` with explicit attainment witness and lower-bound tightness,
   specializing to `2 / 3` in 3D and `3 / 4` in 4D, plus the 3D stretching--Beltrami--2D
   dichotomy from `Navier.Analysis.VorticityStretchingDeWitt`;
4. Sharp `√(2 / 3)` periodic unit-cell enstrophy production bound and 2D monotone viscous
   enstrophy decay extending `Navier.Analysis.PeriodicEnstrophyControl`;
5. Unified NS / YM / GR / QEC / Exotic-`ℝ⁴` dimensional criticality spine. -/
theorem unified_ns_dim_criticality_crown :
    -- (1) Navier--Stokes criticality ladder & Prodi--Serrin scaling
    (nsCriticalSobolev 2 = 0 ∧
      nsCriticalSobolev 3 = 1 / 2 ∧
      nsCriticalSobolev 4 = 1 ∧
      (∀ d : ℕ, nsCriticalSobolev d = 0 ↔ d = 2) ∧
      (∀ d : ℕ, 3 ≤ d → 0 < nsCriticalSobolev d)) ∧
    (∀ (d : ℕ) (p : ℚ), p ≠ 0 → ((2 : ℚ) / p + (d : ℚ) / p = 1 ↔ p = (d : ℚ) + 2)) ∧
    (∀ d : ℕ, (d : ℚ) / 2 = 1 ↔ d = 2) ∧
    ((∀ p : ℝ, p ≠ 0 → (Navier.Scaling.CriticalLine p p ↔ p = 5)) ∧
      Navier.Scaling.CriticalLine 5 5 ∧
      Navier.Scaling.mixedNormExponent 5 5 = 0) ∧
    -- (2) Uniqueness of 3D curl rank & Fourier curl/Beltrami operator algebra
    (∀ d : ℕ, 1 ≤ d → (Nat.choose d 2 = d ↔ d = 3)) ∧
    (∀ k : Fin 3 → ℝ, (curlMat k)ᵀ = -(curlMat k)) ∧
    (∀ k : Fin 3 → ℝ,
      curlMat k * curlMat k * curlMat k = -(k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) • curlMat k) ∧
    (∀ k : Fin 3 → ℝ, curlMat k *ᵥ k = 0) ∧
    (∀ (k v : Fin 3 → ℝ), dotProduct k v = 0 →
      (curlMat k).mulVec ((curlMat k).mulVec v) = -(dotProduct k k) • v) ∧
    -- (3) Two-sided general d-dim √((d - 1)/d) stretching bound + witness & 3D dichotomy
    (∀ (d : ℕ), 2 ≤ d →
      (∀ (S : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ),
        Matrix.trace S = 0 →
        |w ⬝ᵥ S.mulVec w| ≤
          Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) * Real.sqrt (frobSqD S) * euclidSqD w) ∧
      (∀ C : ℝ,
        (∀ (S : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ),
          Sᵀ = S → Matrix.trace S = 0 →
          |w ⬝ᵥ S.mulVec w| ≤ C * Real.sqrt (frobSqD S) * euclidSqD w) →
        Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) ≤ C) ∧
      ((extremalStrainD d)ᵀ = extremalStrainD d ∧
        Matrix.trace (extremalStrainD d) = 0 ∧
        |extremalVecD d ⬝ᵥ (extremalStrainD d).mulVec (extremalVecD d)| =
          Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) * Real.sqrt (frobSqD (extremalStrainD d)) *
            euclidSqD (extremalVecD d)) ∧
      Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) < 1) ∧
    (∀ w : Fin 3 → ℝ, frobSqD (tracelessOuterD w) = (2 / 3 : ℝ) * (euclidSqD w) ^ 2) ∧
    (∀ w : Fin 4 → ℝ, frobSqD (tracelessOuterD w) = (3 / 4 : ℝ) * (euclidSqD w) ^ 2) ∧
    ((∀ (S : Matrix (Fin 3) (Fin 3) ℝ) (ω : Space), Matrix.trace S = 0 →
        (ω ⬝ᵥ S.mulVec ω) ^ 2 ≤ (2 / 3 : ℝ) * frobSq S * (euclidSq ω) ^ 2) ∧
      (extremalStrainᵀ = extremalStrain ∧
        Matrix.trace extremalStrain = 0 ∧
        0 < extremalVorticity ⬝ᵥ extremalStrain.mulVec extremalVorticity ∧
        (extremalVorticity ⬝ᵥ extremalStrain.mulVec extremalVorticity) ^ 2 =
          (2 / 3 : ℝ) * frobSq extremalStrain * (euclidSq extremalVorticity) ^ 2) ∧
      (∀ (u : VelocityField) (x : Space) (lam c : ℝ),
        DifferentiableAt ℝ u x →
        staticCurl u x = lam • u x →
        (∀ y : Space, euclidSq (u y) = c) →
        staticCurl u x ⬝ᵥ fderiv ℝ u x (staticCurl u x) = 0) ∧
      (Nat.choose 2 2 = 1 ∧
        nsCriticalSobolev 2 = 0 ∧
        ∀ (u : VelocityField) (x : Space),
          (∀ y : Space, u y 2 = 0) →
          (∀ (y : Space) (s : ℝ), u (y + s • basisVector 2) = u y) →
          staticDivergence u x = 0 →
          staticCurl u x ⬝ᵥ fderiv ℝ u x (staticCurl u x) = 0)) ∧
    -- (4) Periodic unit-cell sharp √(2/3) bound & 2D viscous enstrophy decay
    (∀ {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
        (_ : IsPeriodicClassicalSolution ν zeroForce u₀ u p) {t M : ℝ},
        0 < t →
        (∀ y ∈ Navier.Construction.PeriodicIntegration.cube,
          Real.sqrt (frobSq (strainAt (u t)
            (Navier.Analysis.EuclideanPDETransport.toNative
              (Navier.Construction.PeriodicIntegration.toSpace y)))) ≤ M) →
        deriv (unitCellEnstrophy u) t + ν * unitCellVorticityDissipation u t ≤
          2 * Real.sqrt (2 / 3) * M * unitCellEnstrophy u t) ∧
    (∀ {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
        (_ : IsPeriodicClassicalSolution ν zeroForce u₀ u p) {t : ℝ},
        0 < t →
        (∀ y : Space, u t y 2 = 0) →
        (∀ (y : Space) (s : ℝ), u t (y + s • basisVector 2) = u t y) →
        HasDerivAt (unitCellEnstrophy u) (-ν * unitCellVorticityDissipation u t) t ∧
          (0 ≤ ν → deriv (unitCellEnstrophy u) t ≤ 0)) ∧
    -- (5) Unified 2D / 3D / 4D Millennium & physics criticality spine
    ((∀ d : ℕ, nsEnergySupercriticality d + grCouplingDim d = 0) ∧
      (∀ d : ℕ, nsEnergySupercriticality d + ymCouplingDim d = 2) ∧
      (∀ d : ℕ, nsEnergySupercriticality d = 0 ↔ d = 2) ∧
      (∀ d : ℕ, ymCouplingDim d = 0 ↔ d = 4) ∧
      (∀ d : ℕ, grCouplingDim d = 0 ↔ d = 2) ∧
      (∀ d : ℕ, whitneyCodim d = 0 ↔ d = 4) ∧
      (∀ d : ℕ, (∃ p : ℕ, 1 ≤ p - 1 ∧ 1 ≤ d - p - 1) ↔ 4 ≤ d) ∧
      (∀ D : ℕ, 0 < nWeyl D ↔ 4 ≤ D) ∧
      (∀ D : ℕ, 0 < nGraviton D ↔ 4 ≤ D) ∧
      (nsEnergySupercriticality 2 = 0 ∧ ymCouplingDim 2 = 2 ∧ grCouplingDim 2 = 0 ∧
        nWeyl 2 = 0 ∧ nGraviton 2 = 0) ∧
      (nsEnergySupercriticality 3 = 1 ∧ ymCouplingDim 3 = 1 ∧ grCouplingDim 3 = -1 ∧
        nWeyl 3 = 0 ∧ nGraviton 3 = 0) ∧
      (nsEnergySupercriticality 4 = 2 ∧ ymCouplingDim 4 = 0 ∧ grCouplingDim 4 = -2 ∧
        nWeyl 4 = 10 ∧ nGraviton 4 = 2 ∧ whitneyCodim 4 = 0)) :=
  ⟨ns_criticality_ladder,
   prodi_serrin_symmetric_exponent,
   prodi_serrin_energy_critical_iff_dim2,
   prodi_serrin_3d_matches_scaling,
   two_form_eq_one_form_iff_dim3,
   curlMat_skew,
   curlMat_cube,
   curlMat_mulVec_self_zero,
   curlMat_sq_on_perp,
   traceless_stretching_optimal_constant_d,
   traceless_stretching_constant_sq_3d,
   traceless_stretching_constant_sq_4d,
   stretching_beltrami_dichotomy_3d,
   fun {_ _ _ _} hsol {_ _} ht hstrain =>
     unitCellEnstrophy_deriv_add_dissipation_sharp_le hsol ht hstrain,
   fun {_ _ _ _} hsol {_} ht hu3 hz =>
     unitCellEnstrophy_hasDerivAt_twoD hsol ht hu3 hz,
   unified_dim234_criticality_spine⟩

end Navier.Analysis.UnifiedDimCriticalityBridge

/-! ## Part II — Hodge–Helmholtz / Leray Spectral Splitting and Exact Two-Sided
## Stokes Brackets on `𝕋_L³` (consolidated 2026-12-10)

Consolidated from the abandoned lane seat `NEON-NAVIER-HODGE-LERAY-2D3D-1209`
(formerly proposed as module `Navier.Analysis.HodgeLeraySpectralPhaseTransition`)
into this single module per the 2→1 consolidation partition: the seat's two
duplicated 2D enstrophy proofs were replaced by corollaries derived from the
Part I sharp `√(2/3)` theorems, and its unfinished, unproven two-goal
`unitCellEnstrophy_continuousOn` stub was dropped rather than landed.

Content:
- Exact real/complex Hodge–Helmholtz / Leray orthogonal decomposition with
  Pythagorean energy splitting (`hodge_leray_decomposition_real/_complex`).
- Finite Fourier-mode energy splitting with two-sided Leray bracket
  `0 ≤ E(P u) ≤ E(u)` and exact attainment of BOTH endpoints
  (`fourierHodge_energy_splitting`, `fourierLeray_bracket_both_endpoints_attained`).
- Two-sided Poincaré / Stokes-Laplacian dissipation bracket with exact pinned
  constants `λ₁(L) = 4π²/L²` and `λ_max(L,K) = (4π²/L²)·K`, witnessed by solenoidal
  modes at the fundamental shell `|k| = 1` and top shell `|k|² = K`
  (`fourier_poincare_stokes_two_sided_bracket`, `fourier_poincare_stokes_endpoints_attained`).
- Two-sided linear Stokes heat-semigroup decay bracket
  `exp(-2ν λ_max t) E(0) ≤ E(t) ≤ exp(-2ν λ₁ t) E(0)` with exact endpoint
  attainment (`stokesHeat_energy_two_sided_bracket`, `stokesHeat_decay_endpoints_attained`).
- Factorization of each 3D Stokes heat weight into the 1D heat-trace summands of
  `PeriodicHeatKernelPoissonDuality`, and the two-sided Weyl-dual bound
  `1 < Σ_{|k|≤N} exp(-ν λ_k t) < heatTrace3D ν t L`
  (`stokesHeatWeight_eq_prod1D`, `finite_stokesHeatTrace_two_sided_heatTrace3D`).
- 2D planar fields carry zero helicity (`twoD_helicity_zero`), and the Part I
  2D enstrophy laws restated on the `IsTwoDimensionalEvolution` predicate API
  (`twoD_unitCellVortexStretching_zero`, `twoD_unitCellEnstrophy_hasDerivAt`).
- `unified_spectral_dim234_crown`: the consolidation apex conjoining the
  two-sided spectral bracket system with the Part I unified dimensional spine.

Honest boundary: these are the exact finite-mode algebraic/spectral bracket
identities on lattice shells; the full continuum enstrophy-continuity leg and
the Taylor–Green / ABC stationary-inhabitant constructions originally scoping
this seat are NOT part of this module and remain open work. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Navier.Analysis.HodgeLeraySpectralPhaseTransition

open Navier
open Navier.Analysis.OfficialABEncoding
open Navier.Analysis.LerayProjection
open Navier.Analysis.ComplexLerayProjection
open Navier.Analysis.ComplexLerayNorm
open Navier.Analysis.CriticalMildSeries
open Navier.Analysis.PeriodicHeatKernelPoissonDuality
open Navier.Analysis.PeriodicQuotientBridge
open Navier.Analysis.TorusHelicityTransport
open Navier.Analysis.Vorticity
open Navier.Analysis.VorticityStretchingDeWitt
open Navier.Analysis.PeriodicEnstrophyControl

/-! ## Section 1: Hodge–Helmholtz / Leray Orthogonal Splitting & Spectral Brackets -/

/-- Longitudinal (gradient / pressure) component complementary to the real
Euclidean Leray projection: `Q_q v = v - P_q v = (⟨q, v⟩ / ‖q‖²) q`. -/
def euclideanGradientPart (q v : E3) : E3 :=
  v - euclideanLeray q v

/-- Longitudinal (gradient / pressure) component complementary to the complex
Euclidean Leray projection: `Q_q v = v - P_q v`. -/
def complexGradientPart (q : Space) (v : ComplexE3) : ComplexE3 :=
  v - complexEuclideanLeray q v

theorem euclideanGradientPart_eq_smul (q v : E3) :
    euclideanGradientPart q v = (inner ℝ q v / ‖q‖ ^ 2) • q := by
  unfold euclideanGradientPart
  rw [euclideanLeray_formula]
  abel

theorem euclideanGradientPart_mem_span (q v : E3) :
    euclideanGradientPart q v ∈ ℝ ∙ q := by
  rw [euclideanGradientPart_eq_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self q)

/-- **Exact real Hodge–Helmholtz / Leray orthogonal decomposition and Pythagorean
energy splitting**: `v = P_q v + Q_q v`, `⟨P_q v, Q_q v⟩ = 0`, `⟨q, P_q v⟩ = 0`,
and `‖v‖² = ‖P_q v‖² + ‖Q_q v‖²`. -/
theorem hodge_leray_decomposition_real (q v : E3) :
    v = euclideanLeray q v + euclideanGradientPart q v ∧
    inner ℝ (euclideanLeray q v) (euclideanGradientPart q v) = 0 ∧
    inner ℝ q (euclideanLeray q v) = 0 ∧
    ‖v‖ ^ 2 = ‖euclideanLeray q v‖ ^ 2 + ‖euclideanGradientPart q v‖ ^ 2 := by
  have hsum : v = euclideanLeray q v + euclideanGradientPart q v := by
    unfold euclideanGradientPart; abel
  have hdiv : inner ℝ q (euclideanLeray q v) = 0 := inner_euclideanLeray q v
  have horth : inner ℝ (euclideanLeray q v) (euclideanGradientPart q v) = 0 := by
    have h2 : inner ℝ (euclideanLeray q v) q = 0 := by
      rw [real_inner_comm]
      exact hdiv
    rw [euclideanGradientPart_eq_smul, real_inner_smul_right, h2, mul_zero]
  have hpyth : ‖v‖ ^ 2 = ‖euclideanLeray q v‖ ^ 2 + ‖euclideanGradientPart q v‖ ^ 2 := by
    conv_lhs => rw [hsum]
    rw [norm_add_sq_real, horth]
    ring
  exact ⟨hsum, horth, hdiv, hpyth⟩

theorem complexGradientPart_mem_span (q : Space) (v : ComplexE3) :
    complexGradientPart q v ∈ ℂ ∙ complexFrequency q := by
  have hsub : complexEuclideanLeray q v =
      v - ((ℂ ∙ complexFrequency q).starProjection) v := by
    unfold complexEuclideanLeray complexFrequencyPlane
    exact Submodule.starProjection_orthogonal_val _
  have h2 : complexGradientPart q v = ((ℂ ∙ complexFrequency q).starProjection) v := by
    unfold complexGradientPart
    rw [hsub]
    abel
  rw [h2]
  exact Submodule.starProjection_apply_mem _ _

/-- **Exact complex Hodge–Helmholtz / Leray orthogonal decomposition and
Pythagorean energy splitting**: `v = P_q v + Q_q v`, `⟨P_q v, Q_q v⟩ = 0`,
`⟨f_q, P_q v⟩ = 0`, and `‖v‖² = ‖P_q v‖² + ‖Q_q v‖²`. -/
theorem hodge_leray_decomposition_complex (q : Space) (v : ComplexE3) :
    v = complexEuclideanLeray q v + complexGradientPart q v ∧
    inner ℂ (complexEuclideanLeray q v) (complexGradientPart q v) = 0 ∧
    inner ℂ (complexFrequency q) (complexEuclideanLeray q v) = 0 ∧
    ‖v‖ ^ 2 = ‖complexEuclideanLeray q v‖ ^ 2 + ‖complexGradientPart q v‖ ^ 2 := by
  have hsum : v = complexEuclideanLeray q v + complexGradientPart q v := by
    unfold complexGradientPart; abel
  have hdiv : inner ℂ (complexFrequency q) (complexEuclideanLeray q v) = 0 :=
    inner_complexEuclideanLeray q v
  have horth : inner ℂ (complexEuclideanLeray q v) (complexGradientPart q v) = 0 := by
    have hmem : complexEuclideanLeray q v ∈ (ℂ ∙ complexFrequency q)ᗮ :=
      complexEuclideanLeray_mem q v
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (complexGradientPart_mem_span q v)
    have h0 : inner ℂ (complexGradientPart q v) (complexEuclideanLeray q v) = 0 := by
      rw [← hc, inner_smul_left, hmem, mul_zero]
    rw [← inner_conj_symm, h0, map_zero]
  have hpyth : ‖v‖ ^ 2 = ‖complexEuclideanLeray q v‖ ^ 2 + ‖complexGradientPart q v‖ ^ 2 := by
    conv_lhs => rw [hsum]
    rw [norm_add_sq (𝕜 := ℂ), horth, map_zero]
    ring
  exact ⟨hsum, horth, hdiv, hpyth⟩

/-- Exact squared integer shell index `|k|² = k₀² + k₁² + k₂²` for a 3D lattice
Fourier mode `k : LatticeMode`. -/
def modeNormSq (k : LatticeMode) : ℕ :=
  k.1.natAbs ^ 2 + k.2.1.natAbs ^ 2 + k.2.2.natAbs ^ 2

theorem modeNormSq_cast_eq_dot (k : LatticeMode) :
    (modeNormSq k : ℝ) = latticeFrequency k ⬝ᵥ latticeFrequency k := by
  simp only [modeNormSq, latticeFrequency, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_natAbs, Int.cast_abs, sq_abs, sq, pow_two, abs_mul_abs_self]

/-- Stokes / negative-Laplacian eigenvalue `λ_k(L) = (4π²/L²) |k|²` on `𝕋_L³`. -/
def stokesEigenvalue (L : ℝ) (k : LatticeMode) : ℝ :=
  (4 * Real.pi ^ 2 / L ^ 2) * (modeNormSq k : ℝ)

/-- Fundamental Poincaré constant `λ₁(L) = 4π² / L²` (first nonzero shell `|k|² = 1`). -/
def poincareConstant (L : ℝ) : ℝ :=
  4 * Real.pi ^ 2 / L ^ 2

/-- Upper Stokes-Laplacian eigenvalue on modes with `|k|² ≤ K`. -/
def topShellEigenvalue (L : ℝ) (K : ℕ) : ℝ :=
  (4 * Real.pi ^ 2 / L ^ 2) * (K : ℝ)

theorem poincareConstant_pos {L : ℝ} (hL : 0 < L) : 0 < poincareConstant L := by
  unfold poincareConstant
  positivity

theorem stokesEigenvalue_nonneg (L : ℝ) (k : LatticeMode) :
    0 ≤ stokesEigenvalue L k := by
  unfold stokesEigenvalue
  positivity

/-- Finite Fourier-mode energy `∑_{k ∈ S} ‖û(k)‖²`. -/
def fourierEnergy (S : Finset LatticeMode) (u_hat : LatticeMode → ComplexE3) : ℝ :=
  ∑ k ∈ S, ‖u_hat k‖ ^ 2

/-- Modewise Leray-projected (divergence-free) Fourier spectrum. -/
def fourierLerayMode (u_hat : LatticeMode → ComplexE3) (k : LatticeMode) : ComplexE3 :=
  complexEuclideanLeray (latticeFrequency k) (u_hat k)

/-- Modewise longitudinal (gradient / pressure) Fourier spectrum. -/
def fourierGradMode (u_hat : LatticeMode → ComplexE3) (k : LatticeMode) : ComplexE3 :=
  complexGradientPart (latticeFrequency k) (u_hat k)

/-- Finite Fourier-mode Dirichlet / Stokes dissipation `∑_{k ∈ S} λ_k(L) ‖û(k)‖²`. -/
def fourierDissipation (L : ℝ) (S : Finset LatticeMode)
    (u_hat : LatticeMode → ComplexE3) : ℝ :=
  ∑ k ∈ S, stokesEigenvalue L k * ‖u_hat k‖ ^ 2

theorem fourierEnergy_nonneg (S : Finset LatticeMode) (u_hat : LatticeMode → ComplexE3) :
    0 ≤ fourierEnergy S u_hat :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Finite-mode Hodge–Helmholtz orthogonal energy splitting and two-sided
Leray energy bracket** on `𝕋_L³`:
`E(u) = E(P u) + E(∇p)` and `0 ≤ E(P u) ≤ E(u)`. -/
theorem fourierHodge_energy_splitting (S : Finset LatticeMode)
    (u_hat : LatticeMode → ComplexE3) :
    fourierEnergy S u_hat =
      fourierEnergy S (fourierLerayMode u_hat) +
      fourierEnergy S (fourierGradMode u_hat) ∧
    0 ≤ fourierEnergy S (fourierLerayMode u_hat) ∧
    fourierEnergy S (fourierLerayMode u_hat) ≤ fourierEnergy S u_hat := by
  have hsplit : fourierEnergy S u_hat =
      fourierEnergy S (fourierLerayMode u_hat) +
      fourierEnergy S (fourierGradMode u_hat) := by
    unfold fourierEnergy fourierLerayMode fourierGradMode
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (hodge_leray_decomposition_complex _ (u_hat k)).2.2.2
  have hle : fourierEnergy S (fourierLerayMode u_hat) ≤ fourierEnergy S u_hat := by
    linarith [hsplit, fourierEnergy_nonneg S (fourierGradMode u_hat)]
  exact ⟨hsplit, fourierEnergy_nonneg _ _, hle⟩

/-- Fundamental lattice mode `e₀ = (1, 0, 0)` on the shell `|k|² = 1`. -/
def fundamentalMode : LatticeMode := (1, (0, 0))

/-- Lattice mode `(m, 0, 0)` on the shell `|k|² = m²`. -/
def shellMode (m : ℕ) : LatticeMode := ((m : ℤ), (0, 0))

@[simp] theorem modeNormSq_fundamentalMode : modeNormSq fundamentalMode = 1 := by
  simp [modeNormSq, fundamentalMode]

@[simp] theorem modeNormSq_shellMode (m : ℕ) : modeNormSq (shellMode m) = m ^ 2 := by
  simp [modeNormSq, shellMode]

/-- Complex standard basis vector `e_j` in `ComplexE3`. -/
def complexE3Basis (j : Fin 3) : ComplexE3 :=
  EuclideanSpace.single j (1 : ℂ)

theorem norm_complexE3Basis (j : Fin 3) : ‖complexE3Basis j‖ = 1 := by
  simp [complexE3Basis]

theorem complexFrequency_shellMode (m : ℕ) :
    complexFrequency (latticeFrequency (shellMode m)) = (m : ℂ) • complexE3Basis 0 := by
  ext j
  fin_cases j <;>
    simp [complexFrequency, complexEuclideanPoint_apply, complexOfReal, complexOfParts,
      latticeFrequency, shellMode, complexE3Basis, PiLp.single_apply]

/-- A pure transverse mode `e₁` at `(m, 0, 0)` is divergence-free (`P u = u`, `Q u = 0`). -/
theorem transverse_mode_is_solenoidal (m : ℕ) :
    fourierLerayMode (fun _ => complexE3Basis 1) (shellMode m) = complexE3Basis 1 ∧
    fourierGradMode (fun _ => complexE3Basis 1) (shellMode m) = 0 := by
  have horth : inner ℂ (complexFrequency (latticeFrequency (shellMode m)))
      (complexE3Basis 1) = 0 := by
    rw [complexFrequency_shellMode]
    simp [complexE3Basis, inner_smul_left, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have hmem : complexE3Basis 1 ∈
      complexFrequencyPlane (latticeFrequency (shellMode m)) :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).2 horth
  have hP : fourierLerayMode (fun _ => complexE3Basis 1) (shellMode m) = complexE3Basis 1 :=
    (Submodule.starProjection_eq_self_iff).2 hmem
  have hQ : fourierGradMode (fun _ => complexE3Basis 1) (shellMode m) = 0 := by
    unfold fourierGradMode complexGradientPart
    change complexE3Basis 1 - fourierLerayMode (fun _ => complexE3Basis 1) (shellMode m) = 0
    rw [hP, sub_self]
  exact ⟨hP, hQ⟩

/-- A pure longitudinal mode `e₀` at `(1, 0, 0)` is purely gradient (`P u = 0`, `Q u = u`). -/
theorem longitudinal_mode_is_gradient :
    fourierLerayMode (fun _ => complexE3Basis 0) fundamentalMode = 0 ∧
    fourierGradMode (fun _ => complexE3Basis 0) fundamentalMode = complexE3Basis 0 := by
  have hq : complexFrequency (latticeFrequency fundamentalMode) = complexE3Basis 0 := by
    simpa [fundamentalMode, shellMode] using complexFrequency_shellMode 1
  have hmem : complexE3Basis 0 ∈
      ℂ ∙ complexFrequency (latticeFrequency fundamentalMode) := by
    rw [hq]
    exact Submodule.mem_span_singleton_self _
  have hP : fourierLerayMode (fun _ => complexE3Basis 0) fundamentalMode = 0 := by
    have hself : (ℂ ∙ complexFrequency (latticeFrequency fundamentalMode)).starProjection
        (complexE3Basis 0) = complexE3Basis 0 :=
      (Submodule.starProjection_eq_self_iff).2 hmem
    unfold fourierLerayMode complexEuclideanLeray complexFrequencyPlane
    rw [Submodule.starProjection_orthogonal_val, hself, sub_self]
  have hQ : fourierGradMode (fun _ => complexE3Basis 0) fundamentalMode = complexE3Basis 0 := by
    unfold fourierGradMode complexGradientPart
    change complexE3Basis 0 - fourierLerayMode (fun _ => complexE3Basis 0) fundamentalMode =
      complexE3Basis 0
    rw [hP, sub_zero]
  exact ⟨hP, hQ⟩

/-- **Exact attainment of both endpoints of the Leray energy bracket `0 ≤ E(P u) ≤ E(u)`**
with unit nonzero total energy `E(u) = 1`. -/
theorem fourierLeray_bracket_both_endpoints_attained :
    let S : Finset LatticeMode := {fundamentalMode}
    (fourierEnergy S (fun _ => complexE3Basis 0) = 1 ∧
     fourierEnergy S (fourierLerayMode (fun _ => complexE3Basis 0)) = 0) ∧
    (fourierEnergy S (fun _ => complexE3Basis 1) = 1 ∧
     fourierEnergy S (fourierLerayMode (fun _ => complexE3Basis 1)) = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [fourierEnergy, norm_complexE3Basis]
  · simp [fourierEnergy, longitudinal_mode_is_gradient.1]
  · simp [fourierEnergy, norm_complexE3Basis]
  · have h1 := (transverse_mode_is_solenoidal 1).1
    have hfun : shellMode 1 = fundamentalMode := rfl
    rw [hfun] at h1
    simp [fourierEnergy, h1, norm_complexE3Basis]

/-- **Two-sided Poincaré / Stokes-Laplacian dissipation bracket on finite Fourier
shells** `1 ≤ |k|² ≤ K`:
`(4π²/L²) E(u) ≤ D(u) ≤ (4π²K/L²) E(u)`. -/
theorem fourier_poincare_stokes_two_sided_bracket
    {L : ℝ} {K : ℕ} (S : Finset LatticeMode) (u_hat : LatticeMode → ComplexE3)
    (hS : ∀ k ∈ S, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K) :
    poincareConstant L * fourierEnergy S u_hat ≤ fourierDissipation L S u_hat ∧
    fourierDissipation L S u_hat ≤ topShellEigenvalue L K * fourierEnergy S u_hat := by
  have hc : 0 ≤ 4 * Real.pi ^ 2 / L ^ 2 := by positivity
  constructor
  · unfold poincareConstant fourierEnergy fourierDissipation stokesEigenvalue
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : (1 : ℝ) ≤ (modeNormSq k : ℝ) := by exact_mod_cast (hS k hk).1
    have hnorm : 0 ≤ ‖u_hat k‖ ^ 2 := sq_nonneg _
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk1 hc) hnorm
    rwa [mul_one] at h
  · unfold topShellEigenvalue fourierEnergy fourierDissipation stokesEigenvalue
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkK : (modeNormSq k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (hS k hk).2
    have hnorm : 0 ≤ ‖u_hat k‖ ^ 2 := sq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkK hc) hnorm

/-- **Exact solenoidal attainment of BOTH endpoints of the two-sided Poincaré /
Stokes-Laplacian dissipation bracket**:
- Lower constant `λ₁(L) = 4π²/L²` is attained identically at the fundamental shell
  `k = (1, 0, 0)` with solenoidal mode `e₁` (`E = 1`, `P u = u`).
- Upper constant `λ_max(L, m²) = (4π²/L²) m²` is attained identically at the top
  shell `k = (m, 0, 0)` with solenoidal mode `e₁` (`E = 1`, `P u = u`). -/
theorem fourier_poincare_stokes_endpoints_attained (L : ℝ) (m : ℕ) :
    let uSol : LatticeMode → ComplexE3 := fun _ => complexE3Basis 1
    (fourierEnergy {fundamentalMode} uSol = 1 ∧
     fourierLerayMode uSol fundamentalMode = uSol fundamentalMode ∧
     fourierDissipation L {fundamentalMode} uSol =
       poincareConstant L * fourierEnergy {fundamentalMode} uSol) ∧
    (fourierEnergy {shellMode m} uSol = 1 ∧
     fourierLerayMode uSol (shellMode m) = uSol (shellMode m) ∧
     fourierDissipation L {shellMode m} uSol =
       topShellEigenvalue L (m ^ 2) * fourierEnergy {shellMode m} uSol) := by
  intro uSol
  have h1 := (transverse_mode_is_solenoidal 1).1
  have hm := (transverse_mode_is_solenoidal m).1
  refine ⟨⟨?_, h1, ?_⟩, ⟨?_, hm, ?_⟩⟩
  · simp [uSol, fourierEnergy, norm_complexE3Basis]
  · simp [uSol, fourierDissipation, fourierEnergy, stokesEigenvalue, poincareConstant,
      norm_complexE3Basis]
  · simp [uSol, fourierEnergy, norm_complexE3Basis]
  · simp [uSol, fourierDissipation, fourierEnergy, stokesEigenvalue, topShellEigenvalue,
      norm_complexE3Basis]

/-- Exact linear Stokes heat semigroup evolution on Fourier modes:
`û(t, k) = exp(-ν λ_k(L) t) û(0, k)`. -/
def stokesHeatEvolve (ν L t : ℝ) (u_hat : LatticeMode → ComplexE3)
    (k : LatticeMode) : ComplexE3 :=
  ((Real.exp (-ν * stokesEigenvalue L k * t) : ℝ) : ℂ) • u_hat k

theorem norm_sq_stokesHeatEvolve (ν L t : ℝ) (u_hat : LatticeMode → ComplexE3)
    (k : LatticeMode) :
    ‖stokesHeatEvolve ν L t u_hat k‖ ^ 2 =
      Real.exp (-2 * ν * stokesEigenvalue L k * t) * ‖u_hat k‖ ^ 2 := by
  unfold stokesHeatEvolve
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_nat_mul]
  congr 1
  congr 1
  ring

/-- **Two-sided Stokes heat-semigroup energy decay bracket** on finite shells
`1 ≤ |k|² ≤ K`:
`exp(-2ν λ_max t) E(0) ≤ E(t) ≤ exp(-2ν λ₁ t) E(0)` for all `ν ≥ 0`, `t ≥ 0`. -/
theorem stokesHeat_energy_two_sided_bracket
    {ν L t : ℝ} {K : ℕ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (S : Finset LatticeMode) (u_hat : LatticeMode → ComplexE3)
    (hS : ∀ k ∈ S, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K) :
    Real.exp (-2 * ν * topShellEigenvalue L K * t) * fourierEnergy S u_hat ≤
      fourierEnergy S (stokesHeatEvolve ν L t u_hat) ∧
    fourierEnergy S (stokesHeatEvolve ν L t u_hat) ≤
      Real.exp (-2 * ν * poincareConstant L * t) * fourierEnergy S u_hat := by
  have hc : 0 ≤ 4 * Real.pi ^ 2 / L ^ 2 := by positivity
  constructor
  · unfold fourierEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_sq_stokesHeatEvolve]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    have hkK : (modeNormSq k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (hS k hk).2
    have hlam : stokesEigenvalue L k ≤ topShellEigenvalue L K := by
      unfold stokesEigenvalue topShellEigenvalue
      exact mul_le_mul_of_nonneg_left hkK hc
    have hνt : 0 ≤ 2 * ν * t := by positivity
    nlinarith
  · unfold fourierEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_sq_stokesHeatEvolve]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    have hk1 : (1 : ℝ) ≤ (modeNormSq k : ℝ) := by exact_mod_cast (hS k hk).1
    have hlam : poincareConstant L ≤ stokesEigenvalue L k := by
      unfold poincareConstant stokesEigenvalue
      nlinarith
    have hνt : 0 ≤ 2 * ν * t := by positivity
    nlinarith

/-- **Exact endpoint attainment for the Stokes heat-semigroup decay bracket**
at the fundamental solenoidal shell `|k| = 1` (upper decay envelope) and top
solenoidal shell `|k|² = m²` (lower decay envelope). -/
theorem stokesHeat_decay_endpoints_attained (ν L t : ℝ) (m : ℕ) :
    let uSol : LatticeMode → ComplexE3 := fun _ => complexE3Basis 1
    fourierEnergy {fundamentalMode} (stokesHeatEvolve ν L t uSol) =
      Real.exp (-2 * ν * poincareConstant L * t) * fourierEnergy {fundamentalMode} uSol ∧
    fourierEnergy {shellMode m} (stokesHeatEvolve ν L t uSol) =
      Real.exp (-2 * ν * topShellEigenvalue L (m ^ 2) * t) * fourierEnergy {shellMode m} uSol := by
  intro uSol
  constructor
  · simp [uSol, fourierEnergy, norm_sq_stokesHeatEvolve, stokesEigenvalue, poincareConstant,
      norm_complexE3Basis]
  · simp [uSol, fourierEnergy, norm_sq_stokesHeatEvolve, stokesEigenvalue, topShellEigenvalue,
      norm_complexE3Basis]

/-- Exact factorization of each 3D Stokes heat weight into the 1D Fourier heat-trace
summands of `PeriodicHeatKernelPoissonDuality`. -/
theorem stokesHeatWeight_eq_prod1D (ν L t : ℝ) (k : LatticeMode) :
    Real.exp (-ν * stokesEigenvalue L k * t) =
      Real.exp (-(4 * Real.pi ^ 2 * ν * t / L ^ 2) * (k.1 : ℝ) ^ 2) *
      Real.exp (-(4 * Real.pi ^ 2 * ν * t / L ^ 2) * (k.2.1 : ℝ) ^ 2) *
      Real.exp (-(4 * Real.pi ^ 2 * ν * t / L ^ 2) * (k.2.2 : ℝ) ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold stokesEigenvalue modeNormSq
  push_cast
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs,
    sq, pow_two, abs_mul_abs_self]
  ring

/-- Finite cubic box `[-N, N]³` of 3D lattice Fourier modes. -/
def boxModes (N : ℕ) : Finset LatticeMode :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ)))

/-- **Bridge to `PeriodicHeatKernelPoissonDuality.heatTrace3D`**:
The finite-box 3D Stokes heat trace factors identically as the cube of the
finite 1D Fourier sum, and for every `N ≥ 1` and `ν, t, L > 0` lies strictly
between `1` and the exact Weyl-dual 3D periodic heat trace `heatTrace3D ν t L`. -/
theorem finite_stokesHeatTrace_two_sided_heatTrace3D
    {ν t L : ℝ} (hν : 0 < ν) (ht : 0 < t) (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    1 < ∑ k ∈ boxModes N, Real.exp (-ν * stokesEigenvalue L k * t) ∧
    ∑ k ∈ boxModes N, Real.exp (-ν * stokesEigenvalue L k * t) <
      heatTrace3D ν t L := by
  set I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  set c : ℝ := 4 * Real.pi ^ 2 * ν * t / L ^ 2
  have hc : 0 < c := by positivity
  have hfact : ∑ k ∈ boxModes N, Real.exp (-ν * stokesEigenvalue L k * t) =
      (∑ j ∈ I, Real.exp (-c * (j : ℝ) ^ 2)) ^ 3 := by
    unfold boxModes
    rw [Finset.sum_product, Finset.sum_congr rfl (fun a _ => Finset.sum_product ..)]
    have hcongr : ∀ a ∈ I,
        ∑ b ∈ I, ∑ d ∈ I, Real.exp (-ν * stokesEigenvalue L (a, (b, d)) * t) =
          Real.exp (-c * (a : ℝ) ^ 2) *
          (∑ b ∈ I, Real.exp (-c * (b : ℝ) ^ 2)) *
          (∑ d ∈ I, Real.exp (-c * (d : ℝ) ^ 2)) := by
      intro a _
      calc
        ∑ b ∈ I, ∑ d ∈ I, Real.exp (-ν * stokesEigenvalue L (a, (b, d)) * t)
            = ∑ b ∈ I, ∑ d ∈ I,
                (Real.exp (-c * (a : ℝ) ^ 2) * Real.exp (-c * (b : ℝ) ^ 2)) *
                Real.exp (-c * (d : ℝ) ^ 2) := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
              exact stokesHeatWeight_eq_prod1D ν L t (a, (b, d))
        _ = ∑ b ∈ I, (Real.exp (-c * (a : ℝ) ^ 2) * Real.exp (-c * (b : ℝ) ^ 2)) *
              (∑ d ∈ I, Real.exp (-c * (d : ℝ) ^ 2)) := by
              refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
        _ = (∑ b ∈ I, Real.exp (-c * (a : ℝ) ^ 2) * Real.exp (-c * (b : ℝ) ^ 2)) *
              (∑ d ∈ I, Real.exp (-c * (d : ℝ) ^ 2)) := (Finset.sum_mul ..).symm
        _ = Real.exp (-c * (a : ℝ) ^ 2) * (∑ b ∈ I, Real.exp (-c * (b : ℝ) ^ 2)) *
              (∑ d ∈ I, Real.exp (-c * (d : ℝ) ^ 2)) := by
              rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl hcongr]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have h1D_gt : 1 < ∑ j ∈ I, Real.exp (-c * (j : ℝ) ^ 2) := by
    have hsub : ({0, 1} : Finset ℤ) ⊆ I := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;>
        exact Finset.mem_Icc.mpr (by omega)
    have hle : (∑ j ∈ ({0, 1} : Finset ℤ), Real.exp (-c * (j : ℝ) ^ 2)) ≤
        ∑ j ∈ I, Real.exp (-c * (j : ℝ) ^ 2) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro x hx _
      exact (Real.exp_pos _).le
    have hpair : ∑ j ∈ ({0, 1} : Finset ℤ), Real.exp (-c * (j : ℝ) ^ 2) =
        1 + Real.exp (-c) := by
      rw [Finset.sum_pair (show (0 : ℤ) ≠ 1 by norm_num)]
      simp
    linarith [hle, hpair, Real.exp_pos (-c)]
  have h1D_lt : ∑ j ∈ I, Real.exp (-c * (j : ℝ) ^ 2) < heatTrace1D ν t L := by
    unfold heatTrace1D
    have hsum := summable_exp_neg_mul_int_sq hc
    have hnot : ((N : ℤ) + 1) ∉ I := by
      simp only [I, Finset.mem_Icc]
      omega
    have hle := hsum.sum_le_tsum (insert ((N : ℤ) + 1) I) (fun _ _ => (Real.exp_pos _).le)
    rw [Finset.sum_insert hnot] at hle
    have hpos : 0 < Real.exp (-c * (((N : ℤ) + 1 : ℤ) : ℝ) ^ 2) := Real.exp_pos _
    linarith
  rw [hfact]
  unfold heatTrace3D
  constructor
  · nlinarith [sq_nonneg (∑ j ∈ I, Real.exp (-c * (j : ℝ) ^ 2))]
  · have hpos1 : 0 ≤ ∑ j ∈ I, Real.exp (-c * (j : ℝ) ^ 2) := by linarith
    have hpos2 : 0 ≤ heatTrace1D ν t L := by linarith
    exact pow_lt_pow_left₀ h1D_lt hpos1 (by norm_num)

/-! ## Section 2: 2D Exact Zero Vortex Stretching, Zero Helicity & Enstrophy Dissipation Law -/

/-- A velocity field `u : Space → Space` is planar 2D (embedded in `ℝ³`) when
its vertical component vanishes identically and it is translation-invariant in `x₂`. -/
def IsTwoDimensionalField (u : VelocityField) : Prop :=
  (∀ x : Space, u x 2 = 0) ∧ (∀ (x : Space) (s : ℝ), u (x + s • basisVector 2) = u x)

/-- A time-dependent velocity evolution is planar 2D on all nonnegative times. -/
def IsTwoDimensionalEvolution (u : VelocityEvolution) : Prop :=
  ∀ t : ℝ, 0 ≤ t → IsTwoDimensionalField (u t)

/-- For every 2D field `u`, vorticity is purely vertical (`ω₀ = ω₁ = 0`), so
helicity density `u · ω` vanishes pointwise and `torusHelicity u = 0` identically. -/
theorem twoD_helicity_zero {u : VelocityField} (h2d : IsTwoDimensionalField u) :
    (∀ x : Space, staticCurl u x 0 = 0 ∧ staticCurl u x 1 = 0) ∧
    (∀ x : Space,
      Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf u x = 0) ∧
    torusHelicity u = 0 := by
  have hcurl : ∀ x : Space, staticCurl u x 0 = 0 ∧ staticCurl u x 1 = 0 := by
    intro x
    have hu3_0 : velocityGrad u x 2 0 = 0 :=
      fderiv_third_component_zero_of_planar u x _ h2d.1
    have hu3_1 : velocityGrad u x 2 1 = 0 :=
      fderiv_third_component_zero_of_planar u x _ h2d.1
    have hd3 : fderiv ℝ u x (basisVector 2) = 0 :=
      fderiv_third_dir_zero_of_z_indep u x h2d.2
    have hd3_0 : velocityGrad u x 0 2 = 0 := by simp [velocityGrad, hd3]
    have hd3_1 : velocityGrad u x 1 2 = 0 := by simp [velocityGrad, hd3]
    have hω : staticCurl u x = vorticityVec (velocityGrad u x) :=
      (vorticityVec_velocityGrad u x).symm
    rw [hω]
    simp [vorticityVec, hu3_0, hu3_1, hd3_0, hd3_1]
  have hdens : ∀ x : Space,
      Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf u x = 0 := by
    intro x
    unfold Navier.Analysis.SpinorMadelungYangMillsBridge.helicityDensityOf
    simp only [dotProduct, Fin.sum_univ_three, (hcurl x).1, (hcurl x).2, h2d.1 x,
      mul_zero, zero_mul, add_zero]
  have htorus : torusHelicity u = 0 := by
    unfold torusHelicity
    simp [hdens]
  exact ⟨hcurl, hdens, htorus⟩

/-- **2D exact zero unit-cell vortex stretching** (Part II predicate-API
corollary of Part I `unitCellVortexStretching_zero_of_twoD`): for every 2D
periodic classical solution, the unit-cell vortex stretching vanishes at all `t ≥ 0`. -/
theorem twoD_unitCellVortexStretching_zero
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    (h2d : IsTwoDimensionalEvolution u)
    {t : ℝ} (ht : 0 ≤ t) :
    unitCellVortexStretching u t = 0 :=
  Navier.Analysis.UnifiedDimCriticalityBridge.unitCellVortexStretching_zero_of_twoD
    hsol ht (h2d t ht).1 (h2d t ht).2

/-- **2D exact enstrophy dissipation law** (Part II predicate-API corollary of
Part I `unitCellEnstrophy_hasDerivAt_twoD`): for every 2D periodic classical
solution and `t > 0`, `Z'(t) = -ν D_ω(t)`. -/
theorem twoD_unitCellEnstrophy_hasDerivAt
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    (h2d : IsTwoDimensionalEvolution u)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (unitCellEnstrophy u) (-ν * unitCellVorticityDissipation u t) t :=
  (Navier.Analysis.UnifiedDimCriticalityBridge.unitCellEnstrophy_hasDerivAt_twoD
      hsol ht (h2d t ht.le).1 (h2d t ht.le).2).1

/-! ## Part II Crown: consolidated two-sided spectral brackets + dimensional spine -/

/-- **Consolidation crown** (`unified_spectral_dim234_crown`): one conjunction
pinning, with exact constants and attainment witnesses,
1. the positivity of the Poincaré constant `λ₁(L) = 4π²/L²` for `0 < L`;
2. the two-sided Stokes dissipation bracket `(4π²/L²) E ≤ D ≤ (4π²K/L²) E` on
   shells `1 ≤ |k|² ≤ K`, with exact attainment at both shell endpoints;
3. the two-sided Stokes heat decay bracket
   `exp(-2ν λ_max t) E(0) ≤ E(t) ≤ exp(-2ν λ₁ t) E(0)`, with exact endpoint attainment;
4. the two-sided Weyl-dual finite-box heat-trace bracket against `heatTrace3D`;
5. zero helicity of every planar 2D field;
6. the Part I unified NS / YM / GR / QEC dimensional criticality spine. -/
theorem unified_spectral_dim234_crown :
    (∀ (L : ℝ), 0 < L → 0 < poincareConstant L) ∧
    (∀ (L : ℝ) (K : ℕ) (S : Finset LatticeMode) (u_hat : LatticeMode → ComplexE3),
        (∀ k ∈ S, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K) →
        poincareConstant L * fourierEnergy S u_hat ≤ fourierDissipation L S u_hat ∧
        fourierDissipation L S u_hat ≤ topShellEigenvalue L K * fourierEnergy S u_hat) ∧
    (∀ (L : ℝ) (m : ℕ),
        let uSol : LatticeMode → ComplexE3 := fun _ => complexE3Basis 1
        (fourierEnergy {fundamentalMode} uSol = 1 ∧
         fourierLerayMode uSol fundamentalMode = uSol fundamentalMode ∧
         fourierDissipation L {fundamentalMode} uSol =
           poincareConstant L * fourierEnergy {fundamentalMode} uSol) ∧
        (fourierEnergy {shellMode m} uSol = 1 ∧
         fourierLerayMode uSol (shellMode m) = uSol (shellMode m) ∧
         fourierDissipation L {shellMode m} uSol =
           topShellEigenvalue L (m ^ 2) * fourierEnergy {shellMode m} uSol)) ∧
    (∀ (ν L t : ℝ) (hν : 0 ≤ ν) (ht : 0 ≤ t) (K : ℕ) (S : Finset LatticeMode)
        (u_hat : LatticeMode → ComplexE3),
        (∀ k ∈ S, 1 ≤ modeNormSq k ∧ modeNormSq k ≤ K) →
        Real.exp (-2 * ν * topShellEigenvalue L K * t) * fourierEnergy S u_hat ≤
          fourierEnergy S (stokesHeatEvolve ν L t u_hat) ∧
        fourierEnergy S (stokesHeatEvolve ν L t u_hat) ≤
          Real.exp (-2 * ν * poincareConstant L * t) * fourierEnergy S u_hat) ∧
    (∀ (ν L t : ℝ) (m : ℕ),
        let uSol : LatticeMode → ComplexE3 := fun _ => complexE3Basis 1
        fourierEnergy {fundamentalMode} (stokesHeatEvolve ν L t uSol) =
          Real.exp (-2 * ν * poincareConstant L * t) * fourierEnergy {fundamentalMode} uSol ∧
        fourierEnergy {shellMode m} (stokesHeatEvolve ν L t uSol) =
          Real.exp (-2 * ν * topShellEigenvalue L (m ^ 2) * t) *
            fourierEnergy {shellMode m} uSol) ∧
    (∀ (ν t L : ℝ), 0 < ν → 0 < t → 0 < L → ∀ (N : ℕ), 1 ≤ N →
        1 < ∑ k ∈ boxModes N, Real.exp (-ν * stokesEigenvalue L k * t) ∧
        ∑ k ∈ boxModes N, Real.exp (-ν * stokesEigenvalue L k * t) <
          heatTrace3D ν t L) ∧
    (∀ (u : VelocityField), IsTwoDimensionalField u → torusHelicity u = 0) ∧
    ((∀ d : ℕ, Navier.Analysis.UnifiedDimCriticalityBridge.nsEnergySupercriticality d +
        Navier.Analysis.UnifiedDimCriticalityBridge.grCouplingDim d = 0) ∧
      (∀ d : ℕ, Navier.Analysis.UnifiedDimCriticalityBridge.nsEnergySupercriticality d +
        Navier.Analysis.UnifiedDimCriticalityBridge.ymCouplingDim d = 2) ∧
      (∀ d : ℕ, Navier.Analysis.UnifiedDimCriticalityBridge.nsEnergySupercriticality d = 0 ↔ d = 2) ∧
      (∀ d : ℕ, Navier.Analysis.UnifiedDimCriticalityBridge.ymCouplingDim d = 0 ↔ d = 4) ∧
      (∀ d : ℕ, Navier.Analysis.UnifiedDimCriticalityBridge.grCouplingDim d = 0 ↔ d = 2) ∧
      (∀ d : ℕ, Navier.Analysis.UnifiedDimCriticalityBridge.whitneyCodim d = 0 ↔ d = 4) ∧
      (∀ d : ℕ, (∃ p : ℕ, 1 ≤ p - 1 ∧ 1 ≤ d - p - 1) ↔ 4 ≤ d) ∧
      (∀ D : ℕ, 0 < Navier.Analysis.UnifiedDimCriticalityBridge.nWeyl D ↔ 4 ≤ D) ∧
      (∀ D : ℕ, 0 < Navier.Analysis.UnifiedDimCriticalityBridge.nGraviton D ↔ 4 ≤ D) ∧
      (Navier.Analysis.UnifiedDimCriticalityBridge.nsEnergySupercriticality 2 = 0 ∧
        Navier.Analysis.UnifiedDimCriticalityBridge.ymCouplingDim 2 = 2 ∧
        Navier.Analysis.UnifiedDimCriticalityBridge.grCouplingDim 2 = 0 ∧
        Navier.Analysis.UnifiedDimCriticalityBridge.nWeyl 2 = 0 ∧
        Navier.Analysis.UnifiedDimCriticalityBridge.nGraviton 2 = 0) ∧
      (Navier.Analysis.UnifiedDimCriticalityBridge.nsEnergySupercriticality 3 = 1 ∧
        Navier.Analysis.UnifiedDimCriticalityBridge.ymCouplingDim 3 = 1 ∧
        Navier.Analysis.UnifiedDimCriticalityBridge.grCouplingDim 3 = -1 ∧
        Navier.Analysis.UnifiedDimCriticalityBridge.nWeyl 3 = 0 ∧
        Navier.Analysis.UnifiedDimCriticalityBridge.nGraviton 3 = 0) ∧
      (Navier.Analysis.UnifiedDimCriticalityBridge.nsEnergySupercriticality 4 = 2 ∧
        Navier.Analysis.UnifiedDimCriticalityBridge.ymCouplingDim 4 = 0 ∧
        Navier.Analysis.UnifiedDimCriticalityBridge.grCouplingDim 4 = -2 ∧
        Navier.Analysis.UnifiedDimCriticalityBridge.nWeyl 4 = 10 ∧
        Navier.Analysis.UnifiedDimCriticalityBridge.nGraviton 4 = 2 ∧
        Navier.Analysis.UnifiedDimCriticalityBridge.whitneyCodim 4 = 0)) := by
  refine ⟨fun L hL => poincareConstant_pos hL,
    fun L K S u_hat hS => fourier_poincare_stokes_two_sided_bracket S u_hat hS,
    fourier_poincare_stokes_endpoints_attained,
    fun ν L t hν ht K S u_hat hS => stokesHeat_energy_two_sided_bracket hν ht S u_hat hS,
    stokesHeat_decay_endpoints_attained,
    fun ν t L hν ht hL N hN => finite_stokesHeatTrace_two_sided_heatTrace3D hν ht hL hN,
    fun u h2d => (twoD_helicity_zero h2d).2.2,
    Navier.Analysis.UnifiedDimCriticalityBridge.unified_dim234_criticality_spine⟩

end Navier.Analysis.HodgeLeraySpectralPhaseTransition

/-! ## Part III: Typed-Obligation Audit (MATH-FRONTS-1210)

Every nonlinear existence/regularity statement in the consolidated lane scope is
restated with its compatibility/coercivity obligations named in the elaborated
signature, and where an obligation is carried by a structure/data argument a
compiled boundary-condition countermodel witnesses that the conclusion is not
derivable without it. No `native_decide` is used anywhere in this part. -/

namespace Navier.Analysis.UnifiedDimObligationAudit

open Navier
open Navier.Analysis.OfficialABEncoding
open Navier.Analysis.Vorticity
open Navier.Analysis.VorticityStretchingDeWitt
open Navier.Analysis.PeriodicEnstrophyControl
open Navier.Analysis.HodgeLeraySpectralPhaseTransition

/-! ### A. Typed obligations in the elaborated signature -/

/-- The planarity coercivity gate of the stretching/vorticity legs, spelled out:
`IsTwoDimensionalField` is definitionally the conjunction of the vertical
component vanishing and `x₂`-translation invariance. -/
theorem planarityObligation_eq (u : VelocityField) :
    IsTwoDimensionalField u ↔
      (∀ x : Space, u x 2 = 0) ∧ ∀ (x : Space) (s : ℝ), u (x + s • basisVector 2) = u x :=
  Iff.rfl

/-- **Typed obligation, vortex-stretching leg.** `twoD_unitCellVortexStretching_zero`
discharges its conclusion only through the seven-field periodic classical
solution structure (smoothness of velocity and pressure, the initial datum,
incompressibility, the Navier--Stokes momentum equation against zero forcing,
and spatial periodicity of velocity and pressure) conjoined with the 2D
planarity coercivity gate. This restatement names every obligation in the
elaborated signature. -/
theorem unitCellVortexStretching_typed_obligation
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hvs : SmoothVelocityOnNonnegativeTime u)
    (hps : SmoothPressureOnNonnegativeTime p)
    (hic : ∀ x : Space, u 0 x = u₀ x)
    (hinc : Incompressible u)
    (heq : SatisfiesNavierStokes ν zeroForce u p)
    (hvper : SpatiallyPeriodicVelocity u)
    (hppper : SpatiallyPeriodicPressure p)
    (h2d : IsTwoDimensionalEvolution u)
    {t : ℝ} (ht : 0 ≤ t) :
    unitCellVortexStretching u t = 0 :=
  twoD_unitCellVortexStretching_zero ⟨hvs, hps, hic, hinc, heq, hvper, hppper⟩ h2d ht

/-- **Typed obligation, enstrophy-dissipation leg.** The exact balance
`Z'(t) = -ν D_ω(t)` requires the full structure (in particular the momentum
equation `heq`) plus planarity: the algebraic stretching cancellation consumes
`incompressible` and the planarity gate, while the differentiability of the
advected enstrophy consumes `velocity_smooth` and `equation`. -/
theorem unitCellEnstrophy_typed_obligation
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hvs : SmoothVelocityOnNonnegativeTime u)
    (hps : SmoothPressureOnNonnegativeTime p)
    (hic : ∀ x : Space, u 0 x = u₀ x)
    (hinc : Incompressible u)
    (heq : SatisfiesNavierStokes ν zeroForce u p)
    (hvper : SpatiallyPeriodicVelocity u)
    (hppper : SpatiallyPeriodicPressure p)
    (h2d : IsTwoDimensionalEvolution u)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (unitCellEnstrophy u) (-ν * unitCellVorticityDissipation u t) t :=
  twoD_unitCellEnstrophy_hasDerivAt ⟨hvs, hps, hic, hinc, heq, hvper, hppper⟩ h2d ht

/-- The obligation bundle is satisfiable: the constant evolution is a periodic
classical solution at every viscosity (repo
`Navier.ProblemStatements.isPeriodicClassicalSolution_const`). -/
theorem obligationStructure_satisfiable (ν : ℝ) :
    IsPeriodicClassicalSolution ν zeroForce (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) :=
  Navier.ProblemStatements.isPeriodicClassicalSolution_const ν 0

/-! ### B. Boundary-condition countermodel: the planarity coercivity gate -/

/-- A concrete incompressible (trace-zero), **non-planar** velocity-gradient
matrix: `G₀ = [[1, 1, 0], [-1, 1, 0], [0, 0, -2]]`. Two hypotheses of the
algebraic lemma `twoD_incompressible_stretching_zero_matrix` fail for it
(`G₀ 2 2 = -2 ≠ 0` and `G₀ 0 0 + G₀ 1 1 = 2 ≠ 0`). -/
def auditStrain : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; -1, 1, 0; 0, 0, -2]

/-- `G₀` is incompressible: `tr G₀ = 0`. -/
theorem auditStrain_incompressible : Matrix.trace auditStrain = 0 := by
  simp only [auditStrain, Matrix.trace, Fin.sum_univ_three]
  norm_num

/-- The axial vorticity of `G₀` is `ω = (0, 0, -2)`. -/
theorem auditStrain_vorticity : vorticityVec auditStrain = ![0, 0, -2] := by
  ext i
  fin_cases i <;> simp [auditStrain, vorticityVec] <;> norm_num

/-- The strain of `G₀` is `diag(1, 1, -2)`. -/
theorem auditStrain_strain : strain auditStrain = !![1, 0, 0; 0, 1, 0; 0, 0, -2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [auditStrain, strain, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.smul_apply]
  <;> norm_num

/-- **Compiled countermodel core.** The pointwise vortex stretching of `G₀` is
exactly `-8 ≠ 0`: the conclusion of
`twoD_incompressible_stretching_zero_matrix` fails for this incompressible
matrix, so its planarity coercivity hypotheses genuinely carry the result. -/
theorem auditStrain_stretching_eq :
    vorticityVec auditStrain ⬝ᵥ (strain auditStrain).mulVec (vorticityVec auditStrain) = -8 := by
  rw [auditStrain_vorticity, auditStrain_strain]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- The stretching of `G₀` is nonzero. -/
theorem auditStrain_stretching_ne_zero :
    vorticityVec auditStrain ⬝ᵥ (strain auditStrain).mulVec (vorticityVec auditStrain) ≠ 0 := by
  rw [auditStrain_stretching_eq]
  norm_num

/-- The linear flow field with Jacobian `G₀`: `u(x) = G₀ x`. -/
def auditStrainField : VelocityField := fun x => auditStrain.mulVec x

/-- The Jacobian of `auditStrainField` is `G₀` at every point. -/
theorem auditStrainField_grad (x : Space) : velocityGrad auditStrainField x = auditStrain := by
  unfold velocityGrad
  ext i j
  change fderiv ℝ (fun y : Space => auditStrain.mulVec y) x (basisVector j) i = auditStrain i j
  have hcoeeq : (fun y : Space => auditStrain.mulVec y) =
      ⇑((Matrix.toLin' auditStrain).toContinuousLinearMap) := by
    funext y
    exact (Matrix.toLin'_apply auditStrain y).symm
  have hd : HasFDerivAt
      (⇑((Matrix.toLin' auditStrain).toContinuousLinearMap))
      (Matrix.toLin' auditStrain).toContinuousLinearMap x :=
    ContinuousLinearMap.hasFDerivAt
      (f := (Matrix.toLin' auditStrain).toContinuousLinearMap) (x := x)
  rw [hcoeeq, hd.fderiv]
  have hcol : ∀ v : Space, ⇑((Matrix.toLin' auditStrain).toContinuousLinearMap) v =
      auditStrain.mulVec v := fun v => Matrix.toLin'_apply auditStrain v
  rw [hcol]
  simp only [basisVector, Pi.single_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `auditStrainField` is incompressible at every point (its divergence is
`tr G₀ = 0`). -/
theorem auditStrainField_incompressible (x : Space) :
    staticDivergence auditStrainField x = 0 := by
  rw [← trace_velocityGrad, auditStrainField_grad, auditStrain_incompressible]

/-- The vertical component of `auditStrainField` does not vanish: the planarity
coercivity gate fails on this field. -/
theorem auditStrainField_not_planar : ¬ IsTwoDimensionalField auditStrainField := by
  intro h
  have h1 := h.1 ![0, 0, 1]
  have h2 : auditStrainField ![0, 0, 1] 2 = -2 := by
    unfold auditStrainField
    simp [Matrix.mulVec, dotProduct, auditStrain, Fin.sum_univ_three]
  rw [h2] at h1
  norm_num at h1

/-- **Compiled boundary-condition countermodel, field form.** There exists a
pointwise-incompressible velocity field with `ω·(Sω) ≠ 0` at every point that
fails the planarity gate: the zero-stretching conclusion is a genuinely
conditional law. -/
theorem vortex_stretching_obligation_is_load_bearing :
    ∃ (u : VelocityField),
      (∀ x : Space, staticDivergence u x = 0) ∧
      (∀ x : Space, staticCurl u x ⬝ᵥ (strainAt u x).mulVec (staticCurl u x) ≠ 0) ∧
      ¬ IsTwoDimensionalField u := by
  refine ⟨auditStrainField, auditStrainField_incompressible, ?_, auditStrainField_not_planar⟩
  intro x
  have hω : staticCurl auditStrainField x = vorticityVec auditStrain := by
    rw [← vorticityVec_velocityGrad, auditStrainField_grad]
  have hS : strainAt auditStrainField x = strain auditStrain := by
    unfold strainAt
    rw [auditStrainField_grad]
  rw [hω, hS]
  exact auditStrain_stretching_ne_zero

/-! ### C. The momentum-equation obligation: typed statement + exact absence -/

/-- Where the planarity gate does hold with incompressibility, the stretching
cancels pointwise — the obligation actually consumed by
`unitCellVortexStretching_typed_obligation`. -/
theorem stretching_cancels_only_under_planarity
    (u : VelocityField) (x : Space)
    (h2d : IsTwoDimensionalField u) (hdiv : staticDivergence u x = 0) :
    staticCurl u x ⬝ᵥ (strainAt u x).mulVec (staticCurl u x) = 0 :=
  (twoD_incompressible_stretching_zero u x h2d.1 h2d.2 hdiv).2.2.2.2.1

/-- **Typed absence (exact missing construction).** A fully compiled
countermodel to the `equation` obligation itself would exhibit a `C^∞`
periodic incompressible 2D evolution whose unit-cell enstrophy strictly grows,
forcing `Z'(t) > 0 > -ν D_ω(t)` and so `¬ SatisfiesNavierStokes ν zeroForce u p`
for every smooth periodic pressure `p`: the pressure that would close the
momentum equation must satisfy `∂₀p ≡ 0` while
`∂₁p(t, x) = -(1 + 4π²ν) e^{2t} sin(2π x₀)` forces `∂₀∂₁p ≠ 0`, contradicting
Schwarz' theorem for smooth pressures. The candidate
`auditShear t x := Real.exp (2 * t) • ![0, Real.sin (2 * Real.pi * x 0), 0]`
is smooth, planar 2D, incompressible, and unit-periodic in the coordinates.
The construction recorded here as a **typed absence** is the cube-to-interval
reduction `cubeIntegral (fun x => Real.cos (2 * Real.pi * x 0) ^ 2) = 1 / 2`
(i.e. exact evaluation `unitCellEnstrophy auditShear t = π² e^{4t}` and
`unitCellVorticityDissipation auditShear t = 8 π⁴ e^{4t}`), needed to close the
negation
`¬ HasDerivAt (unitCellEnstrophy auditShear) (-1 * unitCellVorticityDissipation auditShear 1) 1`.
Compiled below is the algebraic obstruction that reduction feeds: the enstrophy
balance the shear ansatz would have to satisfy, `Z'(t) = -ν D_ω(t)` at `t = 1`,
reads `2 = -8 ν π²`, which admits **no nonnegative viscosity**. -/
theorem cm1_balance_forces_negative_viscosity :
    ¬ ∃ ν : ℝ, 0 ≤ ν ∧ (2 : ℝ) = (-8 : ℝ) * ν * Real.pi ^ 2 := by
  intro h
  obtain ⟨ν, hν, hb⟩ := h
  have h4 : (-8 : ℝ) * ν ≤ 0 := by linarith
  have hneg : (-8 : ℝ) * ν * Real.pi ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h4 (sq_nonneg Real.pi)
  linarith

end Navier.Analysis.UnifiedDimObligationAudit
