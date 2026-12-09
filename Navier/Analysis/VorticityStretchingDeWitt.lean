import Navier.Analysis.Vorticity

/-!
# 3D Strain--Vorticity DeWitt Decomposition, Sharp Vortex Stretching, and Betchov Bounds

This file develops the exact finite-dimensional algebra and pointwise differential
identities for three-dimensional velocity gradients in `Navier.Space = Fin 3 → ℝ`:

1. **Velocity-gradient strain/vorticity split and 3D DeWitt identity**:
   Using the Jacobian convention `G i j = ∂_j u_i = fderiv ℝ u x (basisVector j) i`
   (so `G.mulVec v = fderiv ℝ u x v` and `Matrix.trace G = staticDivergence u x`),
   we decompose `G = S + Ω` into symmetric strain `S = (G + Gᵀ) / 2` and
   antisymmetric vorticity tensor `Ω = (G - Gᵀ) / 2`, with vorticity vector
   `ω = (G 2 1 - G 1 2, G 0 2 - G 2 0, G 1 0 - G 0 1) = staticCurl u x`.
   We prove:
   - `frobSq G = frobSq S + (1 / 2) * ‖ω‖₂²`
   - `Ω.mulVec v = (1 / 2) • (ω ⨯₃ v)` and `⟨v, Ω v⟩ = 0`
   - `⟨ω, G ω⟩ = ⟨ω, S ω⟩` (only symmetric strain stretches vorticity)
   - `-dewitt3D S = (tr G)² - tr (G * G) - (1 / 2) * ‖ω‖₂²`, so incompressible
     flows (`tr G = 0`) lie on the nonnegative spacelike hypersurface
     `dewitt3D S = frobSq S ≥ 0`.

2. **Sharp `√(2/3)` vortex-stretching inequality with exact attainment**:
   Using the rank-1 traceless projection `P_ω = ω ωᵀ - (‖ω‖₂² / 3) I₃`, for every
   traceless `3 × 3` matrix `S` (`tr S = 0`) and every `ω : Space`:
   `(⟨ω, S ω⟩)² ≤ (2 / 3) * frobSq S * (‖ω‖₂²)²`,
   attained identically at `S = diag(2, -1, -1)`, `ω = (1, 0, 0)`, strictly
   sharper than naive Frobenius Cauchy--Schwarz (`2 / 3 < 1`).

3. **Sharp Betchov `1 / √6` cubic strain and `1 / √54` determinant inequalities**:
   For any traceless triple `l₁ + l₂ + l₃ = 0` and lifted via the real spectral
   theorem to any symmetric traceless `3 × 3` matrix `S`:
   - `tr (S³) = 3 * det S` (valid for all traceless `3 × 3` matrices)
   - `(tr (S³))² ≤ (1 / 6) * (frobSq S)³`
   - `(det S)² ≤ (1 / 54) * (frobSq S)³`
   with exact attainment at `S = diag(2, -1, -1)`.

4. **2D, orthogonal, and Beltrami zero-stretching obstructions and enstrophy bridge**:
   We connect directly to `Navier.Analysis.Vorticity.staticCurl`,
   `Navier.Analysis.Vorticity.vorticity`, and `officialEuclideanNorm`, proving
   exact zero vortex stretching for 2D incompressible flows, orthogonal
   strain--vorticity configurations, and constant-speed Beltrami flows, together
   with exact advection--stretching cancellation for constant-factor Beltrami flows
   and the sharp pointwise `√(2/3)` enstrophy-production bound.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace Navier.Analysis.VorticityStretchingDeWitt

open Navier
open Navier.Analysis.OfficialABEncoding
open Navier.Analysis.Vorticity

/-! ## Section 1: Strain--Vorticity Decomposition and 3D DeWitt Metric -/

/-- Symmetric strain-rate tensor `S = (G + Gᵀ) / 2` of a 3×3 velocity gradient `G`. -/
def strain (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (G + Gᵀ)

/-- Antisymmetric vorticity (rotation-rate) tensor `Ω = (G - Gᵀ) / 2`. -/
def vorticityTensor (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (G - Gᵀ)

/-- Axial vorticity vector associated to the Jacobian `G i j = ∂_j u_i`:
`ω = (∂₁ u₂ - ∂₂ u₁, ∂₂ u₀ - ∂₀ u₂, ∂₀ u₁ - ∂₁ u₀)`. -/
def vorticityVec (G : Matrix (Fin 3) (Fin 3) ℝ) : Space :=
  ![G 2 1 - G 1 2, G 0 2 - G 2 0, G 1 0 - G 0 1]

/-- Frobenius inner product on 3×3 real matrices. -/
def frobInner (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

/-- Squared Frobenius norm of a 3×3 real matrix. -/
def frobSq (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2

/-- Squared Euclidean norm `‖v‖₂² = v ⬝ᵥ v` on `Space = Fin 3 → ℝ`. -/
def euclidSq (v : Space) : ℝ :=
  v ⬝ᵥ v

/-- 3D DeWitt quadratic form `G^{ijkl} A_{ij} A_{kl} = ‖A‖_F² - (tr A)²`. -/
def dewitt3D (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  frobSq A - (Matrix.trace A) ^ 2

theorem frobSq_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem euclidSq_nonneg (v : Space) : 0 ≤ euclidSq v := by
  simp only [euclidSq, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

theorem euclidSq_eq_sum_sq (v : Space) :
    euclidSq v = ∑ i : Fin 3, (v i) ^ 2 := by
  simp only [euclidSq, dotProduct, pow_two]

theorem euclidSq_eq_officialEuclideanNorm_sq (v : Space) :
    euclidSq v = officialEuclideanNorm v ^ 2 := by
  rw [officialEuclideanNorm_eq_sqrt_sum_sq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [euclidSq_eq_sum_sq, sq_abs]

theorem strain_transpose (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (strain G)ᵀ = strain G := by
  ext i j
  simp [strain]
  ring

theorem strain_isHermitian (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (strain G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact strain_transpose G

theorem vorticityTensor_transpose (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (vorticityTensor G)ᵀ = -vorticityTensor G := by
  ext i j
  simp [vorticityTensor]
  ring

theorem trace_strain (G : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace (strain G) = Matrix.trace G := by
  simp only [strain, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

theorem trace_vorticityTensor (G : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace (vorticityTensor G) = 0 := by
  simp only [vorticityTensor, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- Exact decomposition of any 3×3 velocity gradient into symmetric strain plus
antisymmetric vorticity tensor: `G = S + Ω`. -/
theorem grad_eq_strain_add_vorticity (G : Matrix (Fin 3) (Fin 3) ℝ) :
    G = strain G + vorticityTensor G := by
  ext i j
  simp [strain, vorticityTensor]
  ring

/-- Symmetric strain and antisymmetric vorticity are Frobenius-orthogonal. -/
theorem strain_vorticity_orthogonal (G : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, strain G i j * vorticityTensor G i j = 0 := by
  simp only [strain, vorticityTensor, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

theorem frobInner_strain_vorticity (G : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (strain G) (vorticityTensor G) = 0 :=
  strain_vorticity_orthogonal G

/-- The squared Frobenius norm of the antisymmetric vorticity tensor is exactly
half the squared Euclidean norm of the vorticity vector. -/
theorem frobSq_vorticityTensor_eq (G : Matrix (Fin 3) (Fin 3) ℝ) :
    frobSq (vorticityTensor G) = (1 / 2 : ℝ) * euclidSq (vorticityVec G) := by
  simp only [frobSq, vorticityTensor, euclidSq, vorticityVec, dotProduct,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Exact Pythagorean split of the squared velocity-gradient norm into strain
and enstrophy density: `‖G‖_F² = ‖S‖_F² + (1/2) ‖ω‖₂²`. -/
theorem frobSq_grad_eq (G : Matrix (Fin 3) (Fin 3) ℝ) :
    frobSq G = frobSq (strain G) + (1 / 2 : ℝ) * euclidSq (vorticityVec G) := by
  simp only [frobSq, strain, euclidSq, vorticityVec, dotProduct,
    Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Same Pythagorean split expressed in terms of Fefferman's `officialEuclideanNorm`. -/
theorem frobSq_grad_eq_officialNorm (G : Matrix (Fin 3) (Fin 3) ℝ) :
    frobSq G = frobSq (strain G) + (1 / 2 : ℝ) * officialEuclideanNorm (vorticityVec G) ^ 2 := by
  rw [← euclidSq_eq_officialEuclideanNorm_sq]
  exact frobSq_grad_eq G

/-- Exact cross-product action of the antisymmetric vorticity tensor:
`Ω v = (1 / 2) (ω ×₃ v)`. -/
theorem vorticity_tensor_action (G : Matrix (Fin 3) (Fin 3) ℝ) (v : Space) :
    (vorticityTensor G).mulVec v = (1 / 2 : ℝ) • (vorticityVec G ⨯₃ v) := by
  ext i
  fin_cases i <;>
  · simp only [Matrix.mulVec, dotProduct, vorticityTensor, vorticityVec, crossProduct,
      LinearMap.mk₂_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    ring

/-- The antisymmetric vorticity tensor performs zero stretching on every vector. -/
theorem vorticity_tensor_quad_zero (G : Matrix (Fin 3) (Fin 3) ℝ) (v : Space) :
    v ⬝ᵥ (vorticityTensor G).mulVec v = 0 := by
  simp only [Matrix.mulVec, dotProduct, vorticityTensor, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- For any vector `v`, its quadratic stretching by `G` depends only on the
symmetric strain `S`. -/
theorem quad_grad_eq_strain_only (G : Matrix (Fin 3) (Fin 3) ℝ) (v : Space) :
    v ⬝ᵥ G.mulVec v = v ⬝ᵥ (strain G).mulVec v := by
  conv_lhs => rw [grad_eq_strain_add_vorticity G]
  rw [Matrix.add_mulVec, dotProduct_add, vorticity_tensor_quad_zero, add_zero]

/-- Only the symmetric strain stretches vorticity: `⟨ω, G ω⟩ = ⟨ω, S ω⟩`. -/
theorem stretching_eq_strain_only (G : Matrix (Fin 3) (Fin 3) ℝ) :
    vorticityVec G ⬝ᵥ G.mulVec (vorticityVec G) =
      vorticityVec G ⬝ᵥ (strain G).mulVec (vorticityVec G) :=
  quad_grad_eq_strain_only G (vorticityVec G)

/-- Okubo--Weiss / pressure-Poisson algebraic identity:
`tr (G²) = ‖S‖_F² - (1 / 2) ‖ω‖₂²`. -/
theorem trace_grad_sq_eq (G : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace (G * G) = frobSq (strain G) - (1 / 2 : ℝ) * euclidSq (vorticityVec G) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, frobSq, strain, euclidSq,
    vorticityVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- 3D DeWitt--curl splitting identity (the exact algebraic twin of the 3+1
ADM momentum/Hamiltonian curl identity):
`-dewitt3D S = (tr G)² - tr (G²) - (1 / 2) ‖ω‖₂²`. -/
theorem dewitt3D_strain_eq_curl_split (G : Matrix (Fin 3) (Fin 3) ℝ) :
    -dewitt3D (strain G) =
      (Matrix.trace G) ^ 2 - Matrix.trace (G * G) - (1 / 2 : ℝ) * euclidSq (vorticityVec G) := by
  rw [dewitt3D, trace_strain, trace_grad_sq_eq]
  ring

/-- Every incompressible velocity gradient (`tr G = 0`) places its strain on the
spacelike traceless hypersurface where the 3D DeWitt form equals the squared
Frobenius norm. -/
theorem dewitt3D_strain_incompressible (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hdiv : Matrix.trace G = 0) :
    dewitt3D (strain G) = frobSq (strain G) := by
  rw [dewitt3D, trace_strain, hdiv]
  ring

/-- Incompressibility implies nonnegativity of the 3D DeWitt form on strain. -/
theorem dewitt3D_strain_nonneg_of_incompressible (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hdiv : Matrix.trace G = 0) :
    0 ≤ dewitt3D (strain G) := by
  rw [dewitt3D_strain_incompressible G hdiv]
  exact frobSq_nonneg (strain G)

/-! ## Section 2: Sharp `√(2/3)` Vortex-Stretching Inequality -/

/-- Rank-1 traceless projection `P_ω = ω ωᵀ - (‖ω‖₂² / 3) I₃`. -/
def tracelessOuter (ω : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ω i * ω j - if i = j then euclidSq ω / 3 else 0

theorem tracelessOuter_transpose (ω : Space) :
    (tracelessOuter ω)ᵀ = tracelessOuter ω := by
  ext i j
  simp only [Matrix.transpose_apply, tracelessOuter, Matrix.of_apply, eq_comm, mul_comm]

theorem trace_tracelessOuter (ω : Space) :
    Matrix.trace (tracelessOuter ω) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, tracelessOuter, Matrix.of_apply,
    ↓reduceIte, euclidSq, dotProduct, Fin.sum_univ_three]
  ring

/-- For any traceless matrix `S`, the quadratic form `⟨ω, S ω⟩` is exact
Frobenius pairing with `tracelessOuter ω`. -/
theorem frobInner_tracelessOuter (S : Matrix (Fin 3) (Fin 3) ℝ) (ω : Space)
    (htr : Matrix.trace S = 0) :
    frobInner S (tracelessOuter ω) = ω ⬝ᵥ S.mulVec ω := by
  have htr' : S 0 0 + S 1 1 + S 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using htr
  simp only [frobInner, tracelessOuter, Matrix.of_apply, Matrix.mulVec, dotProduct,
    euclidSq, Fin.sum_univ_three, ↓reduceIte,
    show ((0 : Fin 3) = 1) ↔ False by decide,
    show ((0 : Fin 3) = 2) ↔ False by decide,
    show ((1 : Fin 3) = 0) ↔ False by decide,
    show ((1 : Fin 3) = 2) ↔ False by decide,
    show ((2 : Fin 3) = 0) ↔ False by decide,
    show ((2 : Fin 3) = 1) ↔ False by decide]
  linear_combination -(ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) / 3 * htr'

/-- Exact squared Frobenius norm of the traceless outer projection:
`‖ω ωᵀ - (‖ω‖₂² / 3) I₃‖_F² = (2 / 3) ‖ω‖₂⁴`. -/
theorem frobSq_tracelessOuter (ω : Space) :
    frobSq (tracelessOuter ω) = (2 / 3 : ℝ) * (euclidSq ω) ^ 2 := by
  simp only [frobSq, tracelessOuter, Matrix.of_apply, euclidSq, dotProduct,
    Fin.sum_univ_three, ↓reduceIte,
    show ((0 : Fin 3) = 1) ↔ False by decide,
    show ((0 : Fin 3) = 2) ↔ False by decide,
    show ((1 : Fin 3) = 0) ↔ False by decide,
    show ((1 : Fin 3) = 2) ↔ False by decide,
    show ((2 : Fin 3) = 0) ↔ False by decide,
    show ((2 : Fin 3) = 1) ↔ False by decide]
  ring

/-- Frobenius Cauchy--Schwarz inequality on 3×3 real matrices. -/
theorem frobInner_sq_le (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (frobInner A B) ^ 2 ≤ frobSq A * frobSq B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  simpa only [frobInner, frobSq, Fintype.sum_prod_type] using hcs

/-- Sharp `√(2/3)` vortex-stretching inequality (squared form):
for every traceless 3×3 real matrix `S` and every `ω : Space`,
`(⟨ω, S ω⟩)² ≤ (2 / 3) * ‖S‖_F² * (‖ω‖₂²)²`.
This holds without invoking the spectral theorem via Cauchy--Schwarz against
`tracelessOuter ω`. -/
theorem vortex_stretching_sharp_sq (S : Matrix (Fin 3) (Fin 3) ℝ) (ω : Space)
    (htr : Matrix.trace S = 0) :
    (ω ⬝ᵥ S.mulVec ω) ^ 2 ≤ (2 / 3 : ℝ) * frobSq S * (euclidSq ω) ^ 2 := by
  rw [← frobInner_tracelessOuter S ω htr]
  calc
    (frobInner S (tracelessOuter ω)) ^ 2
        ≤ frobSq S * frobSq (tracelessOuter ω) := frobInner_sq_le S (tracelessOuter ω)
    _ = frobSq S * ((2 / 3 : ℝ) * (euclidSq ω) ^ 2) := by rw [frobSq_tracelessOuter]
    _ = (2 / 3 : ℝ) * frobSq S * (euclidSq ω) ^ 2 := by ring

/-- Sharp `√(2/3)` vortex-stretching inequality in absolute-value form. -/
theorem vortex_stretching_sharp_abs (S : Matrix (Fin 3) (Fin 3) ℝ) (ω : Space)
    (htr : Matrix.trace S = 0) :
    |ω ⬝ᵥ S.mulVec ω| ≤ Real.sqrt (2 / 3) * Real.sqrt (frobSq S) * euclidSq ω := by
  have hS : 0 ≤ frobSq S := frobSq_nonneg S
  have hω : 0 ≤ euclidSq ω := euclidSq_nonneg ω
  have hrhs : 0 ≤ Real.sqrt (2 / 3) * Real.sqrt (frobSq S) * euclidSq ω := by positivity
  rw [← Real.sqrt_sq_eq_abs]
  calc
    Real.sqrt ((ω ⬝ᵥ S.mulVec ω) ^ 2)
        ≤ Real.sqrt ((2 / 3 : ℝ) * frobSq S * (euclidSq ω) ^ 2) :=
      Real.sqrt_le_sqrt (vortex_stretching_sharp_sq S ω htr)
    _ = Real.sqrt ((Real.sqrt (2 / 3) * Real.sqrt (frobSq S) * euclidSq ω) ^ 2) := by
      congr 1
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.sq_sqrt hS]
    _ = Real.sqrt (2 / 3) * Real.sqrt (frobSq S) * euclidSq ω :=
      Real.sqrt_sq hrhs

/-- Sharp `√(2/3)` vortex-stretching inequality using `officialEuclideanNorm`. -/
theorem vortex_stretching_sharp_officialNorm (S : Matrix (Fin 3) (Fin 3) ℝ) (ω : Space)
    (htr : Matrix.trace S = 0) :
    |ω ⬝ᵥ S.mulVec ω| ≤
      Real.sqrt (2 / 3) * Real.sqrt (frobSq S) * officialEuclideanNorm ω ^ 2 := by
  rw [← euclidSq_eq_officialEuclideanNorm_sq]
  exact vortex_stretching_sharp_abs S ω htr

/-- Exact attainment witness: symmetric traceless `S = diag(2, -1, -1)` aligned
with `ω = (1, 0, 0)` attains `(⟨ω, S ω⟩)² = (2/3) ‖S‖_F² ‖ω‖₂⁴ = 4`. -/
def extremalStrain : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(2 : ℝ), -1, -1]

def extremalVorticity : Space :=
  ![(1 : ℝ), 0, 0]

theorem vortex_stretching_sharp_attained :
    extremalStrainᵀ = extremalStrain ∧
    Matrix.trace extremalStrain = 0 ∧
    extremalVorticity ⬝ᵥ extremalStrain.mulVec extremalVorticity = 2 ∧
    (extremalVorticity ⬝ᵥ extremalStrain.mulVec extremalVorticity) ^ 2 =
      (2 / 3 : ℝ) * frobSq extremalStrain * (euclidSq extremalVorticity) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [extremalStrain, Matrix.diagonal]
  · simp [extremalStrain, Matrix.trace, Fin.sum_univ_three]
    norm_num
  · simp [extremalStrain, extremalVorticity, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [extremalStrain, extremalVorticity, frobSq, euclidSq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    norm_num

/-- The sharp factor `√(2/3)` strictly improves upon naive Frobenius Cauchy--Schwarz
(`1`), both as a constant and on every nontrivial `(S, ω)` pair. -/
theorem vortex_stretching_strictly_sharper_than_naive :
    (2 / 3 : ℝ) < 1 ∧ Real.sqrt (2 / 3) < 1 := by
  refine ⟨by norm_num, ?_⟩
  calc
    Real.sqrt (2 / 3) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 1 := Real.sqrt_one

theorem vortex_stretching_strict_improvement_nonzero
    (S : Matrix (Fin 3) (Fin 3) ℝ) (ω : Space)
    (hS : 0 < frobSq S) (hω : 0 < euclidSq ω) :
    (2 / 3 : ℝ) * frobSq S * (euclidSq ω) ^ 2 < frobSq S * (euclidSq ω) ^ 2 := by
  have hpos : 0 < frobSq S * (euclidSq ω) ^ 2 := by positivity
  nlinarith

/-! ## Section 3: Sharp Betchov `1 / √6` Cubic Strain and Determinant Inequalities -/

/-- For any zero-sum real triple, `l₁³ + l₂³ + l₃³ = 3 l₁ l₂ l₃`. -/
theorem cubic_sum_eq_three_prod (l₁ l₂ l₃ : ℝ) (h : l₁ + l₂ + l₃ = 0) :
    l₁ ^ 3 + l₂ ^ 3 + l₃ ^ 3 = 3 * (l₁ * l₂ * l₃) := by
  have h3 : l₃ = -(l₁ + l₂) := by linarith
  subst h3
  ring

/-- For any zero-sum real triple, `l₁² + l₂² + l₃² = -2 (l₁ l₂ + l₂ l₃ + l₃ l₁)`. -/
theorem sq_sum_eq_neg_two_e2 (l₁ l₂ l₃ : ℝ) (h : l₁ + l₂ + l₃ = 0) :
    l₁ ^ 2 + l₂ ^ 2 + l₃ ^ 2 = -2 * (l₁ * l₂ + l₂ * l₃ + l₃ * l₁) := by
  have h3 : l₃ = -(l₁ + l₂) := by linarith
  subst h3
  ring

/-- Exact sum-of-squares factorization underlying the sharp Betchov inequality. -/
theorem betchov_cubic_sos_identity (l₁ l₂ : ℝ) :
    (1 / 6 : ℝ) * (l₁ ^ 2 + l₂ ^ 2 + (-(l₁ + l₂)) ^ 2) ^ 3 -
      (l₁ ^ 3 + l₂ ^ 3 + (-(l₁ + l₂)) ^ 3) ^ 2 =
    (1 / 3 : ℝ) * ((2 * l₁ + l₂) * (l₁ + 2 * l₂) * (l₁ - l₂)) ^ 2 := by
  ring

/-- Sharp Betchov cubic inequality for any zero-sum real triple:
`(l₁³ + l₂³ + l₃³)² ≤ (1 / 6) * (l₁² + l₂² + l₃²)³`. -/
theorem betchov_cubic_sharp_sq (l₁ l₂ l₃ : ℝ) (h : l₁ + l₂ + l₃ = 0) :
    (l₁ ^ 3 + l₂ ^ 3 + l₃ ^ 3) ^ 2 ≤
      (1 / 6 : ℝ) * (l₁ ^ 2 + l₂ ^ 2 + l₃ ^ 2) ^ 3 := by
  have h3 : l₃ = -(l₁ + l₂) := by linarith
  subst h3
  have hid := betchov_cubic_sos_identity l₁ l₂
  nlinarith [sq_nonneg ((2 * l₁ + l₂) * (l₁ + 2 * l₂) * (l₁ - l₂))]

/-- Sharp Betchov determinant inequality for any zero-sum real triple:
`(l₁ l₂ l₃)² ≤ (1 / 54) * (l₁² + l₂² + l₃²)³`. -/
theorem betchov_det_sharp_sq (l₁ l₂ l₃ : ℝ) (h : l₁ + l₂ + l₃ = 0) :
    (l₁ * l₂ * l₃) ^ 2 ≤
      (1 / 54 : ℝ) * (l₁ ^ 2 + l₂ ^ 2 + l₃ ^ 2) ^ 3 := by
  have hcub := betchov_cubic_sharp_sq l₁ l₂ l₃ h
  rw [cubic_sum_eq_three_prod l₁ l₂ l₃ h] at hcub
  nlinarith

/-- Exact attainment of both Betchov bounds at the axisymmetric straining triple
`(2, -1, -1)`. -/
theorem betchov_sharp_attained :
    (2 : ℝ) + (-1) + (-1) = 0 ∧
    ((2 : ℝ) ^ 3 + (-1) ^ 3 + (-1) ^ 3) ^ 2 =
      (1 / 6 : ℝ) * ((2 : ℝ) ^ 2 + (-1) ^ 2 + (-1) ^ 2) ^ 3 ∧
    ((2 : ℝ) * (-1) * (-1)) ^ 2 =
      (1 / 54 : ℝ) * ((2 : ℝ) ^ 2 + (-1) ^ 2 + (-1) ^ 2) ^ 3 := by
  norm_num

/-- For EVERY traceless 3×3 real matrix `A` (symmetric or not),
`tr (A³) = 3 * det A`. -/
theorem trace_cube_eq_three_det_of_trace_zero (A : Matrix (Fin 3) (Fin 3) ℝ)
    (htr : Matrix.trace A = 0) :
    Matrix.trace (A * A * A) = 3 * Matrix.det A := by
  have htr' : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using htr
  have h22 : A 2 2 = -(A 0 0 + A 1 1) := by linarith
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.det_fin_three,
    Fin.sum_univ_three]
  rw [h22]
  ring

/-- For a symmetric 3×3 real matrix `S`, `frobSq S = tr (S²)`. -/
theorem frobSq_eq_trace_sq_of_symm (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) :
    frobSq S = Matrix.trace (S * S) := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : S j i = S i j := congrFun (congrFun hS i) j
  rw [hij, sq]

/-- For a symmetric 3×3 real matrix `S`, its squared Frobenius norm equals the
sum of squares of its real eigenvalues. -/
theorem frobSq_eq_sum_eigenvalues_sq (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) :
    let hH : S.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hS
    frobSq S = ∑ i : Fin 3, (hH.eigenvalues i) ^ 2 := by
  intro hH
  rw [frobSq_eq_trace_sq_of_symm S hS]
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal hH.eigenvalues
  have hspec : S = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hS2 : S * S = U * (D * D) * star U := by
    calc
      S * S = (U * D * star U) * (U * D * star U) := by rw [hspec]
      _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hS2, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag_apply,
    Matrix.diagonal_apply_eq, pow_two]

/-- Matrix-level sharp Betchov determinant bound for every symmetric traceless
3×3 real matrix: `(det S)² ≤ (1 / 54) * (‖S‖_F²)³`. -/
theorem matrix_betchov_det_sharp_sq (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : Sᵀ = S) (htr : Matrix.trace S = 0) :
    (Matrix.det S) ^ 2 ≤ (1 / 54 : ℝ) * (frobSq S) ^ 3 := by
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
  rw [hdet, hfrob]
  exact betchov_det_sharp_sq (hH.eigenvalues 0) (hH.eigenvalues 1) (hH.eigenvalues 2) hsum

/-- Matrix-level sharp Betchov cubic strain bound for every symmetric traceless
3×3 real matrix: `(tr (S³))² ≤ (1 / 6) * (‖S‖_F²)³`. -/
theorem matrix_betchov_cubic_sharp_sq (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : Sᵀ = S) (htr : Matrix.trace S = 0) :
    (Matrix.trace (S * S * S)) ^ 2 ≤ (1 / 6 : ℝ) * (frobSq S) ^ 3 := by
  rw [trace_cube_eq_three_det_of_trace_zero S htr]
  have hdet := matrix_betchov_det_sharp_sq S hS htr
  nlinarith

/-- Matrix-level sharp Betchov cubic bound in absolute-value form:
`|tr (S³)| ≤ (1 / √6) * ‖S‖_F³`. -/
theorem matrix_betchov_cubic_sharp_abs (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : Sᵀ = S) (htr : Matrix.trace S = 0) :
    |Matrix.trace (S * S * S)| ≤ (1 / Real.sqrt 6) * (Real.sqrt (frobSq S)) ^ 3 := by
  have hSn : 0 ≤ frobSq S := frobSq_nonneg S
  have hrhs : 0 ≤ (1 / Real.sqrt 6) * (Real.sqrt (frobSq S)) ^ 3 := by positivity
  rw [← Real.sqrt_sq_eq_abs]
  calc
    Real.sqrt ((Matrix.trace (S * S * S)) ^ 2)
        ≤ Real.sqrt ((1 / 6 : ℝ) * (frobSq S) ^ 3) :=
      Real.sqrt_le_sqrt (matrix_betchov_cubic_sharp_sq S hS htr)
    _ = Real.sqrt (((1 / Real.sqrt 6) * (Real.sqrt (frobSq S)) ^ 3) ^ 2) := by
      congr 1
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
        ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hSn]
    _ = (1 / Real.sqrt 6) * (Real.sqrt (frobSq S)) ^ 3 := Real.sqrt_sq hrhs

/-- Exact matrix-level attainment of the sharp Betchov cubic and determinant
bounds at `extremalStrain = diag(2, -1, -1)`. -/
theorem matrix_betchov_sharp_attained :
    extremalStrainᵀ = extremalStrain ∧
    Matrix.trace extremalStrain = 0 ∧
    (Matrix.trace (extremalStrain * extremalStrain * extremalStrain)) ^ 2 =
      (1 / 6 : ℝ) * (frobSq extremalStrain) ^ 3 ∧
    (Matrix.det extremalStrain) ^ 2 =
      (1 / 54 : ℝ) * (frobSq extremalStrain) ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (vortex_stretching_sharp_attained).1
  · exact (vortex_stretching_sharp_attained).2.1
  · simp [extremalStrain, frobSq, Matrix.trace, Matrix.diagonal_mul_diagonal, Fin.sum_univ_three]
    norm_num
  · simp [extremalStrain, frobSq, Matrix.det_diagonal, Fin.prod_univ_three, Fin.sum_univ_three]
    norm_num

/-! ## Section 4: Bridge to `Navier.Analysis.Vorticity`, 2D/Beltrami Obstructions & Enstrophy -/

/-- Pointwise Jacobian matrix `G i j = ∂_j u_i = fderiv ℝ u x (basisVector j) i`
of a velocity field `u : VelocityField` at `x : Space`. -/
def velocityGrad (u : VelocityField) (x : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => fderiv ℝ u x (basisVector j) i

/-- Pointwise symmetric strain tensor of `u` at `x`. -/
def strainAt (u : VelocityField) (x : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  strain (velocityGrad u x)

/-- Pointwise antisymmetric vorticity tensor of `u` at `x`. -/
def vorticityTensorAt (u : VelocityField) (x : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  vorticityTensor (velocityGrad u x)

/-- Standard basis expansion of a vector in `Space = Fin 3 → ℝ`. -/
theorem space_eq_sum_basis (v : Space) :
    v = ∑ j : Fin 3, v j • basisVector j := by
  ext i
  fin_cases i <;>
    simp [basisVector, Pi.single_apply]

/-- The Jacobian matrix `velocityGrad u x` represents the Fréchet derivative
`fderiv ℝ u x` in standard coordinates. -/
theorem velocityGrad_mulVec (u : VelocityField) (x v : Space) :
    (velocityGrad u x).mulVec v = fderiv ℝ u x v := by
  conv_rhs => rw [space_eq_sum_basis v]
  rw [map_sum]
  ext i
  simp only [Matrix.mulVec, dotProduct, velocityGrad, Matrix.of_apply,
    Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The trace of `velocityGrad u x` is literally `Navier.staticDivergence u x`. -/
theorem trace_velocityGrad (u : VelocityField) (x : Space) :
    Matrix.trace (velocityGrad u x) = staticDivergence u x := by
  rfl

/-- The axial vorticity vector of `velocityGrad u x` is literally
`Navier.Analysis.Vorticity.staticCurl u x`. -/
theorem vorticityVec_velocityGrad (u : VelocityField) (x : Space) :
    vorticityVec (velocityGrad u x) = staticCurl u x := by
  ext i
  fin_cases i <;>
  · simp [vorticityVec, velocityGrad, staticCurl, basisVector, crossProduct, Pi.single_apply]

/-- Time-dependent version: `vorticityVec (velocityGrad (u t) x) = vorticity u t x`. -/
theorem vorticityVec_velocityGrad_evolution (u : VelocityEvolution) (t : ℝ) (x : Space) :
    vorticityVec (velocityGrad (u t) x) = vorticity u t x :=
  vorticityVec_velocityGrad (u t) x

/-- Pointwise vortex stretching `⟨ω, (∇u) ω⟩` depends only on the symmetric strain
tensor `strainAt u x`. -/
theorem pointwise_stretching_eq_strain (u : VelocityField) (x : Space) :
    staticCurl u x ⬝ᵥ fderiv ℝ u x (staticCurl u x) =
      staticCurl u x ⬝ᵥ (strainAt u x).mulVec (staticCurl u x) := by
  rw [← vorticityVec_velocityGrad u x, ← velocityGrad_mulVec u x]
  exact stretching_eq_strain_only (velocityGrad u x)

/-- Pointwise DeWitt and gradient-norm identities for an incompressible velocity
field at `x`. -/
theorem pointwise_dewitt_incompressible (u : VelocityField) (x : Space)
    (hdiv : staticDivergence u x = 0) :
    dewitt3D (strainAt u x) = frobSq (strainAt u x) ∧
    0 ≤ dewitt3D (strainAt u x) ∧
    frobSq (velocityGrad u x) =
      frobSq (strainAt u x) + (1 / 2 : ℝ) * officialEuclideanNorm (staticCurl u x) ^ 2 ∧
    Matrix.trace (velocityGrad u x * velocityGrad u x) =
      frobSq (strainAt u x) - (1 / 2 : ℝ) * officialEuclideanNorm (staticCurl u x) ^ 2 := by
  have htr : Matrix.trace (velocityGrad u x) = 0 := by
    rw [trace_velocityGrad]
    exact hdiv
  refine ⟨dewitt3D_strain_incompressible _ htr,
    dewitt3D_strain_nonneg_of_incompressible _ htr, ?_, ?_⟩
  · simpa [strainAt, vorticityVec_velocityGrad] using
      frobSq_grad_eq_officialNorm (velocityGrad u x)
  · simpa [strainAt, vorticityVec_velocityGrad, euclidSq_eq_officialEuclideanNorm_sq] using
      trace_grad_sq_eq (velocityGrad u x)

/-- Sharp pointwise `√(2/3)` enstrophy-production / vortex-stretching bound
for any incompressible velocity field `u` at `x`. -/
theorem enstrophy_production_sharp_bound (u : VelocityField) (x : Space)
    (hdiv : staticDivergence u x = 0) :
    |staticCurl u x ⬝ᵥ fderiv ℝ u x (staticCurl u x)| ≤
      Real.sqrt (2 / 3) * Real.sqrt (frobSq (strainAt u x)) *
        officialEuclideanNorm (staticCurl u x) ^ 2 := by
  rw [pointwise_stretching_eq_strain]
  have htr : Matrix.trace (strainAt u x) = 0 := by
    rw [strainAt, trace_strain, trace_velocityGrad]
    exact hdiv
  exact vortex_stretching_sharp_officialNorm (strainAt u x) (staticCurl u x) htr

/-- Sharp pointwise `√(2/3)` enstrophy-production bound for a time-dependent
`VelocityEvolution` at `(t, x)`. -/
theorem evolution_enstrophy_production_sharp_bound (u : VelocityEvolution) (t : ℝ) (x : Space)
    (hdiv : divergence u t x = 0) :
    |vorticity u t x ⬝ᵥ spatialDerivative u t x (vorticity u t x)| ≤
      Real.sqrt (2 / 3) * Real.sqrt (frobSq (strainAt (u t) x)) *
        officialEuclideanNorm (vorticity u t x) ^ 2 :=
  enstrophy_production_sharp_bound (u t) x hdiv

/-- Pointwise Betchov cubic and determinant bounds on the strain tensor of any
incompressible velocity field. -/
theorem pointwise_betchov_bounds (u : VelocityField) (x : Space)
    (hdiv : staticDivergence u x = 0) :
    (Matrix.trace (strainAt u x * strainAt u x * strainAt u x)) ^ 2 ≤
      (1 / 6 : ℝ) * (frobSq (strainAt u x)) ^ 3 ∧
    (Matrix.det (strainAt u x)) ^ 2 ≤
      (1 / 54 : ℝ) * (frobSq (strainAt u x)) ^ 3 := by
  have hS : (strainAt u x)ᵀ = strainAt u x := strain_transpose (velocityGrad u x)
  have htr : Matrix.trace (strainAt u x) = 0 := by
    rw [strainAt, trace_strain, trace_velocityGrad]
    exact hdiv
  exact ⟨matrix_betchov_cubic_sharp_sq _ hS htr, matrix_betchov_det_sharp_sq _ hS htr⟩

/-- Matrix-level 2D incompressible zero-stretching theorem:
when `u₃ = 0`, `∂₃ u = 0`, and `∂₁ u₁ + ∂₂ u₂ = 0`, vorticity is purely
vertical `ω = (0, 0, ω₃)`, `S 2 2 = 0`, and vortex stretching vanishes identically. -/
theorem twoD_incompressible_stretching_zero_matrix (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hu3_0 : G 2 0 = 0) (hu3_1 : G 2 1 = 0)
    (hd3_0 : G 0 2 = 0) (hd3_1 : G 1 2 = 0) (hd3_2 : G 2 2 = 0)
    (_hdiv2d : G 0 0 + G 1 1 = 0) :
    vorticityVec G = ![0, 0, G 1 0 - G 0 1] ∧
    strain G 2 2 = 0 ∧
    G.mulVec (vorticityVec G) = 0 ∧
    vorticityVec G ⬝ᵥ (strain G).mulVec (vorticityVec G) = 0 ∧
    vorticityVec G ⬝ᵥ G.mulVec (vorticityVec G) = 0 := by
  have hω : vorticityVec G = ![0, 0, G 1 0 - G 0 1] := by
    ext i
    fin_cases i <;>
      simp [vorticityVec, hu3_0, hu3_1, hd3_0, hd3_1]
  have hS22 : strain G 2 2 = 0 := by
    simp [strain, hd3_2]
  have hGω : G.mulVec (vorticityVec G) = 0 := by
    rw [hω]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hd3_0, hd3_1, hd3_2]
  have hquadG : vorticityVec G ⬝ᵥ G.mulVec (vorticityVec G) = 0 := by
    rw [hGω, dotProduct_zero]
  have hquadS : vorticityVec G ⬝ᵥ (strain G).mulVec (vorticityVec G) = 0 := by
    rw [← stretching_eq_strain_only G, hquadG]
  exact ⟨hω, hS22, hGω, hquadS, hquadG⟩

/-- A planar field (`u₃ ≡ 0`) has vanishing third component of its Fréchet derivative. -/
theorem fderiv_third_component_zero_of_planar (u : VelocityField) (x v : Space)
    (hu3 : ∀ y : Space, u y 2 = 0) :
    fderiv ℝ u x v 2 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ u x
  · have hcomp :
        HasFDerivAt (fun y : Space => u y 2)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).comp
            (fderiv ℝ u x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).hasFDerivAt.comp
        x hdiff.hasFDerivAt
    have hconst : HasFDerivAt (fun y : Space => u y 2) (0 : Space →L[ℝ] ℝ) x := by
      have heq : (fun y : Space => u y 2) = fun _ => (0 : ℝ) := funext hu3
      rw [heq]
      exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
    have huniq := hcomp.unique hconst
    exact congrArg (fun L : Space →L[ℝ] ℝ => L v) huniq
  · rw [fderiv_zero_of_not_differentiableAt hdiff]
    simp

/-- A `z`-invariant field has vanishing Fréchet derivative along `basisVector 2`. -/
theorem fderiv_third_dir_zero_of_z_indep (u : VelocityField) (x : Space)
    (hz : ∀ (y : Space) (s : ℝ), u (y + s • basisVector 2) = u y) :
    fderiv ℝ u x (basisVector 2) = 0 := by
  by_cases hdiff : DifferentiableAt ℝ u x
  · have hline : HasDerivAt (fun s : ℝ => x + s • basisVector 2) (basisVector 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVector 2)).const_add x
    have hdiff' : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • basisVector 2) := by
      simpa using hdiff.hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => u (x + s • basisVector 2))
        (fderiv ℝ u x (basisVector 2)) 0 :=
      hdiff'.comp_hasDerivAt (0 : ℝ) hline
    have hconst : HasDerivAt (fun s : ℝ => u (x + s • basisVector 2)) 0 0 := by
      have heq : (fun s : ℝ => u (x + s • basisVector 2)) = fun _ => u x := funext (hz x)
      rw [heq]
      exact hasDerivAt_const (0 : ℝ) (u x)
    exact hcomp.unique hconst
  · rw [fderiv_zero_of_not_differentiableAt hdiff]
    simp

/-- Field-level 2D incompressible zero-stretching theorem:
if a velocity field has `u₃ ≡ 0`, is translation-invariant in `x₃`, and is
incompressible at `x`, then `staticCurl u x` is purely vertical,
`strainAt u x 2 2 = 0`, the stretching vector `(ω · ∇) u` vanishes, and the
enstrophy production `⟨ω, (∇u) ω⟩ = ⟨ω, S ω⟩` is identically zero. -/
theorem twoD_incompressible_stretching_zero (u : VelocityField) (x : Space)
    (hu3 : ∀ y : Space, u y 2 = 0)
    (hz : ∀ (y : Space) (s : ℝ), u (y + s • basisVector 2) = u y)
    (hdiv : staticDivergence u x = 0) :
    staticCurl u x 0 = 0 ∧
    staticCurl u x 1 = 0 ∧
    strainAt u x 2 2 = 0 ∧
    fderiv ℝ u x (staticCurl u x) = 0 ∧
    staticCurl u x ⬝ᵥ (strainAt u x).mulVec (staticCurl u x) = 0 ∧
    staticCurl u x ⬝ᵥ fderiv ℝ u x (staticCurl u x) = 0 := by
  have hu3_0 : velocityGrad u x 2 0 = 0 := fderiv_third_component_zero_of_planar u x _ hu3
  have hu3_1 : velocityGrad u x 2 1 = 0 := fderiv_third_component_zero_of_planar u x _ hu3
  have hd3 : fderiv ℝ u x (basisVector 2) = 0 := fderiv_third_dir_zero_of_z_indep u x hz
  have hd3_0 : velocityGrad u x 0 2 = 0 := by simp [velocityGrad, hd3]
  have hd3_1 : velocityGrad u x 1 2 = 0 := by simp [velocityGrad, hd3]
  have hd3_2 : velocityGrad u x 2 2 = 0 := by simp [velocityGrad, hd3]
  have hdiv2d : velocityGrad u x 0 0 + velocityGrad u x 1 1 = 0 := by
    have htr : Matrix.trace (velocityGrad u x) = 0 := by
      rw [trace_velocityGrad]
      exact hdiv
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, hd3_2, add_zero] at htr
    exact htr
  obtain ⟨hω, hS22, hGω, hquadS, hquadG⟩ :=
    twoD_incompressible_stretching_zero_matrix (velocityGrad u x)
      hu3_0 hu3_1 hd3_0 hd3_1 hd3_2 hdiv2d
  rw [vorticityVec_velocityGrad] at hω hGω hquadS hquadG
  rw [velocityGrad_mulVec] at hGω hquadG
  refine ⟨?_, ?_, hS22, hGω, hquadS, hquadG⟩
  · simpa using congrFun hω 0
  · simpa using congrFun hω 1

/-- Orthogonal strain--vorticity obstruction: if `strain G` is Frobenius-orthogonal
to the traceless rank-1 projection `tracelessOuter (vorticityVec G)` (for instance,
when `ω` lies in the kernel of `S` or is orthogonal to `S ω`), then vortex
stretching vanishes identically. -/
theorem orthogonal_strain_vorticity_stretching_zero (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hdiv : Matrix.trace G = 0)
    (horth : frobInner (strain G) (tracelessOuter (vorticityVec G)) = 0) :
    vorticityVec G ⬝ᵥ G.mulVec (vorticityVec G) = 0 := by
  rw [stretching_eq_strain_only G,
    ← frobInner_tracelessOuter (strain G) (vorticityVec G) (by rw [trace_strain]; exact hdiv)]
  exact horth

/-- Pointwise Beltrami alignment (`ω = λ u`) kills the Lamb vector `u ×₃ ω`. -/
theorem beltrami_lamb_vector_zero (u : VelocityField) (x : Space) (lam : ℝ)
    (hbel : staticCurl u x = lam • u x) :
    u x ⨯₃ staticCurl u x = 0 := by
  rw [hbel, map_smul, cross_self, smul_zero]

/-- Constant-factor Beltrami obstruction for vorticity transport:
when `staticCurl u = λ • u` globally, vorticity advection `(u · ∇) ω` cancels
vortex stretching `(ω · ∇) u` identically at every point. -/
theorem beltrami_vorticity_transport_cancels (u : VelocityField) (x : Space) (lam : ℝ)
    (hbel : ∀ y : Space, staticCurl u y = lam • u y) :
    fderiv ℝ (staticCurl u) x (u x) - fderiv ℝ u x (staticCurl u x) = 0 := by
  have hfun : staticCurl u = lam • u := funext hbel
  rw [hfun, fderiv_const_smul_field]
  simp only [_root_.smul_apply, Pi.smul_apply, map_smul, sub_self]

/-- For a constant-speed Beltrami flow (`ω(x) = λ u(x)` and `‖u(y)‖₂² = c`),
the pointwise vortex-stretching / enstrophy-production rate `⟨ω, (∇u) ω⟩`
vanishes identically. -/
theorem beltrami_constant_speed_stretching_zero (u : VelocityField) (x : Space)
    (lam c : ℝ) (hdiff : DifferentiableAt ℝ u x)
    (hbel : staticCurl u x = lam • u x)
    (hspeed : ∀ y : Space, euclidSq (u y) = c) :
    staticCurl u x ⬝ᵥ fderiv ℝ u x (staticCurl u x) = 0 := by
  have hcomp : ∀ i : Fin 3,
      HasFDerivAt (fun y : Space => (u y i) ^ 2)
        ((2 * u x i) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
            (fderiv ℝ u x))) x := by
    intro i
    have hi : HasFDerivAt (fun y : Space => u y i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
          (fderiv ℝ u x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp
        x hdiff.hasFDerivAt
    have hmul : HasFDerivAt (fun y : Space => u y i * u y i)
        (u x i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
            (fderiv ℝ u x)) +
          u x i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
            (fderiv ℝ u x))) x :=
      hi.fun_mul hi
    simpa [pow_two, two_mul, add_smul] using hmul
  have hsum :
      HasFDerivAt (fun y : Space => euclidSq (u y))
        (∑ i : Fin 3,
          (2 * u x i) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
              (fderiv ℝ u x))) x := by
    have heq : (fun y : Space => euclidSq (u y)) =
        fun y : Space => ∑ i : Fin 3, (u y i) ^ 2 := by
      funext y
      exact euclidSq_eq_sum_sq (u y)
    rw [heq]
    exact HasFDerivAt.fun_sum fun i _ => hcomp i
  have hconst : HasFDerivAt (fun y : Space => euclidSq (u y)) (0 : Space →L[ℝ] ℝ) x := by
    have heq : (fun y : Space => euclidSq (u y)) = fun _ => c := funext hspeed
    rw [heq]
    exact hasFDerivAt_const (𝕜 := ℝ) c x
  have hzero := congrArg (fun L : Space →L[ℝ] ℝ => L (u x)) (hsum.unique hconst)
  have hu_dot : u x ⬝ᵥ fderiv ℝ u x (u x) = 0 := by
    simp [dotProduct, Fin.sum_univ_three] at hzero ⊢
    linarith
  rw [hbel, map_smul, smul_dotProduct, dotProduct_smul, hu_dot]
  simp

end Navier.Analysis.VorticityStretchingDeWitt
