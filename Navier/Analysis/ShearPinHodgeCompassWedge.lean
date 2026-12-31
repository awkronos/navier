import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import Navier.Analysis.HodgeMadelungPrimeArityBoundary
import Navier.Analysis.VorticityStretchingDeWitt

/-!
# Shear–Vorticity Wedge Pin, 4D Hodge-Star Self-Dual Split, Artin Shear-Pin Rigidity, and Discrete Hodge–Helmholtz Ghost Defect

This module unifies four finite-dimensional geometric and fluid-kinematic
surfaces inside `Navier.Analysis`, bridging the existing carriers
`Navier.Analysis.VorticityStretchingDeWitt` and
`Navier.Analysis.HodgeMadelungPrimeArityBoundary` with the estate's
Hodge Compass 4D Star Wedge (`Hodge.Compass.FourDStar`) and Artin
Shear-Pin Rigidity (`Hodge.Compass.ZetaBraidGauge` / `SplitBraidGauge`):

1. **Unified Two-Sided Orthogonal Wedge Principle**:
   For any nonnegative energy split `E = A + B` with signed wedge `W = A - B`,
   we certify `-E ≤ W ≤ E` with exact iff endpoint characterizations
   (`W = E ↔ B = 0`, `W = -E ↔ A = 0`) and exact equipartition characterization
   (`W = 0 ↔ A = B ↔ A = E / 2 ∧ B = E / 2`).

2. **2×2 and 3×3 Velocity-Gradient Shear–Vorticity Split & Sharp Wedge Pin**:
   For any `n × n` real velocity gradient `J = S + Ω` with symmetric strain
   `S = (J + Jᵀ) / 2` and antisymmetric vorticity `Ω = (J - Jᵀ) / 2`, we prove:
   - Exact Frobenius orthogonality `frobInnerMat S Ω = 0` and exact Pythagorean
     identity `‖J‖_F² = ‖S‖_F² + ‖Ω‖_F²`.
   - Exact Okubo–Weiss trace identity `tr (J²) = ‖S‖_F² - ‖Ω‖_F²`.
   - Sharp two-sided wedge pin `-‖J‖_F² ≤ ‖S‖_F² - ‖Ω‖_F² ≤ ‖J‖_F²` with iff
     attainment (`= ‖J‖_F² ↔ Ω = 0 ↔ Jᵀ = J`, `= -‖J‖_F² ↔ S = 0 ↔ Jᵀ = -J`).
   - Exact bridges to `Navier.Analysis.VorticityStretchingDeWitt` (`strain`,
     `vorticityTensor`, `frobSq`, `velocityGrad`, `strainAt`, `vorticityTensorAt`).
   - Concrete incompressible (`tr = 0`) 2×2 and 3×3 attainment witnesses for
     pure irrotational strain (`Ω = 0`), pure rigid-body rotation (`S = 0`),
     and the exact simple-shear midpoint `J = !![0, γ; 0, 0]` attaining exact
     equipartition `‖S‖_F² = ‖Ω‖_F² = γ² / 2` and wedge `0`.

3. **4D Hodge-Star Self-Dual / Anti-Self-Dual Wedge Pin**:
   For `Form4D` (6-component 2-form on `ℝ⁴`) with Euclidean Hodge star `star`,
   self-dual projection `plus`, anti-self-dual projection `minus`, `energy`,
   and signed `wedge`, we prove `star (star x) = x`, `energy x = energy (plus x) + energy (minus x)`,
   `wedge x = energy (plus x) - energy (minus x)`, and the sharp two-sided pin
   `-energy x ≤ wedge x ≤ energy x` with exact iff endpoint characterizations
   `wedge x = energy x ↔ minus x = 0` (equivalently `star x = x`) and
   `wedge x = -energy x ↔ plus x = 0` (equivalently `star x = neg x`), explicit
   self-dual / anti-self-dual / null-wedge attainment witnesses, and an exact
   identification `offDiagForm4D` mapping the 6 off-diagonal entries of any
   3×3 velocity gradient `G` to `Form4D` such that `star (offDiagForm4D G) = offDiagForm4D Gᵀ`,
   `plus (offDiagForm4D G) = offDiagForm4D (strainMat G)`, and
   `minus (offDiagForm4D G) = offDiagForm4D (vorticityMat G)`.

4. **Artin Shear-Pin Rigidity (`a * b = -1`) & Incompressible `det = 1` Couette Link**:
   For upper Couette shear `shearA a (x, y) = (x + a * y, y)` and dual lower
   transverse shear `splitLower b (x, y) = (x, y + b * x)` over any field `K`
   (and specialized to `ℝ` with `SL₂` matrices `couetteShearMat a = !![1, a; 0, 1]`,
   `transverseShearMat b = !![1, 0; b, 1]`, both `det = 1`):
   - Exact unconditional classification
     `shearA a ∘ splitLower b ∘ shearA a = splitLower b ∘ shearA a ∘ splitLower b ↔ (a = 0 ∧ b = 0) ∨ a * b = -1`.
   - Exact Artin shear-pin rigidity for any nonzero shear (`a ≠ 0` or `b ≠ 0`):
     `shearA a ∘ splitLower b ∘ shearA a = splitLower b ∘ shearA a ∘ splitLower b ↔ a * b = -1`
     (in function-composition, pointwise, and `2 × 2` matrix forms).
   - Quarter-turn Weyl involution `(U a * L b * U a)² = -1` at `a * b = -1`,
     linking unit Couette shear `a = 1, b = -1` to pure rigid-body rotation
     `pureRotation2D (-1)`, and biaxial shear gradient `biaxialShear2D a b`
     whose Okubo–Weiss wedge is `2 * a * b` (pinned at `-2` with sharp Frobenius
     minimum `2` iff `a = ±1, b = ∓1`).

5. **Discrete Hodge–Helmholtz Orthogonal Ghost Defect**:
   For any pairwise-orthogonal decomposition `u = g + c + h` in a real inner
   product space, we prove exact Pythagorean energy conservation
   `‖u‖² = ‖g‖² + ‖c‖² + ‖h‖²`, exact ghost defect identity
   `‖u‖² - (‖g‖² + ‖c‖²) = ‖h‖²`, exact closure equivalence
   `h = 0 ↔ ‖u‖² = ‖g‖² + ‖c‖²`, sharp two-sided defect and wedge pins with
   iff endpoint characterizations, direct bridge to
   `Navier.Analysis.HodgeMadelungPrimeArityBoundary` (`gradientProjection`,
   `coexactProjection`, `harmonicProjection`, `IsHarmonic`), and concrete
   attainment witnesses on `threeModeD` / `threeModeE` in `EuclideanSpace ℝ (Fin 3)`.

Scope note: these are exact finite-dimensional algebraic, matrix-analytic, and
inner-product theorems. They do not claim continuum Navier–Stokes global
regularity or resolve the open Millennium problem in `Navier.Problem`.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace Matrix

namespace Navier.Analysis.ShearPinHodgeCompassWedge

/-! ## Section 1: Unified Two-Sided Orthogonal Wedge Principle -/

/-- Master two-sided sharp wedge pin for any nonnegative orthogonal energy
splitting `E = A + B` with signed balance `W = A - B`:
`-E ≤ W ≤ E`, with exact iff endpoint and equipartition characterizations. -/
theorem orthogonal_wedge_pin_master {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (-(A + B) ≤ A - B ∧ A - B ≤ A + B) ∧
    (A - B = A + B ↔ B = 0) ∧
    (A - B = -(A + B) ↔ A = 0) ∧
    (A - B = 0 ↔ A = B) := by
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-! ## Section 2: `n × n` (2×2 & 3×3) Velocity-Gradient Shear–Vorticity Split -/

section MatrixShearVorticity

variable {n : Type*} [Fintype n]

/-- Symmetric strain-rate tensor `S = (J + Jᵀ) / 2` of an `n × n` velocity gradient `J`. -/
def strainMat (J : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (J + Jᵀ)

/-- Antisymmetric vorticity (spin) tensor `Ω = (J - Jᵀ) / 2` of an `n × n` velocity gradient `J`. -/
def vorticityMat (J : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (J - Jᵀ)

/-- Frobenius inner product `⟨A, B⟩_F = ∑ i j, A i j * B i j`. -/
def frobInnerMat (A B : Matrix n n ℝ) : ℝ :=
  ∑ i : n, ∑ j : n, A i j * B i j

/-- Squared Frobenius norm `‖A‖_F² = ∑ i j, (A i j)²`. -/
def frobSqMat (A : Matrix n n ℝ) : ℝ :=
  ∑ i : n, ∑ j : n, (A i j) ^ 2

/-- Signed strain-vs-vorticity wedge `‖S‖_F² - ‖Ω‖_F²` (the Okubo–Weiss invariant). -/
def strainVorticityWedge (J : Matrix n n ℝ) : ℝ :=
  frobSqMat (strainMat J) - frobSqMat (vorticityMat J)

theorem frobSqMat_nonneg (A : Matrix n n ℝ) : 0 ≤ frobSqMat A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobSqMat_eq_zero_iff (A : Matrix n n ℝ) : frobSqMat A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : n, (A i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        Finset.sum_nonneg fun l _ => sq_nonneg (A k l)).mp h i (Finset.mem_univ i)
    have hij : (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (A i l)).mp hi j (Finset.mem_univ j)
    simpa using sq_eq_zero_iff.mp hij
  · rintro rfl
    simp [frobSqMat]

theorem strainMat_transpose (J : Matrix n n ℝ) : (strainMat J)ᵀ = strainMat J := by
  ext i j
  simp [strainMat]
  ring

theorem vorticityMat_transpose (J : Matrix n n ℝ) : (vorticityMat J)ᵀ = -vorticityMat J := by
  ext i j
  simp [vorticityMat]
  ring

/-- Exact decomposition `J = S + Ω` into symmetric strain plus antisymmetric vorticity. -/
theorem grad_eq_strainMat_add_vorticityMat (J : Matrix n n ℝ) :
    J = strainMat J + vorticityMat J := by
  ext i j
  simp [strainMat, vorticityMat]
  ring

theorem strainMat_eq_zero_iff (J : Matrix n n ℝ) : strainMat J = 0 ↔ Jᵀ = -J := by
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h j) i
    simp only [strainMat, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.zero_apply, smul_eq_mul] at hij
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    linarith
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
    simp only [strainMat, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.zero_apply, smul_eq_mul]
    linarith

theorem vorticityMat_eq_zero_iff (J : Matrix n n ℝ) : vorticityMat J = 0 ↔ Jᵀ = J := by
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h j) i
    simp only [vorticityMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.zero_apply, smul_eq_mul] at hij
    simp only [Matrix.transpose_apply]
    linarith
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.transpose_apply] at hij
    simp only [vorticityMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.zero_apply, smul_eq_mul]
    linarith

/-- Symmetric strain and antisymmetric vorticity are Frobenius-orthogonal in any dimension `n`. -/
theorem frobInnerMat_strain_vorticity (J : Matrix n n ℝ) :
    frobInnerMat (strainMat J) (vorticityMat J) = 0 := by
  have hterm :
      frobInnerMat (strainMat J) (vorticityMat J) =
        (1 / 4 : ℝ) * ((∑ i : n, ∑ j : n, (J i j) ^ 2) - (∑ i : n, ∑ j : n, (J j i) ^ 2)) := by
    simp only [frobInnerMat, strainMat, vorticityMat, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hterm]
  have hswap : (∑ i : n, ∑ j : n, (J j i) ^ 2) = ∑ i : n, ∑ j : n, (J i j) ^ 2 :=
    Finset.sum_comm
  rw [hswap, sub_self, mul_zero]

/-- Exact Frobenius Pythagorean orthogonality for any `n × n` velocity gradient:
`‖J‖_F² = ‖S‖_F² + ‖Ω‖_F²`. -/
theorem frobSqMat_split (J : Matrix n n ℝ) :
    frobSqMat J = frobSqMat (strainMat J) + frobSqMat (vorticityMat J) := by
  have hrhs :
      frobSqMat (strainMat J) + frobSqMat (vorticityMat J) =
        (1 / 2 : ℝ) * (∑ i : n, ∑ j : n, (J i j) ^ 2) +
          (1 / 2 : ℝ) * (∑ i : n, ∑ j : n, (J j i) ^ 2) := by
    simp only [frobSqMat, strainMat, vorticityMat, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hrhs]
  have hswap : (∑ i : n, ∑ j : n, (J j i) ^ 2) = ∑ i : n, ∑ j : n, (J i j) ^ 2 :=
    Finset.sum_comm
  rw [hswap]
  unfold frobSqMat
  ring

/-- Universal `n × n` Okubo–Weiss trace identity:
`tr (J²) = ‖S‖_F² - ‖Ω‖_F²`. -/
theorem trace_sq_eq_strainVorticityWedge (J : Matrix n n ℝ) :
    Matrix.trace (J * J) = strainVorticityWedge J := by
  simp only [strainVorticityWedge, frobSqMat, strainMat, vorticityMat, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.transpose_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Sharp two-sided vorticity-vs-strain wedge pin:
`-‖J‖_F² ≤ ‖S‖_F² - ‖Ω‖_F² ≤ ‖J‖_F²`. -/
theorem strainVorticityWedge_pin (J : Matrix n n ℝ) :
    -frobSqMat J ≤ strainVorticityWedge J ∧ strainVorticityWedge J ≤ frobSqMat J := by
  rw [frobSqMat_split J, strainVorticityWedge]
  exact (orthogonal_wedge_pin_master (frobSqMat_nonneg (strainMat J))
    (frobSqMat_nonneg (vorticityMat J))).1

/-- Upper wedge attainment characterizes pure irrotational strain (`Ω = 0`, i.e., `Jᵀ = J`). -/
theorem strainVorticityWedge_eq_upper_iff (J : Matrix n n ℝ) :
    strainVorticityWedge J = frobSqMat J ↔ vorticityMat J = 0 := by
  rw [frobSqMat_split J, strainVorticityWedge,
    (orthogonal_wedge_pin_master (frobSqMat_nonneg (strainMat J))
      (frobSqMat_nonneg (vorticityMat J))).2.1,
    frobSqMat_eq_zero_iff]

theorem strainVorticityWedge_eq_upper_iff_symm (J : Matrix n n ℝ) :
    strainVorticityWedge J = frobSqMat J ↔ Jᵀ = J :=
  (strainVorticityWedge_eq_upper_iff J).trans (vorticityMat_eq_zero_iff J)

/-- Lower wedge attainment characterizes pure rigid-body rotation (`S = 0`, i.e., `Jᵀ = -J`). -/
theorem strainVorticityWedge_eq_lower_iff (J : Matrix n n ℝ) :
    strainVorticityWedge J = -frobSqMat J ↔ strainMat J = 0 := by
  rw [frobSqMat_split J, strainVorticityWedge,
    (orthogonal_wedge_pin_master (frobSqMat_nonneg (strainMat J))
      (frobSqMat_nonneg (vorticityMat J))).2.2.1,
    frobSqMat_eq_zero_iff]

theorem strainVorticityWedge_eq_lower_iff_skew (J : Matrix n n ℝ) :
    strainVorticityWedge J = -frobSqMat J ↔ Jᵀ = -J :=
  (strainVorticityWedge_eq_lower_iff J).trans (strainMat_eq_zero_iff J)

/-- Zero wedge characterizes exact strain–vorticity equipartition
`‖S‖_F² = ‖Ω‖_F² = ‖J‖_F² / 2`. -/
theorem strainVorticityWedge_eq_zero_iff (J : Matrix n n ℝ) :
    strainVorticityWedge J = 0 ↔
      frobSqMat (strainMat J) = frobSqMat J / 2 ∧
        frobSqMat (vorticityMat J) = frobSqMat J / 2 := by
  have hsplit := frobSqMat_split J
  unfold strainVorticityWedge
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    linarith

/-! ### Exact bridge to `Navier.Analysis.VorticityStretchingDeWitt` (3×3 Navier carrier) -/

theorem strainMat_eq_dewitt_strain (G : Matrix (Fin 3) (Fin 3) ℝ) :
    strainMat G = VorticityStretchingDeWitt.strain G := rfl

theorem vorticityMat_eq_dewitt_vorticityTensor (G : Matrix (Fin 3) (Fin 3) ℝ) :
    vorticityMat G = VorticityStretchingDeWitt.vorticityTensor G := rfl

theorem frobSqMat_eq_dewitt_frobSq (G : Matrix (Fin 3) (Fin 3) ℝ) :
    frobSqMat G = VorticityStretchingDeWitt.frobSq G := rfl

/-- Direct 3×3 Navier velocity-gradient wedge pin expressed in the
`Navier.Analysis.VorticityStretchingDeWitt` vocabulary (with enstrophy density
`(1 / 2) ‖ω‖₂² = ‖Ω‖_F²`). -/
theorem dewitt_velocityGrad_wedge_pin (u : Navier.VelocityField) (x : Navier.Space) :
    let G := VorticityStretchingDeWitt.velocityGrad u x
    let S := VorticityStretchingDeWitt.strainAt u x
    let Ω := VorticityStretchingDeWitt.vorticityTensorAt u x
    VorticityStretchingDeWitt.frobSq G =
      VorticityStretchingDeWitt.frobSq S + VorticityStretchingDeWitt.frobSq Ω ∧
    -VorticityStretchingDeWitt.frobSq G ≤
      VorticityStretchingDeWitt.frobSq S - VorticityStretchingDeWitt.frobSq Ω ∧
    VorticityStretchingDeWitt.frobSq S - VorticityStretchingDeWitt.frobSq Ω ≤
      VorticityStretchingDeWitt.frobSq G ∧
    Matrix.trace (G * G) =
      VorticityStretchingDeWitt.frobSq S - VorticityStretchingDeWitt.frobSq Ω := by
  dsimp only
  set G := VorticityStretchingDeWitt.velocityGrad u x
  have hsplit := frobSqMat_split G
  have hpin := strainVorticityWedge_pin G
  have htr := trace_sq_eq_strainVorticityWedge G
  exact ⟨hsplit, hpin.1, hpin.2, htr⟩

/-! ### Concrete incompressible 2×2 and 3×3 exact attainment witnesses -/

/-- Incompressible 2×2 pure irrotational extensional strain `diag(s, -s)`. -/
def pureStrain2D (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![s, 0; 0, -s]

/-- Incompressible 2×2 pure rigid-body rotation `[[0, -ω], [ω, 0]]`. -/
def pureRotation2D (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -ω; ω, 0]

/-- Incompressible 2×2 simple Couette shear `[[0, γ], [0, 0]]`. -/
def simpleShear2D (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, γ; 0, 0]

/-- Exact upper-bound attainment at 2×2 pure irrotational strain (`Ω = 0`). -/
theorem pureStrain2D_attains_upper (s : ℝ) :
    Matrix.trace (pureStrain2D s) = 0 ∧
    vorticityMat (pureStrain2D s) = 0 ∧
    frobSqMat (pureStrain2D s) = 2 * s ^ 2 ∧
    strainVorticityWedge (pureStrain2D s) = frobSqMat (pureStrain2D s) := by
  have hΩ : vorticityMat (pureStrain2D s) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vorticityMat, pureStrain2D]
  refine ⟨?_, hΩ, ?_, (strainVorticityWedge_eq_upper_iff _).mpr hΩ⟩
  · simp [Matrix.trace, Matrix.diag_apply, pureStrain2D, Fin.sum_univ_two]
  · simp [frobSqMat, pureStrain2D, Fin.sum_univ_two]
    ring

/-- Exact lower-bound attainment at 2×2 pure rigid-body rotation (`S = 0`). -/
theorem pureRotation2D_attains_lower (ω : ℝ) :
    Matrix.trace (pureRotation2D ω) = 0 ∧
    strainMat (pureRotation2D ω) = 0 ∧
    frobSqMat (pureRotation2D ω) = 2 * ω ^ 2 ∧
    strainVorticityWedge (pureRotation2D ω) = -frobSqMat (pureRotation2D ω) := by
  have hS : strainMat (pureRotation2D ω) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [strainMat, pureRotation2D]
  refine ⟨?_, hS, ?_, (strainVorticityWedge_eq_lower_iff _).mpr hS⟩
  · simp [Matrix.trace, Matrix.diag_apply, pureRotation2D, Fin.sum_univ_two]
  · simp [frobSqMat, pureRotation2D, Fin.sum_univ_two]
    ring

/-- Exact simple-shear midpoint witness `J = [[0, γ], [0, 0]]`:
incompressible (`tr = 0`), `‖J‖_F² = γ²`, attaining exact strain–vorticity
equipartition `‖S‖_F² = ‖Ω‖_F² = γ² / 2` and zero wedge `‖S‖_F² - ‖Ω‖_F² = 0`. -/
theorem simpleShear2D_equipartition (γ : ℝ) :
    Matrix.trace (simpleShear2D γ) = 0 ∧
    frobSqMat (simpleShear2D γ) = γ ^ 2 ∧
    frobSqMat (strainMat (simpleShear2D γ)) = γ ^ 2 / 2 ∧
    frobSqMat (vorticityMat (simpleShear2D γ)) = γ ^ 2 / 2 ∧
    strainVorticityWedge (simpleShear2D γ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.trace, Matrix.diag_apply, simpleShear2D, Fin.sum_univ_two]
  · simp [frobSqMat, simpleShear2D, Fin.sum_univ_two]
  · simp [frobSqMat, strainMat, simpleShear2D, Fin.sum_univ_two]
    ring
  · simp [frobSqMat, vorticityMat, simpleShear2D, Fin.sum_univ_two]
    ring
  · simp [strainVorticityWedge, frobSqMat, strainMat, vorticityMat, simpleShear2D,
      Fin.sum_univ_two]
    ring

/-- Incompressible 3×3 pure irrotational strain `diag(s, -s, 0)`. -/
def pureStrain3D (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![s, 0, 0; 0, -s, 0; 0, 0, 0]

/-- Incompressible 3×3 pure rigid-body rotation about the `x₃`-axis. -/
def pureRotation3D (ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -ω, 0; ω, 0, 0; 0, 0, 0]

/-- Incompressible 3×3 simple planar shear `u = (γ y, 0, 0)`. -/
def simpleShear3D (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, γ, 0; 0, 0, 0; 0, 0, 0]

theorem pureStrain3D_attains_upper (s : ℝ) :
    Matrix.trace (pureStrain3D s) = 0 ∧
    vorticityMat (pureStrain3D s) = 0 ∧
    frobSqMat (pureStrain3D s) = 2 * s ^ 2 ∧
    strainVorticityWedge (pureStrain3D s) = frobSqMat (pureStrain3D s) := by
  have hΩ : vorticityMat (pureStrain3D s) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vorticityMat, pureStrain3D]
  refine ⟨?_, hΩ, ?_, (strainVorticityWedge_eq_upper_iff _).mpr hΩ⟩
  · simp [Matrix.trace, Matrix.diag_apply, pureStrain3D, Fin.sum_univ_three]
  · simp [frobSqMat, pureStrain3D, Fin.sum_univ_three]
    ring

theorem pureRotation3D_attains_lower (ω : ℝ) :
    Matrix.trace (pureRotation3D ω) = 0 ∧
    strainMat (pureRotation3D ω) = 0 ∧
    frobSqMat (pureRotation3D ω) = 2 * ω ^ 2 ∧
    strainVorticityWedge (pureRotation3D ω) = -frobSqMat (pureRotation3D ω) := by
  have hS : strainMat (pureRotation3D ω) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [strainMat, pureRotation3D]
  refine ⟨?_, hS, ?_, (strainVorticityWedge_eq_lower_iff _).mpr hS⟩
  · simp [Matrix.trace, Matrix.diag_apply, pureRotation3D, Fin.sum_univ_three]
  · simp [frobSqMat, pureRotation3D, Fin.sum_univ_three]
    ring

theorem simpleShear3D_equipartition (γ : ℝ) :
    Matrix.trace (simpleShear3D γ) = 0 ∧
    frobSqMat (simpleShear3D γ) = γ ^ 2 ∧
    frobSqMat (strainMat (simpleShear3D γ)) = γ ^ 2 / 2 ∧
    frobSqMat (vorticityMat (simpleShear3D γ)) = γ ^ 2 / 2 ∧
    strainVorticityWedge (simpleShear3D γ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.trace, Matrix.diag_apply, simpleShear3D, Fin.sum_univ_three]
  · simp [frobSqMat, simpleShear3D, Fin.sum_univ_three]
  · simp [frobSqMat, strainMat, simpleShear3D, Fin.sum_univ_three]
    ring
  · simp [frobSqMat, vorticityMat, simpleShear3D, Fin.sum_univ_three]
    ring
  · simp [strainVorticityWedge, frobSqMat, strainMat, vorticityMat, simpleShear3D,
      Fin.sum_univ_three]
    ring

end MatrixShearVorticity

/-! ## Section 3: 4D Hodge-Star Self-Dual / Anti-Self-Dual Wedge Pin -/

section HodgeCompass4DStar

/-- Six-component 2-form on `ℝ⁴` matching `Hodge.Compass.FourDStar.Form`. -/
@[ext] structure Form4D where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

instance : Zero Form4D := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

@[simp] theorem zero_a : (0 : Form4D).a = 0 := rfl
@[simp] theorem zero_b : (0 : Form4D).b = 0 := rfl
@[simp] theorem zero_c : (0 : Form4D).c = 0 := rfl
@[simp] theorem zero_d : (0 : Form4D).d = 0 := rfl
@[simp] theorem zero_e : (0 : Form4D).e = 0 := rfl
@[simp] theorem zero_f : (0 : Form4D).f = 0 := rfl

/-- Euclidean 4D Hodge star involution `⋆ : Λ²(ℝ⁴) → Λ²(ℝ⁴)`. -/
def star (x : Form4D) : Form4D := ⟨x.f, -x.e, x.d, x.c, -x.b, x.a⟩

/-- Lorentzian 4D Hodge star operator (`⋆_L² = -Id`). -/
def lorentz (x : Form4D) : Form4D := ⟨x.f, -x.e, x.d, -x.c, x.b, -x.a⟩

/-- Negation on `Form4D`. -/
def neg (x : Form4D) : Form4D := ⟨-x.a, -x.b, -x.c, -x.d, -x.e, -x.f⟩

/-- Addition on `Form4D`. -/
def add (x y : Form4D) : Form4D :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e + y.e, x.f + y.f⟩

/-- Self-dual projection `plus x = (x + ⋆x) / 2` onto `Λ²₊`. -/
def plus (x : Form4D) : Form4D :=
  ⟨(x.a + x.f) / 2, (x.b - x.e) / 2, (x.c + x.d) / 2,
   (x.d + x.c) / 2, (x.e - x.b) / 2, (x.f + x.a) / 2⟩

/-- Anti-self-dual projection `minus x = (x - ⋆x) / 2` onto `Λ²₋`. -/
def minus (x : Form4D) : Form4D :=
  ⟨(x.a - x.f) / 2, (x.b + x.e) / 2, (x.c - x.d) / 2,
   (x.d - x.c) / 2, (x.e + x.b) / 2, (x.f - x.a) / 2⟩

/-- Squared Euclidean 2-form energy `‖x‖² = a² + b² + c² + d² + e² + f²`. -/
def energy (x : Form4D) : ℝ :=
  x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 + x.e ^ 2 + x.f ^ 2

/-- Signed 4D Hodge wedge invariant `⟨x, ⋆x⟩ = 2 (a f - b e + c d)`. -/
def wedge (x : Form4D) : ℝ :=
  2 * (x.a * x.f - x.b * x.e + x.c * x.d)

theorem star_sq (x : Form4D) : star (star x) = x := by
  ext <;> simp [star]

theorem lorentz_sq (x : Form4D) : lorentz (lorentz x) = neg x := by
  ext <;> simp [lorentz, neg]

theorem plus_sector (x : Form4D) : star (plus x) = plus x := by
  ext <;> simp [star, plus] <;> ring

theorem minus_sector (x : Form4D) : star (minus x) = neg (minus x) := by
  ext <;> simp [star, minus, neg] <;> ring

theorem form_split (x : Form4D) : add (plus x) (minus x) = x := by
  ext <;> simp [add, plus, minus] <;> ring

theorem energy_nonneg (x : Form4D) : 0 ≤ energy x := by
  unfold energy
  positivity

theorem energy_eq_zero_iff (x : Form4D) : energy x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold energy at h
    have ha : x.a = 0 := by nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c,
      sq_nonneg x.d, sq_nonneg x.e, sq_nonneg x.f]
    have hb : x.b = 0 := by nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c,
      sq_nonneg x.d, sq_nonneg x.e, sq_nonneg x.f]
    have hc : x.c = 0 := by nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c,
      sq_nonneg x.d, sq_nonneg x.e, sq_nonneg x.f]
    have hd : x.d = 0 := by nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c,
      sq_nonneg x.d, sq_nonneg x.e, sq_nonneg x.f]
    have he : x.e = 0 := by nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c,
      sq_nonneg x.d, sq_nonneg x.e, sq_nonneg x.f]
    have hf : x.f = 0 := by nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg x.c,
      sq_nonneg x.d, sq_nonneg x.e, sq_nonneg x.f]
    ext <;> simp [ha, hb, hc, hd, he, hf]
  · rintro rfl
    simp [energy]

theorem energy_split (x : Form4D) : energy x = energy (plus x) + energy (minus x) := by
  simp [energy, plus, minus]
  ring

theorem signed_split (x : Form4D) : wedge x = energy (plus x) - energy (minus x) := by
  simp [wedge, energy, plus, minus]
  ring

theorem minus_eq_zero_iff_star_eq_self (x : Form4D) : minus x = 0 ↔ star x = x := by
  constructor
  · intro h
    have ha := congrArg Form4D.a h
    have hb := congrArg Form4D.b h
    have hc := congrArg Form4D.c h
    simp only [minus, zero_a, zero_b, zero_c] at ha hb hc
    ext <;> simp [star] <;> linarith
  · intro h
    have ha := congrArg Form4D.a h
    have hb := congrArg Form4D.b h
    have hc := congrArg Form4D.c h
    simp only [star] at ha hb hc
    ext <;> simp [minus] <;> linarith

theorem plus_eq_zero_iff_star_eq_neg (x : Form4D) : plus x = 0 ↔ star x = neg x := by
  constructor
  · intro h
    have ha := congrArg Form4D.a h
    have hb := congrArg Form4D.b h
    have hc := congrArg Form4D.c h
    simp only [plus, zero_a, zero_b, zero_c] at ha hb hc
    ext <;> simp [star, neg] <;> linarith
  · intro h
    have ha := congrArg Form4D.a h
    have hb := congrArg Form4D.b h
    have hc := congrArg Form4D.c h
    simp only [star, neg] at ha hb hc
    ext <;> simp [plus] <;> linarith

/-- **4D Hodge-Star Self-Dual / Anti-Self-Dual Sharp Two-Sided Wedge Pin**:
`-energy x ≤ wedge x ≤ energy x`. -/
theorem hodge4D_wedge_pin (x : Form4D) :
    -energy x ≤ wedge x ∧ wedge x ≤ energy x := by
  rw [energy_split x, signed_split x]
  exact (orthogonal_wedge_pin_master (energy_nonneg (plus x)) (energy_nonneg (minus x))).1

/-- Exact upper equality characterization: `wedge x = energy x ↔ minus x = 0`
(pure self-dual 2-form). -/
theorem hodge4D_wedge_eq_energy_iff (x : Form4D) :
    wedge x = energy x ↔ minus x = 0 := by
  rw [energy_split x, signed_split x,
    (orthogonal_wedge_pin_master (energy_nonneg (plus x)) (energy_nonneg (minus x))).2.1,
    energy_eq_zero_iff]

theorem hodge4D_wedge_eq_energy_iff_selfDual (x : Form4D) :
    wedge x = energy x ↔ star x = x :=
  (hodge4D_wedge_eq_energy_iff x).trans (minus_eq_zero_iff_star_eq_self x)

/-- Exact lower equality characterization: `wedge x = -energy x ↔ plus x = 0`
(pure anti-self-dual 2-form). -/
theorem hodge4D_wedge_eq_neg_energy_iff (x : Form4D) :
    wedge x = -energy x ↔ plus x = 0 := by
  rw [energy_split x, signed_split x,
    (orthogonal_wedge_pin_master (energy_nonneg (plus x)) (energy_nonneg (minus x))).2.2.1,
    energy_eq_zero_iff]

theorem hodge4D_wedge_eq_neg_energy_iff_antiSelfDual (x : Form4D) :
    wedge x = -energy x ↔ star x = neg x :=
  (hodge4D_wedge_eq_neg_energy_iff x).trans (plus_eq_zero_iff_star_eq_neg x)

/-- Exact zero-wedge equipartition characterization:
`wedge x = 0 ↔ energy (plus x) = energy (minus x)`. -/
theorem hodge4D_wedge_eq_zero_iff (x : Form4D) :
    wedge x = 0 ↔ energy (plus x) = energy (minus x) := by
  rw [signed_split x]
  exact (orthogonal_wedge_pin_master (energy_nonneg (plus x)) (energy_nonneg (minus x))).2.2.2

/-- Exact self-dual attainment witness `⟨s, 0, 0, 0, 0, s⟩`. -/
def selfDualWitness (s : ℝ) : Form4D := ⟨s, 0, 0, 0, 0, s⟩

/-- Exact anti-self-dual attainment witness `⟨s, 0, 0, 0, 0, -s⟩`. -/
def antiSelfDualWitness (s : ℝ) : Form4D := ⟨s, 0, 0, 0, 0, -s⟩

/-- Exact null-wedge equipartition witness `⟨γ, 0, 0, 0, 0, 0⟩`. -/
def nullWedgeWitness (γ : ℝ) : Form4D := ⟨γ, 0, 0, 0, 0, 0⟩

theorem hodge4D_witnesses_attain (s γ : ℝ) :
    (minus (selfDualWitness s) = 0 ∧
      energy (selfDualWitness s) = 2 * s ^ 2 ∧
      wedge (selfDualWitness s) = energy (selfDualWitness s)) ∧
    (plus (antiSelfDualWitness s) = 0 ∧
      energy (antiSelfDualWitness s) = 2 * s ^ 2 ∧
      wedge (antiSelfDualWitness s) = -energy (antiSelfDualWitness s)) ∧
    (energy (nullWedgeWitness γ) = γ ^ 2 ∧
      energy (plus (nullWedgeWitness γ)) = γ ^ 2 / 2 ∧
      energy (minus (nullWedgeWitness γ)) = γ ^ 2 / 2 ∧
      wedge (nullWedgeWitness γ) = 0) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · ext <;> simp [minus, selfDualWitness]
  · simp [energy, selfDualWitness]; ring
  · simp [wedge, energy, selfDualWitness]; ring
  · ext <;> simp [plus, antiSelfDualWitness]
  · simp [energy, antiSelfDualWitness]; ring
  · simp [wedge, energy, antiSelfDualWitness]; ring
  · simp [energy, nullWedgeWitness]
  · simp [energy, plus, nullWedgeWitness]; ring
  · simp [energy, minus, nullWedgeWitness]; ring
  · simp [wedge, nullWedgeWitness]

/-! ### Exact Unification Bridge: 3×3 Velocity-Gradient Off-Diagonal Map to 4D Hodge Star -/

/-- Exact embedding of the 6 off-diagonal entries of a 3×3 velocity gradient `G`
into a 4D 2-form `Form4D`, arranged so that matrix transposition `G ↦ Gᵀ` is
literally the 4D Euclidean Hodge star `star`. -/
def offDiagForm4D (G : Matrix (Fin 3) (Fin 3) ℝ) : Form4D :=
  ⟨G 0 1, G 0 2, G 1 2, G 2 1, -G 2 0, G 1 0⟩

/-- **Transpose = 4D Hodge Star**: on the off-diagonal velocity-gradient sector,
matrix transposition is literally the 4D Hodge star involution. -/
theorem star_offDiagForm4D (G : Matrix (Fin 3) (Fin 3) ℝ) :
    star (offDiagForm4D G) = offDiagForm4D Gᵀ := by
  ext <;> simp [star, offDiagForm4D]

/-- The self-dual 4D sector of `offDiagForm4D G` is literally the off-diagonal
symmetric strain tensor `strainMat G`. -/
theorem plus_offDiagForm4D (G : Matrix (Fin 3) (Fin 3) ℝ) :
    plus (offDiagForm4D G) = offDiagForm4D (strainMat G) := by
  ext <;> simp [plus, offDiagForm4D, strainMat] <;> ring

/-- The anti-self-dual 4D sector of `offDiagForm4D G` is literally the
antisymmetric vorticity tensor `vorticityMat G`. -/
theorem minus_offDiagForm4D (G : Matrix (Fin 3) (Fin 3) ℝ) :
    minus (offDiagForm4D G) = offDiagForm4D (vorticityMat G) := by
  ext <;> simp [minus, offDiagForm4D, vorticityMat] <;> ring

/-- Exact identity tying anti-self-dual 4D energy to 3D enstrophy density:
`energy (minus (offDiagForm4D G)) = ‖Ω‖_F² = (1 / 2) ‖ω‖₂²`. -/
theorem energy_minus_offDiagForm4D_eq_enstrophy (G : Matrix (Fin 3) (Fin 3) ℝ) :
    energy (minus (offDiagForm4D G)) = frobSqMat (vorticityMat G) ∧
    energy (minus (offDiagForm4D G)) =
      (1 / 2 : ℝ) * VorticityStretchingDeWitt.euclidSq (VorticityStretchingDeWitt.vorticityVec G) := by
  have h1 : energy (minus (offDiagForm4D G)) = frobSqMat (vorticityMat G) := by
    simp only [energy, minus, offDiagForm4D, frobSqMat, vorticityMat,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul,
      Fin.sum_univ_three]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, frobSqMat_eq_dewitt_frobSq, vorticityMat_eq_dewitt_vorticityTensor]
  exact VorticityStretchingDeWitt.frobSq_vorticityTensor_eq G

/-- Exact Frobenius and Okubo–Weiss bridge splitting diagonal stretching from the
4D Hodge-star off-diagonal energy and wedge. -/
theorem frobSq_and_wedge_via_offDiagForm4D (G : Matrix (Fin 3) (Fin 3) ℝ) :
    frobSqMat G = (G 0 0) ^ 2 + (G 1 1) ^ 2 + (G 2 2) ^ 2 + energy (offDiagForm4D G) ∧
    strainVorticityWedge G =
      (G 0 0) ^ 2 + (G 1 1) ^ 2 + (G 2 2) ^ 2 + wedge (offDiagForm4D G) := by
  constructor
  · simp only [frobSqMat, energy, offDiagForm4D, Fin.sum_univ_three]
    ring
  · rw [← trace_sq_eq_strainVorticityWedge]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, wedge, offDiagForm4D,
      Fin.sum_univ_three]
    ring

/-- Simple 3D shear maps directly to the 4D null-wedge equipartition witness. -/
theorem offDiagForm4D_simpleShear3D (γ : ℝ) :
    offDiagForm4D (simpleShear3D γ) = nullWedgeWitness γ := by
  ext <;> simp [offDiagForm4D, simpleShear3D, nullWedgeWitness]

end HodgeCompass4DStar

/-! ## Section 4: Artin Shear-Pin Rigidity (`a * b = -1`) & `det = 1` Couette Shear -/

section ArtinShearPin

section FieldRigidity

variable {K : Type*} [Field K]

/-- Upper Couette shear map `(x, y) ↦ (x + a y, y)` matching
`Hodge.Compass.ZetaBraidGauge.shearA`. -/
def shearA (a : K) (v : K × K) : K × K :=
  (v.1 + a * v.2, v.2)

/-- Lower transverse shear map `(x, y) ↦ (x, y + b x)` matching
`Hodge.Compass.ZetaBraidGauge.splitLower`. -/
def splitLower (b : K) (v : K × K) : K × K :=
  (v.1, v.2 + b * v.1)

/-- Explicit 2×2 matrix representation of `shearA a`: `[[1, a], [0, 1]]`. -/
def couetteShearMat (a : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, a; 0, 1]

/-- Explicit 2×2 matrix representation of `splitLower b`: `[[1, 0], [b, 1]]`. -/
def transverseShearMat (b : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; b, 1]

/-- Every Couette shear is incompressible (`det = 1`). -/
theorem det_couetteShearMat (a : K) : Matrix.det (couetteShearMat a) = 1 := by
  simp [couetteShearMat, Matrix.det_fin_two]

/-- Every dual transverse shear is incompressible (`det = 1`). -/
theorem det_transverseShearMat (b : K) : Matrix.det (transverseShearMat b) = 1 := by
  simp [transverseShearMat, Matrix.det_fin_two]

/-- `couetteShearMat a` acts on column vectors `![v.1, v.2]` identically to `shearA a`. -/
theorem couetteShearMat_mulVec (a : K) (v : K × K) :
    (couetteShearMat a).mulVec ![v.1, v.2] = ![(shearA a v).1, (shearA a v).2] := by
  ext i
  fin_cases i <;> simp [couetteShearMat, shearA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `transverseShearMat b` acts on column vectors `![v.1, v.2]` identically to `splitLower b`. -/
theorem transverseShearMat_mulVec (b : K) (v : K × K) :
    (transverseShearMat b).mulVec ![v.1, v.2] = ![(splitLower b v).1, (splitLower b v).2] := by
  ext i
  fin_cases i <;> simp [transverseShearMat, splitLower, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Complete unconditional Artin braid classification on `K × K`:
`shearA a ∘ splitLower b ∘ shearA a = splitLower b ∘ shearA a ∘ splitLower b`
holds iff either both shears vanish `(a = 0 ∧ b = 0)` or the Artin pin
`a * b = -1` holds. -/
theorem artin_shear_pin_iff_unconditional (a b : K) :
    shearA a ∘ splitLower b ∘ shearA a = splitLower b ∘ shearA a ∘ splitLower b ↔
      (a = 0 ∧ b = 0) ∨ a * b = -1 := by
  constructor
  · intro h
    have h01 := congrArg (fun f => (f (0, 1)).1) h
    have h10 := congrArg (fun f => (f (1, 0)).2) h
    simp only [Function.comp_apply, shearA, splitLower, mul_zero, mul_one, add_zero, zero_add]
      at h01 h10
    have ha : a * (1 + a * b) = 0 := by linear_combination h01
    have hb : b * (1 + a * b) = 0 := by linear_combination -h10
    by_cases hab : 1 + a * b = 0
    · right
      linear_combination hab
    · left
      exact ⟨(mul_eq_zero.mp ha).resolve_right hab, (mul_eq_zero.mp hb).resolve_right hab⟩
  · rintro (⟨rfl, rfl⟩ | hab)
    · funext v
      simp [shearA, splitLower]
    · funext v
      ext <;> simp only [Function.comp_apply, shearA, splitLower]
      · linear_combination v.2 * a * hab
      · linear_combination -v.1 * b * hab

/-- **Artin Shear-Pin Rigidity** (function-composition form, for any nonzero shear `a ≠ 0 ∨ b ≠ 0`):
`shearA a ∘ splitLower b ∘ shearA a = splitLower b ∘ shearA a ∘ splitLower b ↔ a * b = -1`. -/
theorem artin_shear_pin_iff (a b : K) (hne : a ≠ 0 ∨ b ≠ 0) :
    shearA a ∘ splitLower b ∘ shearA a = splitLower b ∘ shearA a ∘ splitLower b ↔
      a * b = -1 := by
  rw [artin_shear_pin_iff_unconditional]
  constructor
  · rintro (⟨rfl, rfl⟩ | hab)
    · cases hne with
      | inl ha => exact absurd rfl ha
      | inr hb => exact absurd rfl hb
    · exact hab
  · exact Or.inr

/-- Pointwise form of Artin Shear-Pin Rigidity for nonzero Couette shear `a ≠ 0`
(exact match with `Hodge.Compass.ZetaBraidGauge.split_artin_iff`). -/
theorem artin_shear_pin_pointwise_iff (a b : K) (ha : a ≠ 0) :
    (∀ v : K × K,
      shearA a (splitLower b (shearA a v)) = splitLower b (shearA a (splitLower b v))) ↔
      a * b = -1 := by
  constructor
  · intro h
    exact (artin_shear_pin_iff a b (Or.inl ha)).mp (funext h)
  · intro hab v
    exact congrFun ((artin_shear_pin_iff a b (Or.inl ha)).mpr hab) v

/-- `SL₂` matrix form of Artin Shear-Pin Rigidity for nonzero shear:
`U a * L b * U a = L b * U a * L b ↔ a * b = -1`. -/
theorem artin_shear_pin_matrix_iff (a b : K) (hne : a ≠ 0 ∨ b ≠ 0) :
    couetteShearMat a * transverseShearMat b * couetteShearMat a =
      transverseShearMat b * couetteShearMat a * transverseShearMat b ↔
      a * b = -1 := by
  constructor
  · intro h
    have hfun :
        shearA a ∘ splitLower b ∘ shearA a = splitLower b ∘ shearA a ∘ splitLower b := by
      funext v
      have hv := congrArg (fun M => M.mulVec ![v.1, v.2]) h
      simp only [Matrix.mulVec_mulVec, couetteShearMat_mulVec, transverseShearMat_mulVec] at hv
      have h0 := congrFun hv 0
      have h1 := congrFun hv 1
      ext
      · simpa [Function.comp_apply] using h0
      · simpa [Function.comp_apply] using h1
    exact (artin_shear_pin_iff a b hne).mp hfun
  · intro hab
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [couetteShearMat, transverseShearMat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one]
    · ring
    · linear_combination a * hab
    · linear_combination -b * hab
    · ring

/-- At the Artin shear pin `a * b = -1`, the braid half-twist
`W = U a * L b * U a` is the off-diagonal symplectic Weyl quarter-turn
`[[0, a], [b, 0]]`, satisfying `det W = 1`, `tr W = 0`, and `W² = -I`. -/
theorem artin_half_twist_weyl_quarter_turn {a b : K} (hab : a * b = -1) :
    let W := couetteShearMat a * transverseShearMat b * couetteShearMat a
    W = !![0, a; b, 0] ∧
    Matrix.det W = 1 ∧
    Matrix.trace W = 0 ∧
    W * W = -(1 : Matrix (Fin 2) (Fin 2) K) := by
  dsimp only
  have hW : couetteShearMat a * transverseShearMat b * couetteShearMat a = !![0, a; b, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [couetteShearMat, transverseShearMat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one]
    · linear_combination hab
    · linear_combination a * hab
    · ring
    · linear_combination hab
  refine ⟨hW, ?_, ?_, ?_⟩
  · rw [hW]
    simp [Matrix.det_fin_two]
    linear_combination -hab
  · rw [hW]
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  · rw [hW]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
        show ((0 : Fin 2) = 1) ↔ False by decide,
        show ((1 : Fin 2) = 0) ↔ False by decide]
    · linear_combination hab
    · ring
    · ring
    · linear_combination hab

end FieldRigidity

/-! ### Real Couette Shear Infinitesimal Bridge to the 2×2 Strain–Vorticity Wedge -/

/-- Infinitesimal generator link: `couetteShearMat γ = I + simpleShear2D γ`
and `transverseShearMat b = I + (simpleShear2D b)ᵀ`. -/
theorem couetteShearMat_eq_one_add_simpleShear2D (γ b : ℝ) :
    couetteShearMat γ = 1 + simpleShear2D γ ∧
    transverseShearMat b = 1 + (simpleShear2D b)ᵀ := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [couetteShearMat, transverseShearMat, simpleShear2D]

/-- Combined incompressible biaxial shear velocity gradient `G(a, b) = !![0, a; b, 0]`,
the sum of the upper Couette and lower transverse infinitesimal generators. -/
def biaxialShear2D (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  simpleShear2D a + (simpleShear2D b)ᵀ

theorem biaxialShear2D_eq (a b : ℝ) : biaxialShear2D a b = !![0, a; b, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [biaxialShear2D, simpleShear2D]

/-- Exact Frobenius norm and Okubo–Weiss wedge of the biaxial shear gradient:
`‖G(a, b)‖_F² = a² + b²`, `strainVorticityWedge (G(a, b)) = 2 a b`. -/
theorem biaxialShear2D_frob_and_wedge (a b : ℝ) :
    Matrix.trace (biaxialShear2D a b) = 0 ∧
    frobSqMat (biaxialShear2D a b) = a ^ 2 + b ^ 2 ∧
    strainVorticityWedge (biaxialShear2D a b) = 2 * a * b := by
  refine ⟨?_, ?_, ?_⟩
  · rw [biaxialShear2D_eq]
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  · rw [biaxialShear2D_eq]
    simp [frobSqMat, Fin.sum_univ_two]
  · rw [← trace_sq_eq_strainVorticityWedge, biaxialShear2D_eq]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- **Artin Pin ↔ Vorticity-Dominated Wedge Rigidity**:
whenever `a * b = -1`, the biaxial shear gradient has exact negative wedge `-2`
and Frobenius energy `‖G(a, b)‖_F² ≥ 2`, with sharp equality `= 2` iff `(a, b) = ±(1, -1)`
(where `G(a, b)` is pure rigid-body rotation and the half-twist `U a * L b * U a`
attains the lower wedge endpoint `-‖G‖_F² = -2`). -/
theorem artin_pin_biaxial_wedge_rigidity {a b : ℝ} (hab : a * b = -1) :
    strainVorticityWedge (biaxialShear2D a b) = -2 ∧
    2 ≤ frobSqMat (biaxialShear2D a b) ∧
    (frobSqMat (biaxialShear2D a b) = 2 ↔ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1)) := by
  obtain ⟨_, hfrob, hwedge⟩ := biaxialShear2D_frob_and_wedge a b
  refine ⟨?_, ?_, ?_⟩
  · rw [hwedge]
    linear_combination 2 * hab
  · rw [hfrob]
    nlinarith [sq_nonneg (a + b), hab]
  · rw [hfrob]
    constructor
    · intro h2
      have hsum : (a + b) ^ 2 = 0 := by nlinarith [hab, h2]
      have hab0 : a + b = 0 := sq_eq_zero_iff.mp hsum
      have ha2 : a ^ 2 = 1 := by nlinarith [hab, hab0]
      rcases sq_eq_one_iff.mp ha2 with rfl | rfl
      · left; exact ⟨rfl, by linarith⟩
      · right; exact ⟨rfl, by linarith⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- At the canonical unit Artin pin `(a, b) = (1, -1)`, the braid half-twist equals
`pureRotation2D (-1)`, attaining the exact lower bound of the 2×2 wedge pin. -/
theorem unit_artin_half_twist_is_pureRotation :
    couetteShearMat (1 : ℝ) * transverseShearMat (-1 : ℝ) * couetteShearMat (1 : ℝ) =
      pureRotation2D (-1) ∧
    strainVorticityWedge (pureRotation2D (-1)) = -2 := by
  have hW := (artin_half_twist_weyl_quarter_turn (a := (1 : ℝ)) (b := -1) (by norm_num)).1
  have hrot := pureRotation2D_attains_lower (-1)
  refine ⟨?_, ?_⟩
  · rw [hW]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pureRotation2D]
  · linarith [hrot.2.2.1, hrot.2.2.2]

end ArtinShearPin

/-! ## Section 5: Discrete Hodge–Helmholtz Orthogonal Ghost Defect -/

section HodgeHelmholtzGhostDefect

section AbstractInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal ghost defect energy `‖u‖² - (‖g‖² + ‖c‖²)` of a Hodge–Helmholtz
decomposition `u = g + c + h`. -/
def ghostDefect (u g c : E) : ℝ :=
  ‖u‖ ^ 2 - (‖g‖ ^ 2 + ‖c‖ ^ 2)

/-- Signed Hodge-closure vs ghost-defect wedge `(‖g‖² + ‖c‖²) - ‖h‖²`. -/
def hodgeClosureWedge (g c h : E) : ℝ :=
  (‖g‖ ^ 2 + ‖c‖ ^ 2) - ‖h‖ ^ 2

/-- **Three-way Hodge–Helmholtz Pythagorean identity**:
for pairwise-orthogonal `u = g + c + h`, `‖u‖² = ‖g‖² + ‖c‖² + ‖h‖²`. -/
theorem hodgeHelmholtz_norm_sq {u g c h : E} (hu : u = g + c + h)
    (hgc : ⟪g, c⟫_ℝ = 0) (hgh : ⟪g, h⟫_ℝ = 0) (hch : ⟪c, h⟫_ℝ = 0) :
    ‖u‖ ^ 2 = ‖g‖ ^ 2 + ‖c‖ ^ 2 + ‖h‖ ^ 2 := by
  rw [hu, norm_add_sq_real (g + c) h, norm_add_sq_real g c, inner_add_left, hgc, hgh, hch]
  ring

/-- The orthogonal ghost defect equals the squared norm of the harmonic component:
`‖u‖² - (‖g‖² + ‖c‖²) = ‖h‖²`. -/
theorem ghostDefect_eq_harmonic_norm_sq {u g c h : E} (hu : u = g + c + h)
    (hgc : ⟪g, c⟫_ℝ = 0) (hgh : ⟪g, h⟫_ℝ = 0) (hch : ⟪c, h⟫_ℝ = 0) :
    ghostDefect u g c = ‖h‖ ^ 2 := by
  unfold ghostDefect
  rw [hodgeHelmholtz_norm_sq hu hgc hgh hch]
  ring

/-- **Exact Hodge Closure iff Vanishing Harmonic Ghost Defect**:
`h = 0 ↔ ‖u‖² = ‖g‖² + ‖c‖²`. -/
theorem harmonic_eq_zero_iff_norm_sq {u g c h : E} (hu : u = g + c + h)
    (hgc : ⟪g, c⟫_ℝ = 0) (hgh : ⟪g, h⟫_ℝ = 0) (hch : ⟪c, h⟫_ℝ = 0) :
    h = 0 ↔ ‖u‖ ^ 2 = ‖g‖ ^ 2 + ‖c‖ ^ 2 := by
  rw [hodgeHelmholtz_norm_sq hu hgc hgh hch]
  constructor
  · rintro rfl
    simp
  · intro heq
    have hh : ‖h‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)

/-- Sharp two-sided ghost-defect energy envelope `0 ≤ ghostDefect u g c ≤ ‖u‖²`
with exact iff endpoint characterizations for exact Hodge closure (`= 0 ↔ h = 0`)
and pure harmonic ghost (`= ‖u‖² ↔ g = 0 ∧ c = 0`). -/
theorem ghostDefect_two_sided_pin {u g c h : E} (hu : u = g + c + h)
    (hgc : ⟪g, c⟫_ℝ = 0) (hgh : ⟪g, h⟫_ℝ = 0) (hch : ⟪c, h⟫_ℝ = 0) :
    (0 ≤ ghostDefect u g c ∧ ghostDefect u g c ≤ ‖u‖ ^ 2) ∧
    (ghostDefect u g c = 0 ↔ h = 0) ∧
    (ghostDefect u g c = ‖u‖ ^ 2 ↔ g = 0 ∧ c = 0) := by
  have hdef := ghostDefect_eq_harmonic_norm_sq hu hgc hgh hch
  have hpyth := hodgeHelmholtz_norm_sq hu hgc hgh hch
  refine ⟨⟨by rw [hdef]; positivity, by rw [hdef, hpyth]; nlinarith [sq_nonneg ‖g‖, sq_nonneg ‖c‖]⟩,
    ?_, ?_⟩
  · rw [hdef]
    constructor
    · intro h0; exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · rintro rfl; simp
  · rw [hdef, hpyth]
    constructor
    · intro htop
      have hgc0 : ‖g‖ ^ 2 + ‖c‖ ^ 2 = 0 := by linarith
      have hg0 : ‖g‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖g‖, sq_nonneg ‖c‖]
      have hc0 : ‖c‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖g‖, sq_nonneg ‖c‖]
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hg0), norm_eq_zero.mp (sq_eq_zero_iff.mp hc0)⟩
    · rintro ⟨rfl, rfl⟩
      simp

/-- Sharp two-sided Hodge-closure vs ghost-defect wedge pin:
`-‖u‖² ≤ (‖g‖² + ‖c‖²) - ‖h‖² ≤ ‖u‖²`, with exact iff endpoint characterizations. -/
theorem hodgeClosureWedge_pin {u g c h : E} (hu : u = g + c + h)
    (hgc : ⟪g, c⟫_ℝ = 0) (hgh : ⟪g, h⟫_ℝ = 0) (hch : ⟪c, h⟫_ℝ = 0) :
    (-(‖u‖ ^ 2) ≤ hodgeClosureWedge g c h ∧ hodgeClosureWedge g c h ≤ ‖u‖ ^ 2) ∧
    (hodgeClosureWedge g c h = ‖u‖ ^ 2 ↔ h = 0) ∧
    (hodgeClosureWedge g c h = -(‖u‖ ^ 2) ↔ g = 0 ∧ c = 0) := by
  have hpyth := hodgeHelmholtz_norm_sq hu hgc hgh hch
  have hmaster := orthogonal_wedge_pin_master
    (add_nonneg (sq_nonneg ‖g‖) (sq_nonneg ‖c‖)) (sq_nonneg ‖h‖)
  rw [hpyth]
  unfold hodgeClosureWedge
  refine ⟨hmaster.1, ?_, ?_⟩
  · rw [hmaster.2.1]
    exact ⟨fun h0 => norm_eq_zero.mp (sq_eq_zero_iff.mp h0), fun h0 => by simp [h0]⟩
  · rw [hmaster.2.2.1]
    constructor
    · intro h0
      have hg0 : ‖g‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖g‖, sq_nonneg ‖c‖]
      have hc0 : ‖c‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖g‖, sq_nonneg ‖c‖]
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hg0), norm_eq_zero.mp (sq_eq_zero_iff.mp hc0)⟩
    · rintro ⟨rfl, rfl⟩
      simp

end AbstractInnerProduct

/-! ### Direct Operator Bridge to `Navier.Analysis.HodgeMadelungPrimeArityBoundary` -/

section ComplexBridge

open Navier.Analysis.HodgeMadelungPrimeArityBoundary

variable {E0 E1 E2 : Type*}
  [NormedAddCommGroup E0] [InnerProductSpace ℝ E0] [FiniteDimensional ℝ E0]
  [NormedAddCommGroup E1] [InnerProductSpace ℝ E1] [FiniteDimensional ℝ E1]
  [NormedAddCommGroup E2] [InnerProductSpace ℝ E2] [FiniteDimensional ℝ E2]

/-- On any finite-dimensional real inner-product Hodge complex `E0 --d--> E1 --e--> E2`
with `e ∘L d = 0`, the three canonical Hodge projections satisfy exact Pythagorean
energy conservation, exact ghost-defect equality, and exact Hodge closure iff
vanishing harmonic projection. -/
theorem hodgeComplex_ghost_defect_closure (d : E0 →L[ℝ] E1) (e : E1 →L[ℝ] E2)
    (hde : e ∘L d = 0) (u : E1) :
    let g := gradientProjection d u
    let c := coexactProjection e u
    let h := harmonicProjection d e u
    ‖u‖ ^ 2 = ‖g‖ ^ 2 + ‖c‖ ^ 2 + ‖h‖ ^ 2 ∧
    ghostDefect u g c = ‖h‖ ^ 2 ∧
    (h = 0 ↔ ‖u‖ ^ 2 = ‖g‖ ^ 2 + ‖c‖ ^ 2) ∧
    (-(‖u‖ ^ 2) ≤ hodgeClosureWedge g c h ∧ hodgeClosureWedge g c h ≤ ‖u‖ ^ 2) ∧
    (hodgeClosureWedge g c h = -(‖u‖ ^ 2) ↔ IsHarmonic d e u) := by
  dsimp only
  have hsum : u = gradientProjection d u + coexactProjection e u + harmonicProjection d e u := by
    simpa [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply] using
      (congrArg (fun f : E1 →L[ℝ] E1 => f u) (hodge_projections_sum_eq_id d e hde)).symm
  have hgc : ⟪gradientProjection d u, coexactProjection e u⟫_ℝ = 0 := by
    have hg : gradientProjection d u ∈ exactSubspace d := Submodule.starProjection_apply_mem _ u
    have hc : coexactProjection e u ∈ coexactSubspace e := Submodule.starProjection_apply_mem _ u
    exact (Submodule.mem_orthogonal (exactSubspace d) _).mp
      ((exact_ortho_coexact d e hde).symm hc) _ hg
  have hgh : ⟪gradientProjection d u, harmonicProjection d e u⟫_ℝ = 0 := by
    have hg : gradientProjection d u ∈ exactSubspace d := Submodule.starProjection_apply_mem _ u
    have hh : harmonicProjection d e u ∈ harmonicSubspace d e :=
      Submodule.starProjection_apply_mem _ u
    exact (Submodule.mem_orthogonal (exactSubspace d) _).mp
      ((exact_ortho_harmonic d e).symm hh) _ hg
  have hch : ⟪coexactProjection e u, harmonicProjection d e u⟫_ℝ = 0 := by
    have hc : coexactProjection e u ∈ coexactSubspace e := Submodule.starProjection_apply_mem _ u
    have hh : harmonicProjection d e u ∈ harmonicSubspace d e :=
      Submodule.starProjection_apply_mem _ u
    exact (Submodule.mem_orthogonal (coexactSubspace e) _).mp
      ((coexact_ortho_harmonic d e).symm hh) _ hc
  have hpyth := hodgeHelmholtz_norm_sq hsum hgc hgh hch
  have hdef := ghostDefect_eq_harmonic_norm_sq hsum hgc hgh hch
  have hiff := harmonic_eq_zero_iff_norm_sq hsum hgc hgh hch
  have hwedge := hodgeClosureWedge_pin hsum hgc hgh hch
  refine ⟨hpyth, hdef, hiff, hwedge.1, ?_⟩
  rw [hwedge.2.2]
  constructor
  · rintro ⟨hg0, hc0⟩
    have hu_eq : u = harmonicProjection d e u := by
      rw [hsum, hg0, hc0, zero_add, zero_add]
    rw [hu_eq]
    exact Submodule.starProjection_apply_mem (harmonicSubspace d e) u
  · intro hharm
    have hmem : u ∈ harmonicSubspace d e := hharm
    have hh_eq : harmonicProjection d e u = u :=
      (Submodule.starProjection_eq_self_iff (K := harmonicSubspace d e)).2 hmem
    have hgc_sq : ‖gradientProjection d u‖ ^ 2 + ‖coexactProjection e u‖ ^ 2 = 0 := by
      rw [hh_eq] at hpyth
      linarith
    have hg0 : ‖gradientProjection d u‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖gradientProjection d u‖, sq_nonneg ‖coexactProjection e u‖]
    have hc0 : ‖coexactProjection e u‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖gradientProjection d u‖, sq_nonneg ‖coexactProjection e u‖]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hg0), norm_eq_zero.mp (sq_eq_zero_iff.mp hc0)⟩

end ComplexBridge

/-! ### Concrete 3D Discrete Hodge–Helmholtz Attainment Witnesses -/

section ConcreteHodgeWitnesses

open Navier.Analysis.LerayProjection
open Navier.Analysis.HodgeMadelungPrimeArityBoundary

/-- Exact Hodge-closure witness in `E3 = EuclideanSpace ℝ (Fin 3)` (`g = e₀, c = e₁, h = 0`),
attaining zero ghost defect (`0`) and upper closure wedge (`+‖u‖² = 2`). -/
theorem threeMode_exact_closure_witness :
    let g : E3 := e3_0
    let c : E3 := e3_1
    let h : E3 := 0
    let u : E3 := g + c + h
    ⟪g, c⟫_ℝ = 0 ∧ ⟪g, h⟫_ℝ = 0 ∧ ⟪c, h⟫_ℝ = 0 ∧
    ‖u‖ ^ 2 = 2 ∧
    ghostDefect u g c = 0 ∧
    hodgeClosureWedge g c h = ‖u‖ ^ 2 := by
  dsimp only
  have hgc : ⟪e3_0, e3_1⟫_ℝ = 0 := by
    simp [e3_0, e3_1, PiLp.inner_apply, Fin.sum_univ_three]
  have hgh : ⟪e3_0, (0 : E3)⟫_ℝ = 0 := inner_zero_right _
  have hch : ⟪e3_1, (0 : E3)⟫_ℝ = 0 := inner_zero_right _
  have hn0 : ‖e3_0‖ ^ 2 = 1 := by simp [e3_0]
  have hn1 : ‖e3_1‖ ^ 2 = 1 := by simp [e3_1]
  have hu : ‖e3_0 + e3_1 + (0 : E3)‖ ^ 2 = 2 := by
    rw [hodgeHelmholtz_norm_sq rfl hgc hgh hch, hn0, hn1]
    simp
  refine ⟨hgc, hgh, hch, hu, ?_, ?_⟩
  · rw [ghostDefect_eq_harmonic_norm_sq rfl hgc hgh hch]
    simp
  · exact (hodgeClosureWedge_pin rfl hgc hgh hch).2.1.mpr rfl

/-- Pure harmonic ghost witness in `E3` (`g = 0, c = 0, h = e₂`, satisfying
`IsHarmonic threeModeD threeModeE e3_2`), attaining maximal ghost defect `‖u‖² = 1`
and lower closure wedge `-‖u‖² = -1`. -/
theorem threeMode_pure_ghost_witness :
    let g : E3 := 0
    let c : E3 := 0
    let h : E3 := e3_2
    let u : E3 := g + c + h
    IsHarmonic threeModeD threeModeE h ∧
    ‖u‖ ^ 2 = 1 ∧
    ghostDefect u g c = ‖u‖ ^ 2 ∧
    hodgeClosureWedge g c h = -(‖u‖ ^ 2) := by
  dsimp only
  have hharm : IsHarmonic threeModeD threeModeE e3_2 := threeMode_rayleigh_sharpness.2.2.1.2.1
  have hgc : ⟪(0 : E3), (0 : E3)⟫_ℝ = 0 := inner_zero_left _
  have hgh : ⟪(0 : E3), e3_2⟫_ℝ = 0 := inner_zero_left _
  have hch : ⟪(0 : E3), e3_2⟫_ℝ = 0 := inner_zero_left _
  have hn2 : ‖e3_2‖ ^ 2 = 1 := by simp [e3_2]
  have hu : ‖(0 : E3) + 0 + e3_2‖ ^ 2 = 1 := by
    rw [hodgeHelmholtz_norm_sq rfl hgc hgh hch, hn2]
    simp
  refine ⟨hharm, hu, ?_, ?_⟩
  · exact (ghostDefect_two_sided_pin rfl hgc hgh hch).2.2.mpr ⟨rfl, rfl⟩
  · exact (hodgeClosureWedge_pin rfl hgc hgh hch).2.2.mpr ⟨rfl, rfl⟩

/-- Balanced midpoint witness in `E3` (`g = e₀, c = 0, h = e₂`), attaining exact
equipartition between exact+coexact energy and harmonic ghost defect (`1 = 1`)
with zero closure wedge. -/
theorem threeMode_balanced_ghost_witness :
    let g : E3 := e3_0
    let c : E3 := 0
    let h : E3 := e3_2
    let u : E3 := g + c + h
    ⟪g, c⟫_ℝ = 0 ∧ ⟪g, h⟫_ℝ = 0 ∧ ⟪c, h⟫_ℝ = 0 ∧
    ‖u‖ ^ 2 = 2 ∧
    ghostDefect u g c = 1 ∧
    hodgeClosureWedge g c h = 0 := by
  dsimp only
  have hgc : ⟪e3_0, (0 : E3)⟫_ℝ = 0 := inner_zero_right _
  have hgh : ⟪e3_0, e3_2⟫_ℝ = 0 := by
    simp [e3_0, e3_2, PiLp.inner_apply, Fin.sum_univ_three]
  have hch : ⟪(0 : E3), e3_2⟫_ℝ = 0 := inner_zero_left _
  have hn0 : ‖e3_0‖ ^ 2 = 1 := by simp [e3_0]
  have hn2 : ‖e3_2‖ ^ 2 = 1 := by simp [e3_2]
  have hu : ‖e3_0 + 0 + e3_2‖ ^ 2 = 2 := by
    rw [hodgeHelmholtz_norm_sq rfl hgc hgh hch, hn0, hn2]
    simp
  refine ⟨hgc, hgh, hch, hu, ?_, ?_⟩
  · rw [ghostDefect_eq_harmonic_norm_sq rfl hgc hgh hch, hn2]
  · simp [hodgeClosureWedge, hn0, hn2]

end ConcreteHodgeWitnesses

end HodgeHelmholtzGhostDefect

end Navier.Analysis.ShearPinHodgeCompassWedge
