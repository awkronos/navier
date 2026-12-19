import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic

/-!
# Monopole dictionary seed: the point-vortex Gauss law (circulation = enclosed strength)

**Consumer / program position.** Lane NVX-1214-COLLIDE, item (4), feeding HELIX's monopole
dictionary. For a vortex measure `ω = Σᵢ Γᵢ δ`, the Birkhoff–Rott / point-vortex analogue of the
Dirac-flux / Gauss law says the circulation of the induced velocity around a simple closed curve
equals `2π` times the enclosed total strength. Here it is proved on the carrier as a finite sum
calculation: for `n` same-cluster vortices (strengths `Γᵢ`) at the centre of a circle of radius `R`,
the induced velocity is `u(z) = (Σᵢ Γᵢ) u⊥ / |z|²`, its circulation integrand along the circle is the
CONSTANT `Σᵢ Γᵢ`, and so the circulation `∮ u · dℓ = ∫₀^{2π} (Σᵢ Γᵢ) dθ = 2π Σᵢ Γᵢ`
(`gauss_law_circle`): the flux through the loop is `2π` times the enclosed charge, independent of the
radius. The single-vortex case `n = 1` recovers `∮ = 2π Γ`.

**Honesty of the claim.** A finite-sum interval-integral computation on the carrier. The general
contour / winding-number version (`∮ u · dℓ = 2π Σ_{xᵢ ∈ interior} Γᵢ`, with exterior vortices
contributing zero) is the classical Birkhoff–Rott input: the exterior-vortex vanishing is a winding
argument not re-derived here — this module establishes the enclosed-total case (the monopole seed)
and the radius-independence explicitly. Nothing is a Navier–Stokes claim.
-/

set_option autoImplicit false
noncomputable section

open scoped Interval

namespace Navier.Vortex.Gauss

/-- Rotation by `+90°` (`⊥`). -/
def perm (z : ℂ) : ℂ := Complex.I * z

/-- Real dot product `Re(z̄ w)`. -/
def dotp (z w : ℂ) : ℝ := (star z * w).re

@[simp] theorem dotp_self_perm (z : ℂ) : dotp z (perm z) = 0 := by
  obtain ⟨a, b⟩ := z
  simp [dotp, perm, Complex.ext_iff]
  try ring

theorem dotp_perm_perm (z w : ℂ) : dotp (perm z) (perm w) = dotp z w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp [dotp, perm, Complex.ext_iff]
  try ring

theorem dotp_apply_re_im (z w : ℂ) :
    dotp z w = z.re * w.re + z.im * w.im := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp [dotp, Complex.ext_iff, Complex.star_def]
  try ring

theorem dotp_self (z : ℂ) : dotp z z = ‖z‖ ^ 2 := by
  rw [dotp_apply_re_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

theorem dotp_smul_right (r : ℝ) (z w : ℂ) : dotp z (r • w) = r * dotp z w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp [dotp, Complex.ext_iff, Complex.star_def, Complex.smul_re, Complex.smul_im]
  ring

theorem norm_perm (z : ℂ) : ‖perm z‖ = ‖z‖ := by
  simp [perm, norm_mul, Complex.norm_I]

/-- The circle `θ ↦ R · e^{iθ}`. -/
def circle (R : ℝ) (θ : ℝ) : ℂ := R • Complex.exp (θ * Complex.I)

/-- The induced velocity of a cluster of total strength `Q` sitting at the origin:
`u(z) = (Q) u⊥ / |z|²`. -/
def clusterField (Q : ℝ) (z : ℂ) : ℂ := Q • perm z / ‖z‖ ^ 2

/-- The circulation integrand `⟨clusterField Q z, ż⟩` with `ż = perm z` the circle's tangent, written
in real scalars (`Q / ‖z‖²` times the tangential pairing) so that it is a real computation. -/
def integrand (Q R : ℝ) (θ : ℝ) : ℝ :=
  (Q / ‖circle R θ‖ ^ 2) * dotp (perm (circle R θ)) (perm (circle R θ))

/-- The tangent of the circle is `perm (z(θ)) = i · z(θ)`, of norm `|R|`. -/
theorem circle_norm (R : ℝ) (θ : ℝ) : ‖circle R θ‖ = |R| := by
  simp [circle, norm_smul, Complex.norm_exp]

theorem circle_norm_sq_ne_zero (R θ : ℝ) (hR : R ≠ 0) : ‖circle R θ‖ ^ 2 ≠ 0 := by
  rw [circle_norm]; exact pow_ne_zero 2 (abs_ne_zero.mpr hR)

/-- The tangential self-pairing equals the squared norm (rotation preserves the dot product). -/
theorem dotp_perm_self (z : ℂ) : dotp (perm z) (perm z) = ‖z‖ ^ 2 := by
  rw [dotp_perm_perm, dotp_self]

/-- **The circulation integrand is the constant enclosed strength.** Independent of the radius. -/
theorem integrand_eq (Q R : ℝ) (hR : R ≠ 0) (θ : ℝ) :
    integrand Q R θ = Q := by
  have hnz : ‖circle R θ‖ ≠ 0 := by
    rw [circle_norm]; exact abs_ne_zero.mpr hR
  unfold integrand
  rw [dotp_perm_self]
  field_simp [hnz, pow_ne_zero 2 hnz]

/-- **Gauss law on the circle.** `∮ u · dℓ = ∫₀^{2π} (Σᵢ Γᵢ) dθ = 2π · (enclosed total strength)`,
independent of the radius `R ≠ 0`. -/
theorem gauss_law_circle (Q R : ℝ) (hR : R ≠ 0) :
    ∫ θ in (0)..(2 * Real.pi), integrand Q R θ = 2 * Real.pi * Q := by
  have hcongr : (fun θ => integrand Q R θ) = (fun _ => Q) := by
    funext θ
    exact integrand_eq Q R hR θ
  rw [hcongr]
  simp [intervalIntegral.integral_const, sub_zero, mul_comm]

/-- **Single vortex (Dirac-flux seed).** The circulation of one vortex of strength `Γ` around any
enclosing circle is `2π Γ`. -/
theorem single_vortex_circulation (Γ R : ℝ) (hR : R ≠ 0) :
    ∫ θ in (0)..(2 * Real.pi), integrand Γ R θ = 2 * Real.pi * Γ :=
  gauss_law_circle Γ R hR

/-- **Finite-sum Gauss law.** For `n` same-cluster vortices of strengths `Γ : Fin n → ℝ`, the
enclosed total is `Σᵢ Γᵢ` and the circulation equals `2π · Σᵢ Γᵢ`. -/
theorem gauss_law_sum (n : ℕ) (Γ : Fin n → ℝ) (R : ℝ) (hR : R ≠ 0) :
    ∫ θ in (0)..(2 * Real.pi),
        integrand (Finset.sum (Finset.univ : Finset (Fin n)) Γ) R θ
      = 2 * Real.pi * Finset.sum (Finset.univ : Finset (Fin n)) Γ :=
  gauss_law_circle (Finset.sum (Finset.univ : Finset (Fin n)) Γ) R hR

end Navier.Vortex.Gauss
