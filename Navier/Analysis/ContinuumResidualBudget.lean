/-
Quantitative continuity of the velocity part of a Navier weak residual.
This is a limit-passage estimate on a common measured spacetime window, not
compactness, consistency of a chosen solver, or a regularity theorem.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

noncomputable section

namespace Navier.Analysis.ContinuumResidualBudget

open MeasureTheory Filter
open scoped ENNReal Topology

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spacetime L² size on the measure supplied by the caller. For a test
window, supply the restriction of the spacetime measure to that window. -/
def size (μ : Measure Ω) (u : Ω → E) : ℝ :=
  (∫ x, ‖u x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))

omit [NormedSpace ℝ E] in
theorem size_nonneg (μ : Measure Ω) (u : Ω → E) : 0 ≤ size μ u :=
  Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _

omit [NormedSpace ℝ E] in
theorem integral_norm_mul_le_size_mul {μ : Measure Ω} {u v : Ω → E}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤ size μ u * size μ v := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  exact integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (htwo.symm ▸ hu) (htwo.symm ▸ hv)

/-- Polarization with distinct endpoint sizes: no symmetrization of the
test-gradient form is required. -/
theorem quadratic_difference
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) {M : ℝ} (hB : ‖B‖ ≤ M) :
    |B u u - B v v| ≤ M * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have eq : B u u - B v v = B (u - v) u + B v (u - v) := by
    simp only [map_sub, sub_apply]
    ring
  have bnd (x y : E) : |B x y| ≤ M * ‖x‖ * ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact (B x).le_opNorm y |>.trans <|
      mul_le_mul_of_nonneg_right ((B.le_opNorm x).trans <|
        mul_le_mul_of_nonneg_right hB (norm_nonneg _)) (norm_nonneg _)
  rw [eq]
  calc
    |B (u - v) u + B v (u - v)| ≤ |B (u - v) u| + |B v (u - v)| := abs_add_le _ _
    _ ≤ M * ‖u - v‖ * ‖u‖ + M * ‖v‖ * ‖u - v‖ := add_le_add (bnd _ _) (bnd _ _)
    _ = _ := by ring

/-- Quantitative convection-test consistency on the actual measured window.
The test gradient is a measurable family of bilinear forms, bounded by M.
The explicit measurability premise is only for the signed scalar density;
integrability is derived from the two L² velocity inputs. -/
theorem integral_quadratic_difference
    {μ : Measure Ω} {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (B : Ω → E →L[ℝ] E →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ᵐ x ∂μ, ‖B x‖ ≤ M)
    (hm : AEStronglyMeasurable (fun x => B x (u x) (u x) - B x (v x) (v x)) μ) :
    |∫ x, (B x (u x) (u x) - B x (v x) (v x)) ∂μ| ≤
      M * (size μ u + size μ v) * size μ (u - v) := by
  have hd : MemLp (u - v) 2 μ := hu.sub hv
  have huD := hu.norm.integrable_mul hd.norm
  have hvD := hv.norm.integrable_mul hd.norm
  have hmajor : Integrable (fun x => M * (‖u x‖ * ‖(u - v) x‖ + ‖v x‖ * ‖(u - v) x‖)) μ :=
    (huD.add hvD).const_mul M
  have hpt : ∀ᵐ x ∂μ, |B x (u x) (u x) - B x (v x) (v x)| ≤
      M * (‖u x‖ * ‖(u - v) x‖ + ‖v x‖ * ‖(u - v) x‖) := by
    filter_upwards [hB] with x hx
    convert quadratic_difference (B x) (u x) (v x) hx using 1
    simp only [Pi.sub_apply]
    ring
  have hI : Integrable (fun x => B x (u x) (u x) - B x (v x) (v x)) μ :=
    hmajor.mono' hm (by simpa only [Real.norm_eq_abs] using hpt)
  calc
    _ ≤ ∫ x, |B x (u x) (u x) - B x (v x) (v x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ (∫ x, M * (‖u x‖ * ‖(u - v) x‖ + ‖v x‖ * ‖(u - v) x‖) ∂μ) :=
      integral_mono_ae hI.abs hmajor hpt
    _ = M * ((∫ x, ‖u x‖ * ‖(u - v) x‖ ∂μ) + (∫ x, ‖v x‖ * ‖(u - v) x‖ ∂μ)) := by
      rw [integral_const_mul]
      simpa only [Pi.mul_apply] using congrArg (M * ·) (integral_add huD hvD)
    _ ≤ M * (size μ u * size μ (u - v) + size μ v * size μ (u - v)) :=
      mul_le_mul_of_nonneg_left (add_le_add (integral_norm_mul_le_size_mul hu hd) (integral_norm_mul_le_size_mul hv hd)) hM
    _ = _ := by ring

/-- The linear weak-test leg, including the test's time derivative and
viscous Laplacian, is also stable in spacetime L². The field a represents
the test coefficient, or any field whose norm dominates that coefficient. -/
theorem integral_linear_difference
    {μ : Measure Ω} {u v a : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (ha : MemLp a 2 μ) (L : Ω → E →L[ℝ] ℝ)
    (hL : ∀ᵐ x ∂μ, ‖L x‖ ≤ ‖a x‖)
    (hm : AEStronglyMeasurable (fun x => L x (u x - v x)) μ) :
    (Integrable (fun x => L x (u x - v x)) μ) ∧
      |∫ x, L x (u x - v x) ∂μ| ≤ size μ a * size μ (u - v) := by
  have hd : MemLp (u - v) 2 μ := hu.sub hv
  have hmajor := ha.norm.integrable_mul hd.norm
  have hpt : ∀ᵐ x ∂μ, |L x (u x - v x)| ≤ ‖a x‖ * ‖(u - v) x‖ := by
    filter_upwards [hL] with x hx
    rw [← Real.norm_eq_abs, Pi.sub_apply]
    exact ((L x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hI := hmajor.mono' hm (by simpa only [Real.norm_eq_abs, Pi.mul_apply] using hpt)
  exact ⟨hI, abs_integral_le_integral_abs.trans <|
    (integral_mono_ae hI.abs hmajor hpt).trans (integral_norm_mul_le_size_mul ha hd)⟩

/-- Exact residual transport for a common datum and force. The two scalar
blocks are the actual pressure-free weak test integrals supplied by the
caller. A pre-existing residual bound is retained, not assumed to be zero. -/
theorem weak_test_residual_budget
    {μ : Measure Ω} {u v a : Ω → E}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (ha : MemLp a 2 μ)
    (L : Ω → E →L[ℝ] ℝ) (B : Ω → E →L[ℝ] E →L[ℝ] ℝ)
    {M base ε : ℝ} (hM : 0 ≤ M)
    (hL : ∀ᵐ x ∂μ, ‖L x‖ ≤ ‖a x‖) (hB : ∀ᵐ x ∂μ, ‖B x‖ ≤ M)
    (hl : AEStronglyMeasurable (fun x => L x (u x - v x)) μ)
    (hb : AEStronglyMeasurable (fun x => B x (u x) (u x) - B x (v x) (v x)) μ)
    (hprev : |base| ≤ ε) :
    |base + (∫ x, L x (u x - v x) ∂μ) +
        (∫ x, (B x (u x) (u x) - B x (v x) (v x)) ∂μ)| ≤
      ε + (size μ a + M * (size μ u + size μ v)) * size μ (u - v) := by
  calc
    _ ≤ (|base| + |∫ x, L x (u x - v x) ∂μ|) +
          |∫ x, (B x (u x) (u x) - B x (v x) (v x)) ∂μ| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      have e := (integral_linear_difference hu hv ha L hL hl).2
      have b := integral_quadratic_difference hu hv B hM hB hb
      calc
        _ ≤ (ε + size μ a * size μ (u - v)) +
              M * (size μ u + size μ v) * size μ (u - v) :=
          add_le_add (add_le_add hprev e) b
        _ = _ := by ring

/-- Strong spacetime L² convergence closes the nonlinear residual along the
same sequence supplied by the compactness argument. -/
theorem quadratic_residual_tendsto_zero
    {μ : Measure Ω} {u : ℕ → Ω → E} {v : Ω → E}
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (B : Ω → E →L[ℝ] E →L[ℝ] ℝ) {M R : ℝ} (hM : 0 ≤ M)
    (hB : ∀ᵐ x ∂μ, ‖B x‖ ≤ M)
    (hm : ∀ n, AEStronglyMeasurable (fun x => B x (u n x) (u n x) - B x (v x) (v x)) μ)
    (hR : ∀ n, size μ (u n) + size μ v ≤ R)
    (hd : Tendsto (fun n => size μ (u n - v)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (B x (u n x) (u n x) - B x (v x) (v x)) ∂μ) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hbound : Tendsto (fun n => (M * R) * size μ (u n - v)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := M * R)).mul hd
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbound
  rw [Real.norm_eq_abs]
  exact (integral_quadratic_difference (hu n) hv B hM hB (hm n)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR n) hM)
      (size_nonneg μ (u n - v)))

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A velocity test gradient A, interpreted as the actual convection pairing
(x,y) ↦ ⟪x, A y⟫. It need not be symmetric. -/
def gradientTest (A : H →L[ℝ] H) : H →L[ℝ] H →L[ℝ] ℝ :=
  ContinuousLinearMap.toSesqForm A

theorem gradientTest_apply (A : H →L[ℝ] H) (x y : H) :
    gradientTest A x y = @inner ℝ H _ x (A y) := rfl

theorem gradientTest_norm_le (A : H →L[ℝ] H) : ‖gradientTest A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [gradientTest, ContinuousLinearMap.toSesqForm_apply_coe]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [innerSL_apply_norm, mul_comm])

end InnerProduct

end Navier.Analysis.ContinuumResidualBudget
