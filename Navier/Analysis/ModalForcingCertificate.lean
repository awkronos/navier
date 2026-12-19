import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sharp finite modal damping certificates

On a fixed finite diagonal model, the certificate holds for every nonnegative
modal energy profile exactly when it holds on each mode. The Laplacian
eigenvalues must be supplied by the spectral model; a measurement mask or a
Killing form does not determine them. Additive forcing is not damping.
-/

set_option autoImplicit false
noncomputable section

namespace Navier.Analysis.ModalForcingCertificate

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Minimal nonnegative feedback needed to bring a passive rate to the target. -/
def requiredGain (target passive : ℝ) : ℝ := max 0 (target - passive)

theorem requiredGain_le_iff (target passive gain : ℝ) :
    requiredGain target passive ≤ gain ↔ 0 ≤ gain ∧ target ≤ passive + gain := by
  rw [requiredGain, max_le_iff]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, by linarith⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, by linarith⟩

theorem requiredGain_attains (target passive : ℝ) :
    0 ≤ requiredGain target passive ∧ target ≤ passive + requiredGain target passive :=
  (requiredGain_le_iff _ _ _).mp le_rfl

/-- Testing each one-mode state is necessary and sufficient for all energy states. -/
theorem weighted_coercivity_iff (target : ℝ) (rates : ι → ℝ) :
    (∀ e : ι → ℝ, (∀ i, 0 ≤ e i) → target * (∑ i, e i) ≤ ∑ i, rates i * e i)
      ↔ ∀ i, target ≤ rates i := by
  classical
  constructor
  · intro h i
    let e : ι → ℝ := fun j => if j = i then 1 else 0
    have he : ∀ j, 0 ≤ e j := by intro j; dsimp [e]; split <;> norm_num
    specialize h e he
    simpa [e, mul_ite, eq_comm] using h
  · intro h e he
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (he i)

/-- If the mask cannot act on a mode, the target there is limited to passive damping. -/
theorem hidden_mode_obstruction (target : ℝ) (passive gain : ι → ℝ)
    (i : ι) (hzero : gain i = 0) (hbelow : passive i < target) :
    ¬ (∀ e : ι → ℝ, (∀ j, 0 ≤ e j) →
      target * (∑ j, e j) ≤ ∑ j, (passive j + gain j) * e j) := by
  intro h
  have hi := (weighted_coercivity_iff target (fun j => passive j + gain j)).mp h i
  simp only [hzero, add_zero] at hi
  exact (not_le_of_gt hbelow) hi

/-- For nonnegative channel prices, the pointwise optimal gains attain the budget floor. -/
theorem optimal_weighted_gain (target : ℝ) (passive gain price : ι → ℝ)
    (hgain : ∀ i, 0 ≤ gain i) (hprice : ∀ i, 0 ≤ price i)
    (h : ∀ e : ι → ℝ, (∀ i, 0 ≤ e i) →
      target * (∑ i, e i) ≤ ∑ i, (passive i + gain i) * e i) :
    (∑ i, price i * requiredGain target (passive i)) ≤ ∑ i, price i * gain i := by
  have hmode := (weighted_coercivity_iff target (fun i => passive i + gain i)).mp h
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ((requiredGain_le_iff _ _ _).mpr ⟨hgain i, hmode i⟩) (hprice i)

/-- The proposed optimal gains actually certify the target, for all modes at once. -/
theorem optimal_weighted_gain_feasible (target : ℝ) (passive : ι → ℝ) :
    ∀ e : ι → ℝ, (∀ i, 0 ≤ e i) →
      target * (∑ i, e i) ≤
        ∑ i, (passive i + requiredGain target (passive i)) * e i :=
  (weighted_coercivity_iff _ _).mpr fun i => (requiredGain_attains target (passive i)).2

/-- Exact time-independent linear-feedback feasibility for a prescribed budget.
Pass the discrete Laplacian eigenvalues as `eigenvalue`; Fourier-symbol normalization
and applicability to a physical discretization are separate obligations. -/
theorem viscous_budget_feasible_iff (ν target budget : ℝ) (eigenvalue price : ι → ℝ)
    (hprice : ∀ i, 0 ≤ price i) :
    (∃ gain : ι → ℝ, (∀ i, 0 ≤ gain i) ∧ (∑ i, price i * gain i) ≤ budget ∧
      (∀ e : ι → ℝ, (∀ i, 0 ≤ e i) →
        target * (∑ i, e i) ≤ ∑ i, (ν * eigenvalue i + gain i) * e i)) ↔
      (∑ i, price i * requiredGain target (ν * eigenvalue i)) ≤ budget := by
  constructor
  · rintro ⟨gain, hnonneg, hbudget, hcertificate⟩
    exact (optimal_weighted_gain target (fun i => ν * eigenvalue i) gain price
      hnonneg hprice hcertificate).trans hbudget
  · intro hbudget
    exact ⟨fun i => requiredGain target (ν * eigenvalue i),
      fun i => (requiredGain_attains target (ν * eigenvalue i)).1,
      hbudget, optimal_weighted_gain_feasible target (fun i => ν * eigenvalue i)⟩

end Navier.Analysis.ModalForcingCertificate
