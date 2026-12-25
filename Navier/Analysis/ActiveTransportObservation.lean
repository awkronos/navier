import Navier.Analysis.TransportObservation
import Navier.Analysis.MadelungTransportIdentity
import Navier.ZetaForcing.GalerkinEnergy
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-! # Selecting calibrated transport measurements

The two residuals are linear observations in calibrated velocity coordinates.
For an invertible pair and independent bounds on their errors, the exact
worst-case coordinate radius is the larger of the two weighted row sums of
the inverse. This provides a criterion for selecting among available pairs
with different noise budgets.
-/

namespace Navier.Analysis.TransportObservation

/-- Inverse coefficients evaluated against the two calibrated residuals. -/
noncomputable def decode (a b c d r₁ r₂ : ℝ) : ℝ × ℝ :=
  ((d * r₁ - b * r₂) / (a * d - b * c),
   (a * r₂ - c * r₁) / (a * d - b * c))

/-- Worst coordinate error for independent residual error intervals. -/
noncomputable def noiseRadius (a b c d ε₁ ε₂ : ℝ) : ℝ :=
  max ((|d| * ε₁ + |b| * ε₂) / |a * d - b * c|)
      ((|c| * ε₁ + |a| * ε₂) / |a * d - b * c|)

/-- Both residuals of Cramer's inverse agree with the inputs. -/
theorem decode_observations {a b c d r₁ r₂ : ℝ} (hdet : a * d - b * c ≠ 0) :
    a * (decode a b c d r₁ r₂).1 + b * (decode a b c d r₁ r₂).2 = r₁ ∧
    c * (decode a b c d r₁ r₂).1 + d * (decode a b c d r₁ r₂).2 = r₂ := by
  unfold decode
  constructor <;> dsimp only <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div] <;>
    apply (div_eq_iff hdet).2 <;> ring

private theorem row_le {u v s t ε₁ ε₂ : ℝ} (hs : |s| ≤ ε₁) (ht : |t| ≤ ε₂) :
    |u * s + v * t| ≤ |u| * ε₁ + |v| * ε₂ := by
  calc
    _ ≤ |u * s| + |v * t| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
        (mul_le_mul_of_nonneg_left ht (abs_nonneg _))

private theorem row_corner (u ε : ℝ) (hε : 0 ≤ ε) :
    ∃ s, |s| ≤ ε ∧ u * s = |u| * ε := by
  by_cases hu : 0 ≤ u
  · exact ⟨ε, le_of_eq (abs_of_nonneg hε), by rw [abs_of_nonneg hu]⟩
  · refine ⟨-ε, ?_, ?_⟩
    · rw [abs_neg, abs_of_nonneg hε]
    · rw [abs_of_neg (lt_of_not_ge hu), mul_neg, neg_mul]

/-- A noisy inverse estimate cannot exceed the certified radius. The noise
bounds apply after subtracting any known source or diffusion term. -/
theorem decode_error_le {a b c d x y r₁ r₂ ε₁ ε₂ : ℝ}
    (hdet : a * d - b * c ≠ 0)
    (h₁ : |r₁ - (a * x + b * y)| ≤ ε₁) (h₂ : |r₂ - (c * x + d * y)| ≤ ε₂) :
    max |(decode a b c d r₁ r₂).1 - x| |(decode a b c d r₁ r₂).2 - y|
      ≤ noiseRadius a b c d ε₁ ε₂ := by
  obtain ⟨hx, hy⟩ := decode_observations (r₁ := r₁) (r₂ := r₂) hdet
  obtain ⟨ex, ey⟩ := two_tracer_error_exact hdet
    (show _ - (a * x + b * y) = r₁ - (a * x + b * y) by rw [hx])
    (show _ - (c * x + d * y) = r₂ - (c * x + d * y) by rw [hy])
  rw [ex, ey, abs_div, abs_div, noiseRadius]
  apply max_le_max
  · apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    simpa only [neg_mul, sub_eq_add_neg, abs_neg] using row_le (u := d) (v := -b) h₁ h₂
  · apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    simpa only [neg_mul, sub_eq_add_neg, abs_neg, add_comm] using row_le (u := -c) (v := a) h₁ h₂

private theorem corner_radius {a b c d ε₁ ε₂ : ℝ} (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) :
    ∃ s t, |s| ≤ ε₁ ∧ |t| ≤ ε₂ ∧
      noiseRadius a b c d ε₁ ε₂ ≤ max |(decode a b c d s t).1| |(decode a b c d s t).2| := by
  let det : ℝ := a * d - b * c
  let left := (|d| * ε₁ + |b| * ε₂) / |det|
  let right := (|c| * ε₁ + |a| * ε₂) / |det|
  change ∃ s t, |s| ≤ ε₁ ∧ |t| ≤ ε₂ ∧ max left right ≤ _
  by_cases h : left ≤ right
  · obtain ⟨s, hs, hsign₁⟩ := row_corner (-c) ε₁ h₁
    obtain ⟨t, ht, hsign₂⟩ := row_corner a ε₂ h₂
    rw [abs_neg, neg_mul] at hsign₁
    refine ⟨s, t, hs, ht, ?_⟩
    rw [max_eq_right h]
    apply le_trans _ (le_max_right _ _)
    have heq : a * t - c * s = |c| * ε₁ + |a| * ε₂ := by linarith
    change right ≤ |(a * t - c * s) / det|
    rw [heq, abs_div, abs_of_nonneg (by positivity : 0 ≤ |c| * ε₁ + |a| * ε₂)]
  · obtain ⟨s, hs, hsign₁⟩ := row_corner d ε₁ h₁
    obtain ⟨t, ht, hsign₂⟩ := row_corner (-b) ε₂ h₂
    rw [abs_neg, neg_mul] at hsign₂
    refine ⟨s, t, hs, ht, ?_⟩
    rw [max_eq_left (le_of_not_ge h)]
    apply le_trans _ (le_max_left _ _)
    have heq : d * s - b * t = |d| * ε₁ + |b| * ε₂ := by linarith
    change left ≤ |(d * s - b * t) / det|
    rw [heq, abs_div, abs_of_nonneg (by positivity : 0 ≤ |d| * ε₁ + |b| * ε₂)]

/-- A corner of the residual error box attains the bound. -/
theorem decode_error_attained {a b c d ε₁ ε₂ : ℝ} (hdet : a * d - b * c ≠ 0)
    (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) :
    ∃ s t, |s| ≤ ε₁ ∧ |t| ≤ ε₂ ∧
      max |(decode a b c d s t).1| |(decode a b c d s t).2| = noiseRadius a b c d ε₁ ε₂ := by
  obtain ⟨s, t, hs, ht, hcorner⟩ := corner_radius (a := a) (b := b) (c := c) (d := d) h₁ h₂
  have hu := decode_error_le hdet (x := 0) (y := 0) (r₁ := s) (r₂ := t)
    (by simpa only [mul_zero, add_zero, sub_zero] using hs)
    (by simpa only [mul_zero, add_zero, sub_zero] using ht)
  exact ⟨s, t, hs, ht, le_antisymm (by simpa only [sub_zero] using hu) hcorner⟩


private theorem coordinate_radius_le_two_errors (u x : ℝ) :
    |x| ≤ max |u - x| |u + x| := by
  have ht := abs_add_le (x - u) (u + x)
  rw [show x - u + (u + x) = 2 * x by ring, abs_mul, abs_sub_comm x u,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht
  linarith [le_max_left |u - x| |u + x|, le_max_right |u - x| |u + x|]

/-- At the same measured residuals (both zero), every estimate has error at
least the certified radius on some velocity consistent with the noise box.
Thus the radius is minimax over all decoders, including nonlinear decoders. -/
theorem arbitrary_estimate_error_ge {a b c d ε₁ ε₂ : ℝ} (hdet : a * d - b * c ≠ 0)
    (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) (u v : ℝ) :
    ∃ x y, |a * x + b * y| ≤ ε₁ ∧ |c * x + d * y| ≤ ε₂ ∧
      noiseRadius a b c d ε₁ ε₂ ≤ max |u - x| |v - y| := by
  obtain ⟨s, t, hs, ht, hrad⟩ := decode_error_attained hdet h₁ h₂
  let x := (decode a b c d s t).1
  let y := (decode a b c d s t).2
  have hp : a * x + b * y = s ∧ c * x + d * y = t := decode_observations hdet
  change max |x| |y| = _ at hrad
  let pos := max |u - x| |v - y|
  let neg := max |u + x| |v + y|
  have hm : noiseRadius a b c d ε₁ ε₂ ≤ max pos neg := by
    rw [← hrad]
    apply max_le
    · apply (coordinate_radius_le_two_errors u x).trans
      exact max_le ((le_max_left _ _).trans (le_max_left pos neg))
        ((le_max_left _ _).trans (le_max_right pos neg))
    · apply (coordinate_radius_le_two_errors v y).trans
      exact max_le ((le_max_right _ _).trans (le_max_left pos neg))
        ((le_max_right _ _).trans (le_max_right pos neg))
  rcases le_total pos neg with h | h
  · rw [max_eq_right h] at hm
    refine ⟨-x, -y, ?_, ?_, ?_⟩
    · simpa only [mul_neg, ← neg_add, abs_neg, hp.1] using hs
    · simpa only [mul_neg, ← neg_add, abs_neg, hp.2] using ht
    · simpa only [sub_neg_eq_add] using hm
  · rw [max_eq_left h] at hm
    exact ⟨x, y, hp.1 ▸ hs, hp.2 ▸ ht, hm⟩

/-- Two available, nonsingular observations attain the smallest worst-case
error among the finite list. The list contains only pairs available to measure
and can be recomputed after every round. -/
theorem exists_minimax_pair {ι : Type*} (available : Finset ι)
    (a b c d ε₁ ε₂ : ι → ℝ)
    (h : ∃ i ∈ available, a i * d i - b i * c i ≠ 0) :
    ∃ i ∈ available, a i * d i - b i * c i ≠ 0 ∧
      ∀ j ∈ available, a j * d j - b j * c j ≠ 0 →
        noiseRadius (a i) (b i) (c i) (d i) (ε₁ i) (ε₂ i)
          ≤ noiseRadius (a j) (b j) (c j) (d j) (ε₁ j) (ε₂ j) := by
  classical
  let admissible := available.filter (fun i => a i * d i - b i * c i ≠ 0)
  have hn : admissible.Nonempty := by
    obtain ⟨i, hi, hdet⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hdet⟩⟩
  obtain ⟨i, hi, hmin⟩ := admissible.exists_min_image
    (fun j => noiseRadius (a j) (b j) (c j) (d j) (ε₁ j) (ε₂ j)) hn
  have hvalid := Finset.mem_filter.mp hi
  exact ⟨i, hvalid.1, hvalid.2, fun j hj hdet => hmin j (Finset.mem_filter.mpr ⟨hj, hdet⟩)⟩



open Navier.Construction
open Navier.Construction.ProblemStatement (spatialDivergence)
open Navier.Analysis.MadelungTransportIdentity (logDeriv_re)

/-- The two basis components of the density log-derivative of a Madelung
field. The balance subtracts the known contribution of a tracer source and
dilation before the two-coordinate inversion. -/
theorem sourced_density_observation (ψ : ℝ → ProblemStatement.Space → ℂ)
    {v : ProblemStatement.VelocityField} {t : ℝ} {p e₁ e₂ : ProblemStatement.Space}
    {x y source : ℝ}
    (hψ : DifferentiableAt ℝ (ψ t) p) (hwet : ψ t p ≠ 0)
    (hplane : v (t, p) = x • e₁ + y • e₂)
    (hbalance : HasDerivAt (fun s => ‖ψ s p‖ ^ 2)
      (source - (fderiv ℝ (fun z => ‖ψ t z‖ ^ 2) p (v (t, p)) +
        ‖ψ t p‖ ^ 2 * spatialDivergence v t p)) t) :
    ((fderiv ℝ (ψ t) p e₁ / ψ t p).re * x +
      (fderiv ℝ (ψ t) p e₂ / ψ t p).re * y) =
        (source - deriv (fun s => ‖ψ s p‖ ^ 2) t - ‖ψ t p‖ ^ 2 * spatialDivergence v t p) /
          (2 * ‖ψ t p‖ ^ 2) := by
  rw [logDeriv_re hψ hwet, logDeriv_re hψ hwet, hbalance.deriv]
  rw [hplane, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Two Madelung tracers with calibrated errors decode planar transport at a
point. The error intervals bound the complete source-corrected residuals,
including errors in measured time derivative or supplied divergence.
Positive density is required for each channel. -/
theorem sourced_density_decode
    (ψ : Fin 2 → ℝ → ProblemStatement.Space → ℂ) (source r ε : Fin 2 → ℝ)
    {v : ProblemStatement.VelocityField} {t : ℝ} {p e₁ e₂ : ProblemStatement.Space} {x y : ℝ}
    (hψ : ∀ i, DifferentiableAt ℝ (ψ i t) p)
    (hwet : ∀ i, ψ i t p ≠ 0)
    (hplane : v (t, p) = x • e₁ + y • e₂)
    (hbalance : ∀ i, HasDerivAt (fun s => ‖ψ i s p‖ ^ 2)
      (source i - (fderiv ℝ (fun z => ‖ψ i t z‖ ^ 2) p (v (t, p)) +
        ‖ψ i t p‖ ^ 2 * spatialDivergence v t p)) t)
    (hnoise : ∀ i,
      |r i - (source i - deriv (fun s => ‖ψ i s p‖ ^ 2) t -
        ‖ψ i t p‖ ^ 2 * spatialDivergence v t p) / (2 * ‖ψ i t p‖ ^ 2)| ≤ ε i) :
    let row (i : Fin 2) (e : ProblemStatement.Space) := (fderiv ℝ (ψ i t) p e / ψ i t p).re
    let a := row 0 e₁
    let b := row 0 e₂
    let c := row 1 e₁
    let d := row 1 e₂
    a * d - b * c ≠ 0 →
      max |(decode a b c d (r 0) (r 1)).1 - x| |(decode a b c d (r 0) (r 1)).2 - y|
        ≤ noiseRadius a b c d (ε 0) (ε 1) := by
  dsimp only
  intro hdet
  exact decode_error_le hdet
    (by rw [sourced_density_observation (ψ 0) (hψ 0) (hwet 0) hplane (hbalance 0)]; exact hnoise 0)
    (by rw [sourced_density_observation (ψ 1) (hψ 1) (hwet 1) hplane (hbalance 1)]; exact hnoise 1)


open Navier.Analysis.ComplexLerayProjection (ComplexSpace complexLeray)
open Navier.ZetaForcing

/-- Two linear sensors applied to the difference between a measured
Galerkin tendency and the unforced Navier tendency recover two calibrated
real coordinates of the transverse force. A polarization model supplies the
two directions, while the Galerkin equation eliminates the known tendency. -/
theorem galerkin_force_decode {ν : ℝ} (S : Finset Mode) (f u : Coeffs) (k : Mode)
    (sensor₁ sensor₂ : ComplexSpace →ₗ[ℝ] ℝ)
    {e₁ e₂ tendency : ComplexSpace} {x y r₁ r₂ ε₁ ε₂ : ℝ}
    (hspin : complexLeray (modeR k) (f k) = x • e₁ + y • e₂)
    (hphysics : tendency = galerkinField ν S f u k)
    (h₁ : |r₁ - sensor₁ (tendency - galerkinField ν S 0 u k)| ≤ ε₁)
    (h₂ : |r₂ - sensor₂ (tendency - galerkinField ν S 0 u k)| ≤ ε₂) :
    let a := sensor₁ e₁
    let b := sensor₁ e₂
    let c := sensor₂ e₁
    let d := sensor₂ e₂
    a * d - b * c ≠ 0 →
      max |(decode a b c d r₁ r₂).1 - x| |(decode a b c d r₁ r₂).2 - y|
        ≤ noiseRadius a b c d ε₁ ε₂ := by
  have hres : tendency - galerkinField ν S 0 u k = x • e₁ + y • e₂ := by
    rw [← hspin, hphysics]
    simp only [galerkinField, Pi.zero_apply, map_zero, add_zero]
    abel
  rw [hres, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm x, mul_comm y] at h₁ h₂
  dsimp only
  intro hdet
  exact decode_error_le hdet h₁ h₂

/-- In the complete-mode, equal-cost observation model, removing one mode
leaves a smaller unresolved negative-Sobolev forcing budget exactly when the
removed mode has a smaller squared wave number. Equal wave numbers tie.
The nonzero calibrated amplitude is needed for the reverse implication. -/
theorem zeta_force_next_mode_iff {S : Finset Mode} {s A : ℝ}
    (hs : -1 < s) (hA : A ≠ 0) (h0 : (0 : Mode) ∉ S) (f : Coeffs)
    (hf : ∀ k ∈ S, cnormSq (f k) = A ^ 2 * ((normSqZ k : ℕ) : ℝ) ^ (-s))
    {k l : Mode} (hk : k ∈ S) (hl : l ∈ S) :
    forceNeg1 (S.erase k) f ≤ forceNeg1 (S.erase l) f ↔ normSqZ k ≤ normSqZ l := by
  classical
  have hterm (j : Mode) (hj : j ∈ S) :
      cnormSq (f j) / normSqR j = A ^ 2 * (normSqR j) ^ (-(s + 1)) := by
    have hjne : j ≠ 0 := fun h => h0 (h ▸ hj)
    have hpos : 0 < normSqR j := lt_of_lt_of_le zero_lt_one (one_le_normSqR hjne)
    rw [hf j hj, ← normSqR_eq_normSqZ, show -(s + 1) = -s + (-1) by ring,
      Real.rpow_add hpos, Real.rpow_neg_one, ← div_eq_mul_inv, mul_div_assoc]
  have hremove (j : Mode) (hj : j ∈ S) :
      forceNeg1 (S.erase j) f = forceNeg1 S f - A ^ 2 * (normSqR j) ^ (-(s + 1)) := by
    have he := Finset.sum_erase_add S (fun i => cnormSq (f i) / normSqR i) hj
    rw [hterm j hj] at he
    unfold forceNeg1
    linarith
  rw [hremove k hk, hremove l hl, sub_le_sub_iff_left]
  have hp : 0 < A ^ 2 := sq_pos_of_ne_zero hA
  constructor
  · intro h
    by_contra hn
    have hlt : normSqR l < normSqR k := by
      rw [normSqR_eq_normSqZ, normSqR_eq_normSqZ]
      exact_mod_cast lt_of_not_ge hn
    have hpos : 0 < normSqR l := lt_of_lt_of_le zero_lt_one
      (one_le_normSqR (show l ≠ 0 from fun e => h0 (e ▸ hl)))
    have hr := Real.rpow_lt_rpow_of_neg hpos hlt (show -(s + 1) < 0 by linarith)
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left hr hp)
  · intro h
    have hle : normSqR k ≤ normSqR l := by
      rw [normSqR_eq_normSqZ, normSqR_eq_normSqZ]
      exact_mod_cast h
    have hpos : 0 < normSqR k := lt_of_lt_of_le zero_lt_one
      (one_le_normSqR (show k ≠ 0 from fun e => h0 (e ▸ hk)))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hpos hle (by linarith : -(s + 1) ≤ 0)) hp.le

end Navier.Analysis.TransportObservation
