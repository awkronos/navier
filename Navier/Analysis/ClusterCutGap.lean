import Mathlib

namespace Navier.Analysis.CutGap

open scoped BigOperators
variable {V E : Type*} [Fintype V] [Fintype E]

def mass (m : V → ℝ) (S : V → Bool) : ℝ :=
  ∑ v, if S v then m v else 0

def cut (w : E → ℝ) (u v : E → V) (S : V → Bool) : ℝ :=
  ∑ e, if S (u e) ≠ S (v e) then w e else 0

def field (S : V → Bool) (a b : ℝ) (v : V) : ℝ :=
  if S v then b else -a

theorem weighted_mean (m : V → ℝ) (S : V → Bool) (a b : ℝ) :
    (∑ v, m v * field S a b v) = b * mass m S - a * mass m (fun v => !(S v)) := by
  classical
  simp only [mass, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold field
  by_cases h : S i = true
  · simp [h] <;> ring
  · have hh : S i = false := Bool.eq_false_of_not_eq_true h
    simp [hh] <;> ring

theorem weighted_square (m : V → ℝ) (S : V → Bool) (a b : ℝ) :
    (∑ v, m v * field S a b v ^ 2) =
      b ^ 2 * mass m S + a ^ 2 * mass m (fun v => !(S v)) := by
  classical
  simp only [mass, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold field
  by_cases h : S i = true
  · simp [h] <;> ring
  · have hh : S i = false := Bool.eq_false_of_not_eq_true h
    simp [hh] <;> ring

theorem cut_energy (w : E → ℝ) (u v : E → V) (S : V → Bool) (a b : ℝ) :
    (∑ e, w e * (field S a b (u e) - field S a b (v e)) ^ 2) =
      (a+b)^2 * cut w u v S := by
  classical
  simp only [cut, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  cases hu : S (u i) <;> cases hv : S (v i) <;> simp [field,hu,hv] <;> ring

/-- Every mean-zero Poincaré rate is at most the cut Rayleigh quotient.
This bounds the discrete rate, not a nonlinear Navier continuation time. -/
theorem rate_le_cut (m : V → ℝ) (w : E → ℝ) (u v : E → V) (S : V → Bool)
    (g : ℝ) (ha : 0 < mass m S) (hb : 0 < mass m (fun v => !(S v)))
    (hgap : ∀ f : V → ℝ, (∑ v, m v * f v) = 0 →
      g * (∑ v, m v * f v ^ 2) ≤ ∑ e, w e * (f (u e)-f (v e))^2) :
    g ≤ cut w u v S * (mass m S + mass m (fun v => !(S v))) /
      (mass m S * mass m (fun v => !(S v))) := by
  let a := mass m S
  let b := mass m (fun v => !(S v))
  have hm : (∑ v, m v * field S a b v) = 0 := by
    rw [weighted_mean]; change b*a-a*b=0; ring
  have h := hgap (field S a b) hm
  rw [weighted_square, cut_energy] at h
  change g*(b^2*a+a^2*b) ≤ (a+b)^2*cut w u v S at h
  have hp : 0 < a*b := mul_pos ha hb
  have hs : 0 < a+b := add_pos ha hb
  apply (le_div_iff₀ hp).2
  apply (mul_le_mul_iff_right₀ hs).1
  calc
    _ = g*(b^2*a+a^2*b) := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- A cluster contributes its internal variance plus the mass times the
square of its mean offset. Summing over disjoint clusters gives total variance. -/
theorem cluster_variance (m f : V → ℝ) (a b : ℝ)
    (hmean : (∑ i, m i * (f i-a)) = 0) :
    (∑ i, m i*(f i-b)^2) =
      (∑ i, m i*(f i-a)^2) + (a-b)^2 * (∑ i, m i) := by
  calc
    _ = ∑ i, (m i*(f i-a)^2 + (2*(a-b))*(m i*(f i-a)) + (a-b)^2*m i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hmean, mul_zero, add_zero, ← Finset.mul_sum]

/-- A quantitative within/between cluster gap transfer. The cross-energy
certificate may lose ε times the unresolved within-cluster variance. -/
theorem two_scale_gap {W B Di Dc gi gc ε : ℝ}
    (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hIntra : gi*W ≤ Di) (hCross : gc*B-ε*W ≤ Dc) :
    min (gi-ε) gc * (W+B) ≤ Di+Dc := by
  have hl := mul_le_mul_of_nonneg_right (min_le_left (gi-ε) gc) hW
  have hr := mul_le_mul_of_nonneg_right (min_le_right (gi-ε) gc) hB
  nlinarith only [hl,hr,hIntra,hCross]

/-- Lowest Rayleigh coefficient for the symmetric two-scale form
gi*x² + gc*y² - 2 ε x y. The off-diagonal coupling must be certified
separately; the old one-sided εW estimate does not imply it. -/
noncomputable def sharpTwoScaleRate (gi gc ε : ℝ) : ℝ :=
  (gi + gc - Real.sqrt ((gi - gc)^2 + 4*ε^2)) / 2

theorem sharpTwoScaleRate_factors (gi gc ε : ℝ) :
    0 ≤ gi - sharpTwoScaleRate gi gc ε ∧
    0 ≤ gc - sharpTwoScaleRate gi gc ε ∧
    (gi - sharpTwoScaleRate gi gc ε) * (gc - sharpTwoScaleRate gi gc ε) = ε^2 := by
  let d := Real.sqrt ((gi-gc)^2+4*ε^2)
  have hd : d^2 = (gi-gc)^2+4*ε^2 :=
    Real.sq_sqrt (by positivity)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hs : |gi-gc|^2 ≤ d^2 := by
    rw [sq_abs, hd]
    nlinarith only [sq_nonneg ε]
  have habs : |gi-gc| ≤ d :=
    (sq_le_sq₀ (abs_nonneg _) hd0).1 hs
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  change 0 ≤ gi-(gi+gc-d)/2 ∧
    0 ≤ gc-(gi+gc-d)/2 ∧
    (gi-(gi+gc-d)/2)*(gc-(gi+gc-d)/2)=ε^2
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith only [hd]

/-- Exact positive-rate criterion; the strict determinant threshold is
required in addition to each positive diagonal rate. -/
theorem sharpTwoScaleRate_pos_iff (gi gc ε : ℝ)
    (hi : 0 < gi) (hc : 0 < gc) :
    0 < sharpTwoScaleRate gi gc ε ↔ ε^2 < gi*gc := by
  let d := Real.sqrt ((gi-gc)^2+4*ε^2)
  have hd : d^2 = (gi-gc)^2+4*ε^2 :=
    Real.sq_sqrt (by positivity)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hsum : 0 < gi+gc := add_pos hi hc
  change 0 < (gi+gc-d)/2 ↔ ε^2 < gi*gc
  constructor
  · intro h
    have ht : d < gi+gc := by linarith
    have hh := (sq_lt_sq₀ hd0 hsum.le).2 ht
    nlinarith only [hh, hd]
  · intro h
    have hh : d^2 < (gi+gc)^2 := by nlinarith only [h, hd]
    have ht := (sq_lt_sq₀ hd0 hsum.le).1 hh
    linarith

/-- The exact square completion exposes the sharp coercivity coefficient.
W and B are nonnegative within/between variance contributions; no physical
energy identity or Navier continuation theorem is asserted. -/
theorem two_scale_sharp_square (gi gc ε W B : ℝ)
    (hε : 0 ≤ ε) (hW : 0 ≤ W) (hB : 0 ≤ B) :
    gi*W+gc*B-2*ε*Real.sqrt W*Real.sqrt B -
      sharpTwoScaleRate gi gc ε*(W+B) =
      (Real.sqrt (gi-sharpTwoScaleRate gi gc ε)*Real.sqrt W -
        Real.sqrt (gc-sharpTwoScaleRate gi gc ε)*Real.sqrt B)^2 := by
  let lam := sharpTwoScaleRate gi gc ε
  obtain ⟨ha, hb, hp⟩ := sharpTwoScaleRate_factors gi gc ε
  change 0 ≤ gi-lam at ha
  change 0 ≤ gc-lam at hb
  change (gi-lam)*(gc-lam)=ε^2 at hp
  have hr : Real.sqrt (gi-lam)*Real.sqrt (gc-lam)=ε := by
    rw [← Real.sqrt_mul ha, hp, Real.sqrt_sq_eq_abs, abs_of_nonneg hε]
  change gi*W+gc*B-2*ε*Real.sqrt W*Real.sqrt B-lam*(W+B) =
    (Real.sqrt (gi-lam)*Real.sqrt W-Real.sqrt (gc-lam)*Real.sqrt B)^2
  symm
  calc
    _ = (Real.sqrt (gi-lam))^2 * (Real.sqrt W)^2 +
        (Real.sqrt (gc-lam))^2 * (Real.sqrt B)^2 -
        2*(Real.sqrt (gi-lam)*Real.sqrt (gc-lam))*Real.sqrt W*Real.sqrt B := by ring
    _ = _ := by
      rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hW, Real.sq_sqrt hB, hr]
      ring

/-- Transfer from a genuine geometric-mean cross-defect estimate.
This is separate from the weaker/different one-sided certificate above. -/
theorem two_scale_gap_mixed {W B Di Dc gi gc ε : ℝ}
    (hW : 0 ≤ W) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hIntra : gi*W ≤ Di)
    (hCross : gc*B-2*ε*Real.sqrt W*Real.sqrt B ≤ Dc) :
    sharpTwoScaleRate gi gc ε * (W+B) ≤ Di+Dc := by
  have hs := two_scale_sharp_square gi gc ε W B hε hW hB
  have hp := sq_nonneg
    (Real.sqrt (gi-sharpTwoScaleRate gi gc ε)*Real.sqrt W -
        Real.sqrt (gc-sharpTwoScaleRate gi gc ε)*Real.sqrt B)
  nlinarith only [hs, hp, hIntra, hCross]

/-- Equality is attained on the scalar quadratic form, including the
decoupled cases. For ε>0 both eigenspace components are positive. The
witness does not promise that a particular additional nonnegative Di/Dc
decomposition or physical trajectory realizes this scalar extreme. -/
theorem two_scale_sharp_attainment (gi gc ε : ℝ) (hε : 0 ≤ ε) :
    ∃ W B : ℝ, 0 ≤ W ∧ 0 ≤ B ∧ 0 < W+B ∧
      sharpTwoScaleRate gi gc ε*(W+B) =
        gi*W+gc*B-2*ε*Real.sqrt W*Real.sqrt B := by
  by_cases hz : ε=0
  · have hlam : sharpTwoScaleRate gi gc ε = min gi gc := by
      rw [sharpTwoScaleRate, hz]
      have hzero : (gi-gc)^2+4*(0:ℝ)^2=(gi-gc)^2 := by ring
      rw [hzero, Real.sqrt_sq_eq_abs]
      by_cases h : gi ≤ gc
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · have h' : gc ≤ gi := le_of_lt (lt_of_not_ge h)
        rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h')]
        ring
    by_cases h : gi ≤ gc
    · refine ⟨1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [hlam]
      simp [hz, min_eq_left h]
    · have h' : gc ≤ gi := le_of_lt (lt_of_not_ge h)
      refine ⟨0, 1, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [hlam]
      simp [hz, min_eq_right h']
  · let lam := sharpTwoScaleRate gi gc ε
    obtain ⟨ha, hb, hp⟩ := sharpTwoScaleRate_factors gi gc ε
    change 0 ≤ gi-lam at ha
    change 0 ≤ gc-lam at hb
    change (gi-lam)*(gc-lam)=ε^2 at hp
    have he : 0 < ε^2 := sq_pos_of_ne_zero hz
    have hh : 0 < (gc-lam)+(gi-lam) := by
      by_contra! hh
      have ha0 : gi-lam=0 := by linarith
      have hb0 : gc-lam=0 := by linarith
      rw [ha0, hb0, zero_mul] at hp
      linarith
    refine ⟨gc-lam, gi-lam, hb, ha, hh, ?_⟩
    have hs := two_scale_sharp_square gi gc ε (gc-lam) (gi-lam) hε hb ha
    change gi*(gc-lam)+gc*(gi-lam)-2*ε*Real.sqrt (gc-lam)*Real.sqrt (gi-lam)-
      lam*((gc-lam)+(gi-lam)) =
        (Real.sqrt (gi-lam)*Real.sqrt (gc-lam)-Real.sqrt (gc-lam)*Real.sqrt (gi-lam))^2 at hs
    have h0 : Real.sqrt (gi-lam)*Real.sqrt (gc-lam)-Real.sqrt (gc-lam)*Real.sqrt (gi-lam)=0 := by ring
    simp only [h0, zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hs
    linarith

/-- No larger uniform Rayleigh coefficient is valid on the declared
nonnegative-variance two-scale model. This is an exact sharp bound. -/
theorem two_scale_sharp_optimal (gi gc ε γ : ℝ) (hε : 0 ≤ ε) :
    (∀ W B : ℝ, 0 ≤ W → 0 ≤ B →
      γ*(W+B) ≤ gi*W+gc*B-2*ε*Real.sqrt W*Real.sqrt B) ↔
      γ ≤ sharpTwoScaleRate gi gc ε := by
  constructor
  · intro h
    obtain ⟨W,B,hW,hB,hpos,he⟩ := two_scale_sharp_attainment gi gc ε hε
    have hh := h W B hW hB
    rw [← he] at hh
    apply (mul_le_mul_iff_right₀ hpos).1
    rw [mul_comm (W+B) γ, mul_comm (W+B) (sharpTwoScaleRate gi gc ε)]
    exact hh
  · intro h W B hW hB
    apply (mul_le_mul_of_nonneg_right h (add_nonneg hW hB)).trans
    calc
      _ ≤ gi*W+(gc*B-2*ε*Real.sqrt W*Real.sqrt B) :=
        two_scale_gap_mixed hW hB hε (le_refl (gi*W))
          (le_refl (gc*B-2*ε*Real.sqrt W*Real.sqrt B))
      _ = _ := by ring

#print axioms Navier.Analysis.CutGap.sharpTwoScaleRate_factors
#print axioms Navier.Analysis.CutGap.sharpTwoScaleRate_pos_iff
#print axioms Navier.Analysis.CutGap.two_scale_sharp_square
#print axioms Navier.Analysis.CutGap.two_scale_gap_mixed
#print axioms Navier.Analysis.CutGap.two_scale_sharp_attainment
#print axioms Navier.Analysis.CutGap.two_scale_sharp_optimal

#print axioms Navier.Analysis.CutGap.weighted_mean
#print axioms Navier.Analysis.CutGap.weighted_square
#print axioms Navier.Analysis.CutGap.cut_energy

#print axioms Navier.Analysis.CutGap.two_scale_gap
#print axioms Navier.Analysis.CutGap.cluster_variance

#print axioms Navier.Analysis.CutGap.rate_le_cut
end Navier.Analysis.CutGap
