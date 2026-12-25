import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Burgers characteristic folds: the ramification-locus carrier

**What this module is.** The inviscid scalar model `u_t + (u²/2)_x = 0` (Burgers) is the place
where "breakdown" and "ramification" become the same statement: the multivalued solution is the
image of the Lagrangian projection `x₀ ↦ x₀ + u₀(x₀) · t`, whose Jacobian here is
`characteristicStretch u₀ t x₀ = 1 + t · u₀'(x₀)`. Gradient blow-up happens exactly where that
determinant vanishes, so the fold (ramification) locus of the projection is its zero set, and the
first fold time is the reciprocal of the sharp negative slope. This module formalizes that
bookkeeping: the characteristic map, its stretch, the fold locus, the sharp two-sided threshold
`t · M⁻ = 1` with `M⁻ = ‖(u₀')⁻‖∞` (injective strictly below, non-injective strictly above), the
gradient catastrophe along a single characteristic, and one computed datum `u₀ = -(1/2) · sin`
whose first fold time is exactly `2 = 1 / ‖u₀'‖∞`, pinned by the witness `x₀ = 0` where the minimum
slope is attained.

**What it is not.** It makes no Navier–Stokes claim: no weak solution, no Leray projector, no
regularity or breakdown statement about `Navier.Problem` / `Navier.OfficialProblem` is proved,
used, or affected here. The 3D energy-method content of this repository does not read these
declarations. The only connection asserted is structural — both are statements about a family of
maps acquiring singular points — and it is established by direct construction in the scalar case,
not by analogy.

**In-repo counterpart (verified, not assumed).** `Analysis.OsgoodBlowupRates.osgood_superlinear_lifespan`
(`Navier/Analysis/OsgoodBlowupRates.lean:193` at trunk `a5bda7a`) bounds a scalar quantity obeying
`Y' ≤ C · Y^p` up to the Osgood lifespan `1 / (C · (p-1) · (Y 0)^(p-1))`. At `p = 2, C = 1` that number
is `1 / Y₀` — the same constant as `1 / negativeSlope u₀` here, because the slope carried by a Burgers
characteristic *is* the quadratic Riccati extremal (`carriedSlope_eq_neg_riccati`), and that extremal
attains `Y' = Y²` with equality and blows up exactly at `1 / Y₀` (`riccati_unbounded`). So the Osgood
leaf's lifespan constant is sharp and the characteristic picture supplies its equality case; the
counterpart is an abstract scalar inequality, not a Navier--Stokes object, so no NS theorem is changed.

**Named future consumer.** A ramification / caustic *counting* front (branch-point counting over a
projection family, the bookkeeping the RH-for-caustics route needs) requires a carrier in which
"shocks = branch points of a projection" is a statement about an actual one-parameter family of
maps. `characteristicMap`, `characteristicStretch` and `foldLocus` are that carrier: such a count
would be phrased on the zero locus of `characteristicStretch` and on the threshold pair
`injective_characteristicMap_of_lt_fold` / `not_injective_characteristicMap_of_gt_fold`. No theorem
in the critical-path `Navier/Analysis` cone consumes this module yet — which is why it sits under
`Navier/Routes/` and is wired into `Navier.lean` only so the axiom auditors and the import-closure
ratchet see it.

**Downstream binding (CATAS-1214-CONNECT, 2026-12-14; comment-only edit, no statement changed).**
`Navier/Routes/RH/CatastropheBridge.lean` connects this carrier to `docs/CATASTROPHE_CONNECTIONS.md`
as checked functions between named sets: the cusp discriminant/cardinality package
(`cuspFold_iff_discrim`, `cuspUniqueRoot_iff`, `cuspFoldBranches`); the exact affine fold
(`affine_injective_iff`, `affine_negativeSlope`, `affine_foldTime_exact`: `t* = -1/beta = 1/M⁻`);
the non-degenerate quadratic `A₁` instance with its caustic fiber trichotomy
(`quadFold_nondegenerate`, `quadFiber_two`/`unique`/`none`, `quadCaustic_eq_discrim`); and the
computed no-fold zone of the similarity branch (`foldMargin_similarity`, `similarity_foldCurve`,
`similarity_rootFoldGap`, with `forwardScalar a z · = characteristicMap (fun w ↦ −z²·w^a) 1 ·`).
The fold-locus claims here are used, not restated: `affine_fold_iff_beta_neg` discharges through
`foldLocus_nonempty_iff` and `affine_injective_of_lt_foldTime` through
`injective_characteristicMap_of_lt_fold`.
-/

set_option autoImplicit false

noncomputable section

namespace Navier.Routes.RH

open Set Filter Topology

/-- The **characteristic map** (Lagrangian projection) of the Burgers initial datum `u₀` at time
`t`: `Φ_t(x₀) = x₀ + u₀(x₀) · t`. Its image is the multivalued classical solution, and its failure
of injectivity is shock formation. -/
def characteristicMap (u₀ : ℝ → ℝ) (t x₀ : ℝ) : ℝ := x₀ + u₀ x₀ * t

/-- The **characteristic stretch**: the Jacobian determinant of the one-dimensional projection
`Φ_t` at the Lagrangian point `x₀`, namely `1 + t · u₀'(x₀)`. Its zero set is the fold locus, and
the classical Burgers gradient is the initial slope divided by this factor. -/
def characteristicStretch (u₀ : ℝ → ℝ) (t x₀ : ℝ) : ℝ := 1 + t * deriv u₀ x₀

@[simp]
theorem characteristicMap_apply (u₀ : ℝ → ℝ) (t x₀ : ℝ) :
    characteristicMap u₀ t x₀ = x₀ + u₀ x₀ * t := rfl

/-- The derivative of the characteristic map is exactly the stretch: the projection is an
immersion at `(x₀, t)` iff `characteristicStretch u₀ t x₀ ≠ 0`. -/
theorem deriv_characteristicMap {u₀ : ℝ → ℝ} (hu : Differentiable ℝ u₀) (t x : ℝ) :
    deriv (characteristicMap u₀ t) x = characteristicStretch u₀ t x := by
  have hfun : characteristicMap u₀ t = fun y : ℝ => y + u₀ y * t := rfl
  have h1 : HasDerivAt (fun y : ℝ => y) (1 : ℝ) x := hasDerivAt_id' x
  have h2 : HasDerivAt (fun y : ℝ => u₀ y * t) (deriv u₀ x * t) x := (hu x).hasDerivAt.mul_const t
  have h : HasDerivAt (fun y : ℝ => y + u₀ y * t) (1 + deriv u₀ x * t) x := h1.add h2
  rw [hfun, h.deriv]
  show (1 + deriv u₀ x * t : ℝ) = characteristicStretch u₀ t x
  rw [show characteristicStretch u₀ t x = 1 + t * deriv u₀ x from rfl]
  ring

/-- **No ramification, hence no shock:** if the stretch stays strictly positive the projection is
strictly increasing, so no two characteristics have crossed. -/
theorem strictMono_characteristicMap_of_pos_stretch {u₀ : ℝ → ℝ} (hu : Differentiable ℝ u₀)
    (t : ℝ) (h : ∀ x, 0 < characteristicStretch u₀ t x) :
    StrictMono (characteristicMap u₀ t) :=
  strictMono_of_deriv_pos fun x => by
    rw [deriv_characteristicMap hu t x]
    exact h x

theorem injective_characteristicMap_of_pos_stretch {u₀ : ℝ → ℝ} (hu : Differentiable ℝ u₀)
    (t : ℝ) (h : ∀ x, 0 < characteristicStretch u₀ t x) :
    Function.Injective (characteristicMap u₀ t) :=
  (strictMono_characteristicMap_of_pos_stretch hu t h).injective

/-- **Existence side with an explicit slope bound.** Any bound `-u₀' ≤ M` makes `Φ_t` injective
while `t · M < 1`: the classical solution survives at least up to the reciprocal of whatever
negative-slope bound is available. -/
theorem injective_characteristicMap_of_slope_bound {u₀ : ℝ → ℝ} (hu : Differentiable ℝ u₀)
    {M t : ℝ} (ht : 0 ≤ t) (hM : ∀ x, -deriv u₀ x ≤ M) (hMt : t * M < 1) :
    Function.Injective (characteristicMap u₀ t) :=
  injective_characteristicMap_of_pos_stretch hu t fun x => by
    have hn : t * (-deriv u₀ x) = -(t * deriv u₀ x) := by ring
    have hle := mul_le_mul_of_nonneg_left (hM x) ht
    rw [hn] at hle
    show (0 : ℝ) < 1 + t * deriv u₀ x
    linarith

/-- The **fold locus** (ramification locus) of the Burgers projection: nonnegative-time Lagrangian
points where the projection stops being an immersion. -/
def foldLocus (u₀ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ characteristicStretch u₀ p.2 p.1 = 0}

/-- **Ramification exists iff the datum has a negative slope**, and the singular time of the
characteristic launched at `x₀` is exactly `-1 / u₀'(x₀)`. This is the branch-locus statement a
counting front needs: the locus is the graph of that function over the negatively-sloped part of
the Lagrangian line. -/
theorem foldLocus_nonempty_iff {u₀ : ℝ → ℝ} :
    (foldLocus u₀).Nonempty ↔ ∃ x, deriv u₀ x < 0 := by
  constructor
  · rintro ⟨⟨x, t⟩, ht, h⟩
    by_contra hc
    push Not at hc
    unfold characteristicStretch at h
    have hge : 0 ≤ t * deriv u₀ x := mul_nonneg ht (hc x)
    linarith
  · rintro ⟨x, hx⟩
    have hb : deriv u₀ x ≠ 0 := ne_of_lt hx
    refine ⟨(x, -1 / deriv u₀ x), ?_, ?_⟩
    · have hn : -1 / deriv u₀ x = -(1 / deriv u₀ x) := by ring
      rw [hn]
      exact neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos zero_le_one (le_of_lt hx))
    · unfold characteristicStretch
      field_simp [hb]
      ring

/-- The **sharp negative slope** `M⁻ = ‖(u₀')⁻‖∞ = ⨆ₓ max(-u₀'(x), 0)`: the exact constant whose
reciprocal is the first fold time. -/
def negativeSlope (u₀ : ℝ → ℝ) : ℝ := ⨆ x, (-deriv u₀ x) ⊔ 0

/-- `M⁻` is finite, i.e. `u₀'` is bounded below. Needed to speak of the reciprocal constant. -/
def hasBoundedNegativeSlope (u₀ : ℝ → ℝ) : Prop :=
  BddAbove (Set.range fun x => (-deriv u₀ x) ⊔ 0)

theorem le_negativeSlope {u₀ : ℝ → ℝ} (hbd : hasBoundedNegativeSlope u₀) (x : ℝ) :
    (-deriv u₀ x) ⊔ 0 ≤ negativeSlope u₀ := le_ciSup hbd x

theorem negativeSlope_nonneg {u₀ : ℝ → ℝ} (hbd : hasBoundedNegativeSlope u₀) :
    (0 : ℝ) ≤ negativeSlope u₀ :=
  le_trans le_sup_right (le_negativeSlope hbd 0)

/-- **Fold threshold, existence side.** Below the reciprocal of the sharp negative slope the
characteristic projection is injective: no shock has formed. With `M⁻ = 0` (non-decreasing data)
the hypothesis `t · M⁻ < 1` holds for every `t`, which is exactly the statement that rarefaction
data never branch. -/
theorem injective_characteristicMap_of_lt_fold {u₀ : ℝ → ℝ} (hu : Differentiable ℝ u₀)
    (hbd : hasBoundedNegativeSlope u₀) {t : ℝ} (ht : 0 ≤ t) (h : t * negativeSlope u₀ < 1) :
    Function.Injective (characteristicMap u₀ t) :=
  injective_characteristicMap_of_slope_bound hu ht
    (fun x => le_trans le_sup_left (le_negativeSlope hbd x)) h

/-- **A fold breaks injectivity.** For a bounded `C¹` datum, if the stretch is negative somewhere
then the projection is not injective: the characteristic that folded back returns to a value
already taken, so the classical solution has been replaced by a shock. The proof is a direct
intermediate-value argument — no monotone-classification detour, and no differentiability of `u₀'`
beyond continuity. -/
theorem not_injective_characteristicMap_of_exists_neg_stretch
    {u₀ : ℝ → ℝ} (hu : ContDiff ℝ 1 u₀) {t : ℝ} (ht : 0 ≤ t) {B : ℝ} (hB : ∀ x, |u₀ x| ≤ B)
    (h : ∃ x, characteristicStretch u₀ t x < 0) :
    ¬ Function.Injective (characteristicMap u₀ t) := by
  obtain ⟨x₀, hx₀⟩ := h
  have hC1 : ContDiff ℝ 1 (characteristicMap u₀ t) := by
    show ContDiff ℝ 1 (fun y : ℝ => y + u₀ y * t)
    exact ContDiff.add contDiff_id (hu.mul contDiff_const)
  have hdiff : Differentiable ℝ (characteristicMap u₀ t) := hC1.differentiable_one
  have hdiffu : Differentiable ℝ u₀ := hu.differentiable_one
  have hc : Continuous (deriv (characteristicMap u₀ t)) := hC1.continuous_deriv_one
  have hneg : deriv (characteristicMap u₀ t) x₀ < 0 := by
    rw [deriv_characteristicMap hdiffu t x₀]
    exact hx₀
  -- the negativity of the stretch persists on a ball around `x₀`
  have hlim : Tendsto (fun y => deriv (characteristicMap u₀ t) y) (𝓝 x₀)
      (𝓝 (deriv (characteristicMap u₀ t) x₀)) := hc.continuousAt
  rw [Metric.tendsto_nhds_nhds] at hlim
  obtain ⟨δ, hδ0, hδ⟩ := hlim (-(deriv (characteristicMap u₀ t) x₀) / 2) (by linarith)
  set y₁ := x₀ + min δ 1 / 2 with hy1def
  have hmid : (0 : ℝ) < min δ 1 / 2 :=
    div_pos (lt_min_iff.mpr ⟨hδ0, zero_lt_one⟩) two_pos
  have hy1x : x₀ < y₁ := by rw [hy1def]; linarith
  have hball : ∀ y ∈ Icc x₀ y₁, dist y x₀ < δ := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    rw [hy1def] at hy2
    rw [Real.dist_eq, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y - x₀)]
    linarith [min_le_left δ 1]
  have hderivNeg : ∀ y ∈ interior (Icc x₀ y₁), deriv (characteristicMap u₀ t) y < 0 := by
    intro y hy
    rw [interior_Icc] at hy
    have hlt := hδ (hball y ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
    rw [Real.dist_eq] at hlt
    have hle : deriv (characteristicMap u₀ t) y - deriv (characteristicMap u₀ t) x₀ ≤
        |deriv (characteristicMap u₀ t) y - deriv (characteristicMap u₀ t) x₀| := le_abs_self _
    linarith
  have hanti : StrictAntiOn (characteristicMap u₀ t) (Icc x₀ y₁) :=
    strictAntiOn_of_deriv_neg (convex_Icc x₀ y₁) (hdiff.continuous.continuousOn) hderivNeg
  have hlt₁ : characteristicMap u₀ t y₁ < characteristicMap u₀ t x₀ :=
    hanti (mem_Icc.mpr ⟨le_refl x₀, hy1x.le⟩) (mem_Icc.mpr ⟨hy1x.le, le_refl y₁⟩) hy1x
  -- `Φ y = y + t · u₀ y ≥ y - t · B`: the projection escapes to `+∞` on the right
  have hgrow : ∀ y, y - t * B ≤ characteristicMap u₀ t y := by
    intro y
    show y - t * B ≤ y + u₀ y * t
    have hay : |t * u₀ y| ≤ t * B := by
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (hB y) ht
    have hlow : -(t * B) ≤ t * u₀ y := (abs_le.mp hay).1
    linarith [show t * u₀ y = u₀ y * t by ring]
  obtain ⟨y₂, hy21, hy2⟩ :
      ∃ y₂, y₁ < y₂ ∧ characteristicMap u₀ t x₀ < characteristicMap u₀ t y₂ := by
    use max y₁ (characteristicMap u₀ t x₀ + t * B + 1) + 1
    refine ⟨by linarith [le_max_left y₁ (characteristicMap u₀ t x₀ + t * B + 1)], ?_⟩
    have hg := hgrow (max y₁ (characteristicMap u₀ t x₀ + t * B + 1) + 1)
    linarith [le_max_right y₁ (characteristicMap u₀ t x₀ + t * B + 1)]
  have hcont : ContinuousOn (characteristicMap u₀ t) (Icc y₁ y₂) :=
    hdiff.continuous.continuousOn
  have hmem : characteristicMap u₀ t x₀ ∈
      Ioo (characteristicMap u₀ t y₁) (characteristicMap u₀ t y₂) := ⟨hlt₁, hy2⟩
  obtain ⟨c, ⟨hc1, hc2⟩, hcφ⟩ := intermediate_value_Ioo (le_of_lt hy21) hcont hmem
  rintro hinj
  have hceq := hinj hcφ
  linarith

/-- **Fold threshold, breakdown side.** Above the reciprocal of the sharp negative slope the
characteristic projection has crossed characteristics, i.e. it is not injective. Together with
`injective_characteristicMap_of_lt_fold` this pins the first fold time to the exact constant
`1 / M⁻`; the borderline `t · M⁻ = 1` is genuinely data-dependent (`sineDatum_foldTime_ge` and
`sineDatum_fold_at_two` below exhibit it for the computed datum). -/
theorem not_injective_characteristicMap_of_gt_fold
    {u₀ : ℝ → ℝ} (hu : ContDiff ℝ 1 u₀) {B : ℝ} (hB : ∀ x, |u₀ x| ≤ B)
    (hbd : hasBoundedNegativeSlope u₀) {t : ℝ} (ht : 0 ≤ t) (h : 1 < t * negativeSlope u₀) :
    ¬ Function.Injective (characteristicMap u₀ t) := by
  refine not_injective_characteristicMap_of_exists_neg_stretch hu ht hB ?_
  have ht0 : 0 < t := by
    by_contra hc
    push Not at hc
    have : t = 0 := by linarith
    rw [this, zero_mul] at h
    linarith
  have hns : 0 < negativeSlope u₀ := by
    by_contra hc
    push Not at hc
    have : t * negativeSlope u₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hc
    linarith
  have hlt : 1 / t < negativeSlope u₀ := by
    have h2 : negativeSlope u₀ - 1 / t = (negativeSlope u₀ * t - 1) / t := by field_simp
    have hpos : 0 < negativeSlope u₀ - 1 / t := by
      rw [h2]
      refine div_pos ?_ ht0
      rw [mul_comm]
      linarith
    linarith
  obtain ⟨x, hx⟩ := lt_ciSup_iff hbd |>.mp hlt
  obtain (hd | hd) := lt_sup_iff.mp hx
  · refine ⟨x, ?_⟩
    show (1 : ℝ) + t * deriv u₀ x < 0
    have hmul := mul_lt_mul_of_pos_left hd ht0
    have hcanc : t * (1 / t) = (1 : ℝ) := by field_simp
    rw [hcanc] at hmul
    have hrew : t * (-deriv u₀ x) = -(t * deriv u₀ x) := by ring
    rw [hrew] at hmul
    linarith
  · exfalso
    linarith [div_nonneg zero_le_one ht0.le]

/-- The slope carried by the characteristic launched at `x₀`. For a classical Burgers solution one
has `u_x(Φ_t(x₀), t) = u₀'(x₀) / (1 + t · u₀'(x₀))`, so the stretch is the amplification factor
and its vanishing is the gradient catastrophe. -/
def carriedSlope (u₀ : ℝ → ℝ) (t x₀ : ℝ) : ℝ := deriv u₀ x₀ / characteristicStretch u₀ t x₀

/-- **Gradient catastrophe.** Along a characteristic whose initial slope is negative, the carried
gradient becomes arbitrarily negative as that characteristic's fold time is approached from below:
the classical solution blows up exactly when the projection ramifies. -/
theorem exists_carriedSlope_lt {u₀ : ℝ → ℝ} {x₀ b C : ℝ} (hb : deriv u₀ x₀ = b) (hb0 : b < 0)
    (hC : C < 0) : ∃ t, 0 ≤ t ∧ t < -(1 / b) ∧ carriedSlope u₀ t x₀ < C := by
  have hbne : b ≠ 0 := ne_of_lt hb0
  have hCne : C ≠ 0 := ne_of_lt hC
  set t₀ := -(1 / b) with ht0def
  have ht0 : (0 : ℝ) < t₀ := by
    rw [ht0def]
    have : 1 / b < 0 := div_neg_of_pos_of_neg zero_lt_one hb0
    linarith
  have hnegC : (0 : ℝ) < -(1 / C) := neg_pos.mpr (div_neg_of_pos_of_neg zero_lt_one hC)
  have hminpos : (0 : ℝ) < min t₀ (-(1 / C)) := lt_min_iff.mpr ⟨ht0, hnegC⟩
  set η := min t₀ (-(1 / C)) / 2 with hηdef
  have hη0 : (0 : ℝ) < η := div_pos hminpos two_pos
  have hηltT : η < t₀ := lt_of_lt_of_le (half_lt_self hminpos) (min_le_left _ _)
  have hηltC : η < -(1 / C) := lt_of_lt_of_le (half_lt_self hminpos) (min_le_right _ _)
  refine ⟨t₀ - η, le_of_lt (by linarith), by linarith, ?_⟩
  have hstretch : (1 : ℝ) + (t₀ - η) * b = -(η * b) := by
    rw [ht0def]
    field_simp [hbne]
    ring
  show carriedSlope u₀ (t₀ - η) x₀ < C
  show deriv u₀ x₀ / (1 + (t₀ - η) * deriv u₀ x₀) < C
  rw [hb, hstretch]
  have heq : b / (-(η * b)) = -(1 / η) := by field_simp [hbne, hη0.ne']
  rw [heq]
  have hrecip : (1 : ℝ) / -(1 / C) < 1 / η := one_div_lt_one_div_of_lt hη0 hηltC
  have hinv : (1 : ℝ) / -(1 / C) = -C := by field_simp
  rw [hinv] at hrecip
  linarith

section SineDatum

/-- A computed Burgers datum: `u₀(x) = -(1/2) sin x`. It is bounded and `C^∞`, its slope satisfies
`min u₀' = -‖u₀'‖∞ = -1/2`, so its first fold time is exactly `1 / ‖u₀'‖∞ = 2` — the
`1 / |min u₀'|` constant of the Lax–Oleinik picture, pinned by the attaining witness `x₀ = 0`. -/
def sineDatum : ℝ → ℝ := fun x => (-1 / 2) * Real.sin x

theorem sineDatum_contDiff : ContDiff ℝ 1 sineDatum :=
  ContDiff.mul contDiff_const Real.contDiff_sin

theorem deriv_sineDatum (x : ℝ) : deriv sineDatum x = (-1 / 2) * Real.cos x :=
  ((Real.hasDerivAt_sin x).const_mul (-1 / 2)).deriv

theorem sineDatum_bdd : ∀ x, |sineDatum x| ≤ 1 / 2 := by
  intro x
  show |(-1 / 2) * Real.sin x| ≤ 1 / 2
  have habs : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [abs_mul, habs]
  linarith [Real.abs_sin_le_one x]

theorem sineDatum_bdd_deriv : ∀ x, |deriv sineDatum x| ≤ 1 / 2 := by
  intro x
  rw [deriv_sineDatum]
  show |(-1 / 2) * Real.cos x| ≤ 1 / 2
  have habs : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [abs_mul, habs]
  linarith [Real.abs_cos_le_one x]

theorem sineDatum_hasBoundedNegativeSlope : hasBoundedNegativeSlope sineDatum :=
  ⟨1 / 2, fun y hy => by
    obtain ⟨x, rfl⟩ := hy
    refine sup_le_iff.mpr ⟨?_, by linarith⟩
    rw [deriv_sineDatum]
    linarith [Real.cos_le_one x]⟩

/-- **Exact constant.** The sharp negative slope of `sineDatum` is `1/2`, attained at `x₀ = 0`, so
the first fold time `1 / M⁻` is exactly `2 = 1 / ‖u₀'‖∞`. -/
theorem negativeSlope_sineDatum : negativeSlope sineDatum = 1 / 2 := by
  apply le_antisymm
  · refine ciSup_le fun x => sup_le_iff.mpr ⟨?_, by linarith⟩
    rw [deriv_sineDatum]
    linarith [Real.cos_le_one x]
  · have h0 : (-deriv sineDatum 0) ⊔ 0 = (1 : ℝ) / 2 := by
      rw [deriv_sineDatum, Real.cos_zero]
      norm_num
    rw [← h0]
    exact le_ciSup sineDatum_hasBoundedNegativeSlope 0

theorem sineDatum_injective_of_lt (t : ℝ) (ht : 0 ≤ t) (h : t < 2) :
    Function.Injective (characteristicMap sineDatum t) :=
  injective_characteristicMap_of_lt_fold sineDatum_contDiff.differentiable_one
    sineDatum_hasBoundedNegativeSlope ht (by
      rw [negativeSlope_sineDatum]
      linarith)

theorem sineDatum_not_injective_of_gt (t : ℝ) (h : 2 < t) :
    ¬ Function.Injective (characteristicMap sineDatum t) :=
  not_injective_characteristicMap_of_gt_fold sineDatum_contDiff sineDatum_bdd
    sineDatum_hasBoundedNegativeSlope (show (0 : ℝ) ≤ t by linarith)
    (show (1 : ℝ) < t * negativeSlope sineDatum by
      rw [negativeSlope_sineDatum]; linarith)

/-- **Every** fold point of `sineDatum` lies at time at least `2`, so `2` is the first fold time. -/
theorem sineDatum_foldTime_ge {p : ℝ × ℝ} (hp : p ∈ foldLocus sineDatum) : (2 : ℝ) ≤ p.2 := by
  obtain ⟨ht, h⟩ := hp
  unfold characteristicStretch at h
  rw [deriv_sineDatum] at h
  have hcos : (0 : ℝ) < Real.cos p.1 := by
    by_contra hc
    push Not at hc
    have h1 : (-1 / 2 : ℝ) * Real.cos p.1 ≥ 0 := by linarith
    have h2 : p.2 * ((-1 / 2 : ℝ) * Real.cos p.1) ≥ 0 := mul_nonneg ht h1
    linarith
  have hmul : p.2 * Real.cos p.1 = (2 : ℝ) := by
    ring_nf at h ⊢
    linarith
  have hle : p.2 * Real.cos p.1 ≤ p.2 :=
    (mul_le_mul_of_nonneg_left (Real.cos_le_one p.1) ht).trans (le_of_eq (by ring))
  linarith

/-- `2` is attained as a fold time, at the single Lagrangian point `x₀ = 0` where the slope is
minimal: the first fold time of `sineDatum` is exactly `2`. -/
theorem sineDatum_fold_at_two : (0, 2) ∈ foldLocus sineDatum :=
  ⟨by linarith, by
    unfold characteristicStretch
    rw [deriv_sineDatum, Real.cos_zero]
    ring⟩

/-- **The threshold is attained from below as well:** `x ↦ x - sin x` is strictly increasing, so
`Φ₂` is still injective. For this datum the characteristic projection is injective for every
`t ≤ 2` and non-injective for every `t > 2`, which is why the borderline `t · M⁻ = 1` cannot be
decided from `M⁻` alone. -/
theorem sineDatum_injective_at_foldTime :
    Function.Injective (characteristicMap sineDatum 2) := by
  have habs_sin : ∀ {x : ℝ}, 0 < x → |Real.sin x| < x := by
    intro x hx
    by_cases hsin : 0 ≤ Real.sin x
    · rw [abs_of_nonneg hsin]
      exact Real.sin_lt hx
    · rw [abs_of_neg (by linarith)]
      have hx1 : (1 : ℝ) < x := by
        by_contra hc
        push Not at hc
        have hpos : 0 < Real.sin x :=
          Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_gt_three]⟩
        linarith
      linarith [Real.neg_one_le_sin x]
  have hfun : characteristicMap sineDatum 2 = fun x : ℝ => x - Real.sin x := by
    funext x
    show x + sineDatum x * 2 = x - Real.sin x
    rw [show sineDatum x = (-1 / 2) * Real.sin x from rfl]
    ring
  rw [hfun]
  have hmono : StrictMono (fun x : ℝ => x - Real.sin x) := by
    intro a b hab
    have hpos : (0 : ℝ) < (b - a) / 2 := by linarith
    have h2 : Real.sin b - Real.sin a = 2 * Real.cos ((a + b) / 2) * Real.sin ((b - a) / 2) := by
      have hm : b = (a + b) / 2 + (b - a) / 2 := by ring
      have hn : a = (a + b) / 2 - (b - a) / 2 := by ring
      rw [hm, hn, Real.sin_add, Real.sin_sub]
      ring
    have hcos : |Real.cos ((a + b) / 2)| ≤ 1 := Real.abs_cos_le_one _
    have hsin : |Real.sin ((b - a) / 2)| < (b - a) / 2 := habs_sin hpos
    have ham : |Real.cos ((a + b) / 2) * Real.sin ((b - a) / 2)|
        = |Real.cos ((a + b) / 2)| * |Real.sin ((b - a) / 2)| := abs_mul _ _
    have hlt : Real.sin b - Real.sin a < b - a := by
      rw [h2]
      nlinarith [le_abs_self (Real.cos ((a + b) / 2) * Real.sin ((b - a) / 2)), ham, hcos, hsin,
        abs_nonneg (Real.cos ((a + b) / 2)), abs_nonneg (Real.sin ((b - a) / 2))]
    linarith
  exact hmono.injective

/-- The first ramification point of `sineDatum` is **degenerate**: the tangential derivative of the
stretch also vanishes there. A generic datum gives a fold (quadratic contact, a non-degenerate
branch point, countable with multiplicity one); this symmetric datum has cubic contact
(`x - sin x ≈ x³/6` near `0`), which is exactly the mechanism behind
`sineDatum_injective_at_foldTime` — reaching `t · M⁻ = 1` does not by itself create a shock. -/
theorem sineDatum_first_fold_degenerate :
    deriv (fun x => characteristicStretch sineDatum 2 x) 0 = 0 := by
  have hfun : (fun x : ℝ => characteristicStretch sineDatum 2 x) = fun x => 1 - Real.cos x := by
    funext x
    unfold characteristicStretch
    rw [deriv_sineDatum]
    ring
  have h : deriv (fun x : ℝ => 1 - Real.cos x) 0 = 0 := by
    have hc1 : HasDerivAt (fun x : ℝ => (1 : ℝ)) 0 0 := hasDerivAt_const 0 (1 : ℝ)
    have hc2 : HasDerivAt Real.cos (-Real.sin 0) 0 := Real.hasDerivAt_cos 0
    have hd : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (0 - -Real.sin 0) 0 := hc1.sub hc2
    rw [hd.deriv, Real.sin_zero]
    ring
  rw [hfun, h]

end SineDatum


section Riccati

/-- The **quadratic Osgood extremal** with initial value `y₀`: the `p = 2, C = 1` solution of the
Riccati equation `Y' = Y²`, i.e. `Y(t) = y₀ / (1 - y₀ · t)`, defined while `y₀ · t < 1`. -/
def riccati (y₀ t : ℝ) : ℝ := y₀ / (1 - y₀ * t)

theorem riccati_zero (y₀ : ℝ) : riccati y₀ 0 = y₀ := by
  show y₀ / (1 - y₀ * 0) = y₀
  rw [mul_zero, sub_zero, div_one]

/-- **Equality case of the quadratic Osgood law:** the extremal solves `Y' = Y²` exactly, so the
superlinear inequality `Y' ≤ C · Y^p` of `osgood_superlinear_lifespan` is tight at `p = 2, C = 1`. -/
theorem deriv_riccati {y₀ t : ℝ} (hden : (1 : ℝ) - y₀ * t ≠ 0) :
    deriv (riccati y₀) t = (riccati y₀ t) ^ 2 := by
  have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
  have h2 : HasDerivAt (fun s : ℝ => y₀ * s) y₀ t := by
    have hh := HasDerivAt.const_mul y₀ (hasDerivAt_id' t)
    rwa [mul_one] at hh
  have hd : HasDerivAt (fun s : ℝ => 1 - y₀ * s) (-y₀) t := by
    have hh : HasDerivAt (fun s : ℝ => (1 : ℝ) - y₀ * s) (0 - y₀) t := h1.sub h2
    rwa [zero_sub] at hh
  have hi : HasDerivAt (fun s : ℝ => (1 - y₀ * s)⁻¹) (-(-y₀) / (1 - y₀ * t) ^ 2) t :=
    hd.inv hden
  have hmul : HasDerivAt (riccati y₀) (y₀ * (-(-y₀) / (1 - y₀ * t) ^ 2)) t :=
    hi.const_mul y₀
  rw [hmul.deriv]
  show y₀ * (-(-y₀) / (1 - y₀ * t) ^ 2) = (y₀ / (1 - y₀ * t)) ^ 2
  field_simp [hden]

/-- **The bridge.** The slope carried by the Burgers characteristic launched at `x₀` is the negative
of the quadratic Osgood extremal started at its own initial steepness `y₀ = -u₀'(x₀)`. This is the
identity that makes `1 / negativeSlope u₀` and the `p = 2, C = 1` Osgood lifespan
`1 / (C · (p-1) · (Y 0)^(p-1))` of `Analysis.OsgoodBlowupRates.osgood_superlinear_lifespan`
(`Navier/Analysis/OsgoodBlowupRates.lean:193`, trunk `a5bda7a`) the same number. -/
theorem carriedSlope_eq_neg_riccati {u₀ : ℝ → ℝ} {x₀ y₀ t : ℝ} (hy : -deriv u₀ x₀ = y₀)
    (ht : t * y₀ < 1) : carriedSlope u₀ t x₀ = -riccati y₀ t := by
  have hbd : deriv u₀ x₀ = -y₀ := by linarith
  show deriv u₀ x₀ / (1 + t * deriv u₀ x₀) = -(y₀ / (1 - y₀ * t))
  rw [hbd]
  rw [show (1 : ℝ) + t * (-y₀) = 1 - y₀ * t by ring]
  have hne : (1 : ℝ) - y₀ * t ≠ 0 := by nlinarith
  field_simp [hne]

/-- **Sharpness.** For every `y₀ > 0` the extremal is unbounded on `[0, 1/y₀)`: the quadratic Osgood
lifespan constant cannot be increased. The characteristic picture reaches the same number not as an
a-priori bound but as an actual fold time (`foldLocus`, `not_injective_characteristicMap_of_gt_fold`). -/
theorem riccati_unbounded {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∀ M, ∃ t ∈ Set.Ico 0 (1 / y₀), M < riccati y₀ t := by
  intro M
  obtain ⟨B, hB0, hMB⟩ : ∃ B : ℝ, 0 < B ∧ M < B := by
    refine ⟨max 1 (M + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    cases lt_or_ge M 1 with
    | inl h => linarith [le_max_left (1 : ℝ) (M + 1)]
    | inr h => linarith [le_max_right (1 : ℝ) (M + 1)]
  have h1y0 : (0 : ℝ) < 1 / y₀ := div_pos zero_lt_one hy₀
  set δ := min (1 / y₀) (1 / B) / 2 with hδdef
  have hmin : (0 : ℝ) < min (1 / y₀) (1 / B) :=
    lt_min_iff.mpr ⟨h1y0, div_pos zero_lt_one hB0⟩
  have hδ0 : (0 : ℝ) < δ := div_pos hmin two_pos
  have hδT : δ < 1 / y₀ := lt_of_lt_of_le (half_lt_self hmin) (min_le_left _ _)
  have hδB : δ < 1 / B := lt_of_lt_of_le (half_lt_self hmin) (min_le_right _ _)
  use 1 / y₀ - δ
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have hden : (1 : ℝ) - y₀ * (1 / y₀ - δ) = y₀ * δ := by
    have hy : y₀ * (1 / y₀) = 1 := by field_simp
    nlinarith
  show M < y₀ / (1 - y₀ * (1 / y₀ - δ))
  rw [hden]
  have hval : y₀ / (y₀ * δ) = 1 / δ := by field_simp
  rw [hval]
  have hrec : 1 / (1 / B) < 1 / δ := one_div_lt_one_div_of_lt hδ0 hδB
  have h1B : (1 : ℝ) / (1 / B) = B := by field_simp
  rw [h1B] at hrec
  linarith

end Riccati

end Navier.Routes.RH
