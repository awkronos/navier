import Navier.Routes.RH.CharacteristicFold
import Navier.Construction.SimilarityCoordinates
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-!
# Catastrophe bridge: the cusp normal form, the fold of characteristics, and the similarity root

**What this module is.** A checked connection between two pieces of this repository that previously
only shared vocabulary: the ramification-locus carrier `Navier/Routes/RH/CharacteristicFold.lean`
(trunk `f094c1c6`) and the catastrophe-theory note `docs/CATASTROPHE_CONNECTIONS.md`. Every bridge
below is a theorem about named functions between named sets; no statement here is obtained by
matching the word "catastrophe". Three concrete bridges:

1. **CUSP ↔ FOLD** (`section Cusp`, `section Affine`). The cusp potential `V(x;a,b) = x⁴/4 + ax²/2 + bx`
   of the doc has equilibrium set `equilibriumCubic a b x = 0`, whose cardinality changes exactly on
   the doc's discriminant locus `cuspDiscriminant a b = 0`: three equilibria strictly below it
   (`cusp_three_roots_of_discrim_neg`, `cusp_roots3_imp_discrim_neg`), a unique one strictly above
   (`cuspUniqueRoot_iff`), a double root exactly on it (`cuspFold_iff_discrim`,
   `cuspDoubleRoot_of_D_zero`), and over `a < 0` the locus splits into the two branches
   `b = ±2·(−a/3)^{3/2}` meeting only at the cusp point (`cuspFoldBranches`). On the carrier side,
   for the affine datum `affineDatum α β x = α + βx` the characteristic projection is
   `characteristicMap (affineDatum α β) t x = (1 + β·t)·x + α·t`, so it is injective iff
   `1 + β·t ≠ 0` (`affine_injective_iff`); its fold locus is nonempty iff `β < 0`
   (`affine_fold_iff_beta_neg`, discharged through the carrier's `foldLocus_nonempty_iff`), the sharp
   negative slope is `M⁻ = (−β) ⊔ 0` (`affine_negativeSlope`), and where the fold exists its time is
   exactly `t* = −1/β = 1/M⁻` (`affine_foldTime_exact`). `cuspFoldCardinalityEquivalence` makes the
   equivalence explicit: the projection has a non-singleton fiber exactly on the negative-slope
   half-plane — the affine avatar of the cubic side's discriminant-vanishing locus.
2. **NO-FOLD ZONE** (`section Similarity`). The doc's similarity root
   `forwardScalar a z q = q − z²·q^a` (`a = 2h`) is the carrier's `characteristicMap` at time `1` of
   the datum `w ↦ −z²·w^a` (`forwardScalar_charMap`), whose stretch is the module's `scalarSlope`
   (`deriv_forwardScalar`). The doc's certificate holds quantitatively: at every root,
   `scalarSlope a z q = 1 − a + a·τ/q` (`foldMargin_similarity`), which is `> 1 − a` for `τ > 0`
   (`foldMargin_strict`) — so no physical root is ever a double root (`similarity_no_fold`), and the
   fold curve of the whole family is computed exactly as `τ = −(1−a)/a·(a·z²)^{1/(1−a)}`, strictly
   negative (`similarity_foldCurve`): the half-plane `τ > 0` lies in the regular locus. The physical
   root sits beyond the fold point in the natural `q^{1−a}` coordinate by `τ·q^{−a} + (1−a)·z²`
   (`similarity_rootFoldGap`), and `foldFree_characteristic_of_slope_bound` exports the margin in
   the carrier's own `foldLocus`/stretch vocabulary: slope-bounded data with `t·M < 1` stay
   `1 − t·M` away from every fold point.
3. **ARNOLD BOOKKEEPING (declared boundary).** The labels `A₁` (fold) and `A₂` (cusp) are used as
   organizing names, exactly as the doc uses them, and what is proved are named example instances,
   NOT a classification. The `A₁` instance is the quadratic datum (`section Quadratic`): for
   `t ≠ 0`, `δ ≠ 0` the characteristic projection has a unique fold point whose second derivative
   there is `2·δ·t ≠ 0` (`quadFold_nondegenerate`) — quadratic contact, the generic non-degenerate
   ramification; the carrier's `sineDatum_first_fold_degenerate` shows its own first fold lacks this
   (cubic contact). Across the caustic curve `y = quadCaustic γ β δ t` the fiber cardinality jumps
   `0 ↔ 2` (`quadFiber_two`, `quadFiber_unique`, `quadFiber_none`), and the caustic is exactly the
   vanishing locus of the induced quadratic discriminant `(1+βt)² − 4(tδ)(tγ−y)`
   (`quadDiscrim_eq`). The `A₂` instance is the doc's own two-parameter polynomial family `V(x;a,b)`
   (the branch theorem `cuspFoldBranches`) together with one computed slice of this repository's own
   construction data: at `a = 1/3` (i.e. `2h = 1/3`, `h = 1/6`, the threshold exponent of the doc's
   scaling-law paragraph) the similarity fold curve is exactly the semicubical parabola
   `τ = −2/(3√3)·|z|³` (`similarity_foldCurve_oneThird`). As `docs/CATASTROPHE_CONNECTIONS.md` states
   and this module repeats: normal-form reasoning organizes parameter sweeps; it is not a
   classification of all singularities of an infinite-dimensional evolution PDE, and nothing here
   is, or claims, a Navier–Stokes regularity or breakdown statement. The critical path
   `Navier/Analysis`, `Navier/Problem`, `Navier/OfficialProblem` does not read these declarations.

**Cross-repo bind check (measured 2026-12-14, lane CATAS-1214-CONNECT, this commit).**
`reality/Reality/Cosmology/NavierBlowupIntegration.lean` imports
`Navier.Breakdown.{ConstructedBreakdown, DeadlineParameterizedWholeSpaceBreakdown}`,
`Navier.Analysis.BealeKatoMajda`, `Navier.Analysis.SelectedCandidateEnergy`; a per-file grep for
fold / foldLocus / catastrophe / cusp / discriminant / characteristic returns nothing, and it reads
no ramification object: **typed-absent** (the "Blowup" in its name refers to the qualitative
breakdown surfaces). `~/quantum`: zero files contain `catastrophe`; every `characteristic` hit is
field characteristic or an indicator function. `~/fermat`: zero `catastrophe` hits at all:
**typed-absent**. The only catastrophe-word Lean-adjacent hit is the doc-comment relay at
`reality/Reality/Dynamics/BodmerWitten.lean:453` ("G₂ no-catastrophe argument — informal RELAY-tier
prose"), which is prose, not an object, and is not a bind. No cross-repo module consumes
`CharacteristicFold` or this bridge.

**Named consumer.** The branch-point counting front named in the carrier's header needs the
cusp/fold dictionary: `equilibriumCubic`/`cuspDiscriminant` (degree-side) ↔
`characteristicStretch`/`foldLocus` (projection-side), with the affine case airtight
(`affine_injective_iff`, `affine_foldTime_exact`) and the quadratic case showing genuine
non-degenerate `A₁` structure (`quadFold_nondegenerate`, fiber trichotomy).
-/

set_option autoImplicit false

noncomputable section

namespace Navier.Routes.RH.Catastrophe

open Set
open Navier.Construction.SimilarityCoordinates

section Cusp

/-- The cusp potential of `docs/CATASTROPHE_CONNECTIONS.md`: `V(x;a,b) = x⁴/4 + ax²/2 + bx`. -/
def cuspPotential (a b x : ℝ) : ℝ := x ^ 4 / 4 + a * x ^ 2 / 2 + b * x

/-- The equilibrium equation of `cuspPotential`: `∂V/∂x = 0` is `x³ + ax + b = 0`. -/
def equilibriumCubic (a b x : ℝ) : ℝ := x ^ 3 + a * x + b

/-- The doc's discriminant: the cusp of `x³ + ax + b` is the zero locus of `4a³ + 27b²`. -/
def cuspDiscriminant (a b : ℝ) : ℝ := 4 * a ^ 3 + 27 * b ^ 2

/-- The doc's equilibrium equation is literally the derivative of the doc's potential:
`∂V/∂x = x³ + ax + b`. The zero set whose cardinality changes is `∂V/∂x`'s. -/
theorem deriv_cuspPotential (a b x : ℝ) :
    deriv (cuspPotential a b) x = equilibriumCubic a b x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 4) (4 * x ^ 3) x := hasDerivAt_pow 4 x
  have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun y : ℝ => (y : ℝ)) 1 x := hasDerivAt_id' x
  have h4 : HasDerivAt (fun y : ℝ => (b : ℝ)) 0 x := hasDerivAt_const x b
  have h12 : HasDerivAt (fun y : ℝ => y ^ 4 / 4 + a * y ^ 2 / 2)
      ((4 * x ^ 3) / 4 + a * (2 * x ^ (2 - 1)) / 2) x :=
    (h1.div_const 4).add ((h2.const_mul a).div_const 2)
  have hs : HasDerivAt (fun y : ℝ => y ^ 4 / 4 + a * y ^ 2 / 2 + b * y)
      ((4 * x ^ 3) / 4 + a * (2 * x ^ (2 - 1)) / 2 + b * 1) x := h12.add (h3.const_mul b)
  have hfun : (fun y : ℝ => y ^ 4 / 4 + a * y ^ 2 / 2 + b * y) = cuspPotential a b := rfl
  rw [hfun] at hs
  rw [hs.deriv]
  have hp1 : (x : ℝ) ^ (2 - 1) = x := by norm_num
  show ((4 * x ^ 3) / 4 + a * (2 * x ^ (2 - 1)) / 2 + b * 1 : ℝ) = x ^ 3 + a * x + b
  rw [hp1]
  ring

theorem hasDerivAt_equilibriumCubic (a b x : ℝ) :
    HasDerivAt (equilibriumCubic a b) (3 * x ^ 2 + a) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := hasDerivAt_pow 3 x
  have h2 : HasDerivAt (fun y : ℝ => (y : ℝ)) 1 x := hasDerivAt_id' x
  have h3 : HasDerivAt (fun y : ℝ => (b : ℝ)) 0 x := hasDerivAt_const x b
  have h12 : HasDerivAt (fun y : ℝ => y ^ 3 + a * y) (3 * x ^ 2 + a * 1) x :=
    h1.add (h2.const_mul a)
  have hs : HasDerivAt (fun y : ℝ => y ^ 3 + a * y + b) (3 * x ^ 2 + a * 1 + 0) x :=
    h12.add h3
  have hfun : (fun y : ℝ => y ^ 3 + a * y + b) = equilibriumCubic a b := rfl
  rw [hfun] at hs
  have hnorm : 3 * x ^ 2 + a * 1 + 0 = 3 * x ^ 2 + a := by ring
  rw [hnorm] at hs
  exact hs

theorem deriv_equilibriumCubic (a b x : ℝ) :
    deriv (equilibriumCubic a b) x = 3 * x ^ 2 + a := (hasDerivAt_equilibriumCubic a b x).deriv

theorem continuous_equilibriumCubic (a b : ℝ) : Continuous (equilibriumCubic a b) := by
  have h1 : Continuous (fun x : ℝ => x ^ 3) := continuous_id.pow 3
  have h2 : Continuous (fun x : ℝ => a * x) := continuous_const.mul continuous_id
  have h3 : Continuous (fun x : ℝ => (b : ℝ)) := continuous_const
  have hs : Continuous (fun x : ℝ => x ^ 3 + a * x + b) := (h1.add h2).add h3
  have hfun : (fun x : ℝ => x ^ 3 + a * x + b) = equilibriumCubic a b := rfl
  rw [← hfun]
  exact hs

theorem differentiable_equilibriumCubic (a b : ℝ) : Differentiable ℝ (equilibriumCubic a b) := by
  have h1 : Differentiable ℝ (fun x : ℝ => x ^ 3) := differentiable_id.pow 3
  have h2 : Differentiable ℝ (fun x : ℝ => a * x) :=
    (differentiable_const a).mul differentiable_id
  have h3 : Differentiable ℝ (fun x : ℝ => (b : ℝ)) := differentiable_const b
  have hs : Differentiable ℝ (fun x : ℝ => x ^ 3 + a * x + b) := (h1.add h2).add h3
  have hfun : (fun x : ℝ => x ^ 3 + a * x + b) = equilibriumCubic a b := rfl
  rw [← hfun]
  exact hs

/-- **Fold locus = discriminant zero locus.** The equilibrium `x³ + ax + b = 0` has a double root —
the exact configuration where the cardinality of `∂V/∂x`'s zero set changes — iff the doc's
`4a³ + 27b²` vanishes. This is the cubic-side avatar of the carrier's `foldLocus_nonempty_iff`:
degeneracy of the projection iff vanishing of the induced discriminant. -/
theorem cuspFold_iff_discrim (a b : ℝ) :
    (∃ x, equilibriumCubic a b x = 0 ∧ 3 * x ^ 2 + a = 0) ↔ cuspDiscriminant a b = 0 := by
  constructor
  · rintro ⟨x, hx, hx2⟩
    have hxe : x ^ 3 + a * x + b = 0 := hx
    have ha : a = -3 * x ^ 2 := by linarith
    rw [ha] at hxe
    have hb : b = 2 * x ^ 3 := by linarith
    rw [cuspDiscriminant, ha, hb]
    ring
  · intro hD
    unfold cuspDiscriminant at hD
    by_cases ha0 : a = 0
    · have h3 : a ^ 3 = 0 := by rw [ha0]; norm_num
      have hb2 : b ^ 2 = 0 := by nlinarith
      have hb0 : b = 0 := by
        rw [pow_two] at hb2
        exact mul_self_eq_zero.mp hb2
      refine ⟨0, ?_, ?_⟩
      · rw [ha0, hb0]
        dsimp only [equilibriumCubic]
        norm_num
      · rw [ha0]
        ring
    · refine ⟨-(3 * b) / (2 * a), ?_, ?_⟩
      · have h1 : equilibriumCubic a b (-(3 * b) / (2 * a)) =
            -(b * (27 * b ^ 2 + 4 * a ^ 3)) / (8 * a ^ 3) := by
          dsimp only [equilibriumCubic]
          field_simp [ha0]
          ring
        have hs : 27 * b ^ 2 + 4 * a ^ 3 = 0 := by linarith
        rw [h1, hs, mul_zero, neg_zero, zero_div]
      · have hs : 27 * b ^ 2 + 4 * a ^ 3 = 0 := by linarith
        have h2 : 3 * (-(3 * b) / (2 * a)) ^ 2 + a = (27 * b ^ 2 + 4 * a ^ 3) / (4 * a ^ 2) := by
          field_simp [ha0]
          ring
        rw [h2, hs, zero_div]

/-- **Third-root symmetry.** Two distinct roots of `x³ + ax + b` force the pair data and a third
root `−x₁ − x₂`: the root set is closed under the involution `x₂ ↦ −x₁ − x₂`, so a double root is
exactly a collision of this involution — the fold as a fixed point of the pair map. -/
theorem cuspThirdRoot {a b x₁ x₂ : ℝ} (h₁ : equilibriumCubic a b x₁ = 0)
    (h₂ : equilibriumCubic a b x₂ = 0) (hne : x₁ ≠ x₂) :
    a = -(x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) ∧ b = x₁ * x₂ * (x₁ + x₂) ∧
      equilibriumCubic a b (-x₁ - x₂) = 0 := by
  unfold equilibriumCubic at h₁ h₂ ⊢
  have hsum : (x₂ - x₁) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a) =
      (x₂ ^ 3 + a * x₂ + b) - (x₁ ^ 3 + a * x₁ + b) := by ring
  rw [h₂, h₁, sub_self] at hsum
  have hx21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hfa : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a = 0 := by
    apply mul_left_cancel₀ hx21
    rw [hsum, mul_zero]
  have ha : a = -(x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) := by linarith
  have hb : b = x₁ * x₂ * (x₁ + x₂) := by
    rw [ha] at h₁
    have key : x₁ * x₂ * (x₁ + x₂) = -(x₁ ^ 3 + -(x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) * x₁) := by ring
    linarith
  refine ⟨ha, hb, ?_⟩
  rw [ha, hb]
  ring

/-- The discriminant of the pair data `(−(x₁²+x₁x₂+x₂²), x₁x₂(x₁+x₂))` is minus the product of the
squared pairwise differences of the three roots `(x₁, x₂, −x₁−x₂)`: the discriminant identity for
the depressed cubic, proved by `ring`. -/
theorem cuspDiscriminant_pair (x₁ x₂ : ℝ) :
    cuspDiscriminant (-(x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2)) (x₁ * x₂ * (x₁ + x₂)) +
      (x₁ - x₂) ^ 2 * (x₁ + 2 * x₂) ^ 2 * (2 * x₁ + x₂) ^ 2 = 0 := by
  unfold cuspDiscriminant
  ring

/-- **Two roots ⇒ discriminant non-positive.** Any two distinct equilibria force
`4a³ + 27b² ≤ 0`; equality is exactly the collision (double root) case of the pair involution. -/
theorem cusp_two_roots_imp_discrim_nonpos {a b : ℝ}
    (h : ∃ x₁ x₂, x₁ ≠ x₂ ∧ equilibriumCubic a b x₁ = 0 ∧ equilibriumCubic a b x₂ = 0) :
    cuspDiscriminant a b ≤ 0 := by
  obtain ⟨x₁, x₂, hne, h₁, h₂⟩ := h
  obtain ⟨ha, hb, _⟩ := cuspThirdRoot h₁ h₂ hne
  have hid := cuspDiscriminant_pair x₁ x₂
  have hnp : 0 ≤ (x₁ - x₂) ^ 2 * (x₁ + 2 * x₂) ^ 2 * (2 * x₁ + x₂) ^ 2 :=
    mul_nonneg (mul_nonneg (pow_two_nonneg _) (pow_two_nonneg _)) (pow_two_nonneg _)
  rw [← ha, ← hb] at hid
  linarith

/-- The cubic escapes every bounded value: at `m = 1 + |a| + |b|`, the function `x³ + ax + b` is
`> 0` at `m` and `< 0` at `−m` — the growth witnesses used by both IVT legs. -/
theorem cusp_growth {a b m : ℝ} (hm : m = 1 + |a| + |b|) :
    (m ^ 3 + a * m + b > 0) ∧ ((-m) ^ 3 + a * (-m) + b < 0) := by
  have hm1 : (1 : ℝ) ≤ m := by nlinarith [abs_nonneg a, abs_nonneg b, hm]
  have hpos : (0 : ℝ) < m := by linarith
  constructor
  · have h1 : a * m ≥ -(|a| * m) := by
      have h1' : a ≥ -|a| := by
        cases le_total 0 a with
        | inl h => rw [abs_of_nonneg h]; linarith
        | inr h => rw [abs_of_nonpos h]; linarith
      nlinarith [h1', hpos.le]
    have h2 : b ≥ -(|b| * m) := by
      have h2' : b ≥ -|b| := by
        cases le_total 0 b with
        | inl h => rw [abs_of_nonneg h]; linarith
        | inr h => rw [abs_of_nonpos h]; linarith
      nlinarith [h2', hm1, abs_nonneg b]
    have h3 : m ^ 3 + (-(|a| * m) - |b| * m) > 0 := by
      nlinarith [hm, abs_nonneg a, abs_nonneg b, pow_two_nonneg m, hm1]
    nlinarith [h1, h2, h3]
  · have h1 : a * (-m) ≤ |a| * m := by
      have h1' : a * (-m) ≤ |a * (-m)| := le_abs_self _
      have h1'' : |a * (-m)| = |a| * m := by
        rw [abs_mul, abs_neg, abs_of_pos hpos]
      nlinarith [h1', h1'']
    have h2 : b ≤ |b| * m := by nlinarith [le_abs_self b, abs_nonneg b, hm1]
    have h3 : m ^ 3 - (|a| * m + |b| * m) > 0 := by
      nlinarith [hm, abs_nonneg a, abs_nonneg b, pow_two_nonneg m, hm1]
    nlinarith [h1, h2, h3]

/-- **Three equilibria ⇒ discriminant strictly negative.** Ordered triple distinctness puts the
local maximum value `p(−s)` above and the local minimum value `p(s)` below `0` (Rolle at the two
critical points `±s`, `s² = −a/3`); their product is `cuspDiscriminant a b / 27`. -/
theorem cusp_roots3_imp_discrim_neg {a b : ℝ}
    (h : ∃ x₁ x₂ x₃, x₁ < x₂ ∧ x₂ < x₃ ∧
      equilibriumCubic a b x₁ = 0 ∧ equilibriumCubic a b x₂ = 0 ∧ equilibriumCubic a b x₃ = 0) :
    cuspDiscriminant a b < 0 := by
  obtain ⟨x₁, x₂, x₃, h12, h23, hp1, hp2, hp3⟩ := h
  have hpc : Continuous (equilibriumCubic a b) := continuous_equilibriumCubic a b
  have hpdiff : Differentiable ℝ (equilibriumCubic a b) := differentiable_equilibriumCubic a b
  obtain ⟨c1, ⟨hc1a, hc1b⟩, hc1⟩ : ∃ c ∈ Ioo x₁ x₂, deriv (equilibriumCubic a b) c = 0 :=
    exists_deriv_eq_zero h12 hpc.continuousOn (by rw [hp1, hp2])
  obtain ⟨c2, ⟨hc2a, hc2b⟩, hc2⟩ : ∃ c ∈ Ioo x₂ x₃, deriv (equilibriumCubic a b) c = 0 :=
    exists_deriv_eq_zero h23 hpc.continuousOn (by rw [hp2, hp3])
  rw [deriv_equilibriumCubic] at hc1 hc2
  have hne : c1 ≠ c2 := ne_of_lt (lt_trans hc1b hc2a)
  have hsum : c1 + c2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    nlinarith
  set s := c2 with hsdef
  have hs_pos : (0 : ℝ) < s := by
    rw [hsdef]
    linarith [hsum, hc1b, hc2a]
  have hc1s : c1 = -s := by
    rw [hsdef]
    linarith [hsum]
  have hsa : a = -(3 * s ^ 2) := by
    rw [hsdef]
    linarith [hc2]
  have hderiv_lt : ∀ x ∈ Ioo (-s) s, deriv (equilibriumCubic a b) x < 0 := by
    intro x hx
    rw [deriv_equilibriumCubic]
    have h1 : |x| < s := abs_lt.mpr ⟨by linarith [hx.1, hs_pos], by linarith [hx.2, hs_pos]⟩
    have h2 : |x| * |x| < s * s := by nlinarith [abs_nonneg x, hs_pos, h1]
    nlinarith [sq_abs x, hsa]
  have hanti : StrictAntiOn (equilibriumCubic a b) (Icc (-s) s) :=
    strictAntiOn_of_deriv_neg (convex_Icc (-s) s) hpc.continuousOn
      (by intro x hx; rw [interior_Icc] at hx; exact hderiv_lt x hx)
  have hx2m : x₂ ∈ Icc (-s) s :=
    ⟨by linarith [hc1a, hc1b, hc1s], by rw [hsdef]; linarith [hc2a]⟩
  have hsm : (-s : ℝ) ∈ Icc (-s) s := ⟨le_refl _, by linarith [hs_pos]⟩
  have hPM : (s : ℝ) ∈ Icc (-s) s := ⟨by linarith [hs_pos], le_refl _⟩
  have hpM : (0 : ℝ) < equilibriumCubic a b (-s) := by
    have h2 : equilibriumCubic a b x₂ < equilibriumCubic a b (-s) :=
      hanti hsm hx2m (by linarith [hc1b, hc1s])
    rw [hp2] at h2
    linarith
  have hP : equilibriumCubic a b s < 0 := by
    have h2 : equilibriumCubic a b s < equilibriumCubic a b x₂ :=
      hanti hx2m hPM (by rw [hsdef]; linarith [hc2a])
    rw [hp2] at h2
    linarith
  have hid :
      (equilibriumCubic a b (-s)) * (equilibriumCubic a b s) = cuspDiscriminant a b / 27 := by
    rw [hsa]
    unfold equilibriumCubic cuspDiscriminant
    ring
  have hlt : cuspDiscriminant a b / 27 < 0 := by
    rw [← hid]
    nlinarith
  linarith

/-- **Discriminant strictly negative ⇒ three equilibria.** The critical values have product
`cuspDiscriminant a b / 27 < 0`, and strict decrease on `[−s, s]` decides which critical value is
the maximum; the growth witnesses (`cusp_growth`) place one root in each of `(−m,−s)`, `(−s,s)`,
`(s,m)` by the intermediate-value theorem. -/
theorem cusp_three_roots_of_discrim_neg {a b : ℝ} (h : cuspDiscriminant a b < 0) :
    ∃ x₁ x₂ x₃, x₁ < x₂ ∧ x₂ < x₃ ∧
      equilibriumCubic a b x₁ = 0 ∧ equilibriumCubic a b x₂ = 0 ∧ equilibriumCubic a b x₃ = 0 := by
  have ha : a < 0 := by
    unfold cuspDiscriminant at h
    by_contra hc
    push Not at hc
    nlinarith [pow_nonneg hc 3, pow_two_nonneg b]
  have hpc : Continuous (equilibriumCubic a b) := continuous_equilibriumCubic a b
  set s : ℝ := Real.sqrt (-(a / 3)) with hsdef
  have hs2 : s ^ 2 = -(a / 3) := Real.sq_sqrt (by nlinarith)
  have hs_pos : (0 : ℝ) < s := Real.sqrt_pos.mpr (by nlinarith)
  have hsa : a = -(3 * s ^ 2) := by linarith
  set m : ℝ := 1 + |a| + |b| with hmdef
  have hm1 : (1 : ℝ) ≤ m := by nlinarith [abs_nonneg a, abs_nonneg b]
  have hms : s < m := by
    rw [hsdef]
    have ha1 : |a| = -a := abs_of_neg ha
    rw [Real.sqrt_lt (by nlinarith) (by nlinarith [abs_nonneg a, abs_nonneg b, hmdef])]
    nlinarith [ha1, abs_nonneg b, hmdef, hm1, pow_two_nonneg (m - 1)]
  have hgrow := cusp_growth hmdef
  have hnM : equilibriumCubic a b (-m) < 0 := by
    unfold equilibriumCubic
    exact hgrow.2
  have hpM : (0 : ℝ) < equilibriumCubic a b m := by
    unfold equilibriumCubic
    exact hgrow.1
  have hcritid :
      (equilibriumCubic a b (-s)) * (equilibriumCubic a b s) = cuspDiscriminant a b / 27 := by
    rw [hsa]
    unfold equilibriumCubic cuspDiscriminant
    ring
  have hprod : (equilibriumCubic a b (-s)) * (equilibriumCubic a b s) < 0 := by
    rw [hcritid]
    exact div_neg_of_neg_of_pos h (by norm_num)
  have hderiv_lt : ∀ x ∈ Ioo (-s) s, deriv (equilibriumCubic a b) x < 0 := by
    intro x hx
    rw [deriv_equilibriumCubic]
    have h1 : |x| < s := abs_lt.mpr ⟨by linarith [hx.1, hs_pos], by linarith [hx.2, hs_pos]⟩
    have h2 : |x| * |x| < s * s := by nlinarith [abs_nonneg x, hs_pos, h1]
    nlinarith [sq_abs x, hsa]
  have hanti : StrictAntiOn (equilibriumCubic a b) (Icc (-s) s) :=
    strictAntiOn_of_deriv_neg (convex_Icc (-s) s) hpc.continuousOn
      (by intro x hx; rw [interior_Icc] at hx; exact hderiv_lt x hx)
  have hMs : equilibriumCubic a b (-s) > equilibriumCubic a b s :=
    hanti ⟨le_refl _, by linarith [hs_pos]⟩ ⟨by linarith [hs_pos], le_refl _⟩
      (by linarith [hs_pos])
  have hMpos : (0 : ℝ) < equilibriumCubic a b (-s) := by
    rcases lt_trichotomy (equilibriumCubic a b (-s)) 0 with ht | ht | ht
    · exfalso
      have h1 : equilibriumCubic a b s < 0 := by nlinarith [hprod, ht]
      nlinarith [hMs, h1]
    · exfalso
      rw [ht, zero_mul] at hprod
      linarith
    · exact ht
  have hPneg : equilibriumCubic a b s < 0 := by nlinarith [hprod, hMpos]
  obtain ⟨r1, hr1, hpr1⟩ : ∃ x ∈ Ioo (-m) (-s), equilibriumCubic a b x = 0 :=
    intermediate_value_Ioo (by nlinarith [hms] : (-m : ℝ) ≤ -s) hpc.continuousOn
      (mem_Ioo.mpr ⟨hnM, hMpos⟩)
  obtain ⟨r2, hr2, hpr2⟩ : ∃ x ∈ Ioo (-s) s, equilibriumCubic a b x = 0 := by
    have hgn : ContinuousOn (fun x : ℝ => -equilibriumCubic a b x) (Icc (-s) s) :=
      (continuous_equilibriumCubic a b).neg.continuousOn
    obtain ⟨x, hx, hx0⟩ :
        ∃ c ∈ Ioo (-s) s, (fun y : ℝ => -equilibriumCubic a b y) c = 0 :=
      intermediate_value_Ioo (by linarith [hs_pos] : (-s : ℝ) ≤ s) hgn
        (mem_Ioo.mpr ⟨by nlinarith [hPneg], by nlinarith [hMpos]⟩)
    exact ⟨x, hx, by dsimp only at hx0; exact neg_eq_zero.mp hx0⟩
  obtain ⟨r3, hr3, hpr3⟩ : ∃ x ∈ Ioo s m, equilibriumCubic a b x = 0 :=
    intermediate_value_Ioo (by linarith [hms] : (s : ℝ) ≤ m) hpc.continuousOn
      (mem_Ioo.mpr ⟨hPneg, hpM⟩)
  exact ⟨r1, r2, r3, by linarith [hr1.2, hr2.1], by linarith [hr2.2, hr3.1], hpr1, hpr2, hpr3⟩

/-- On the discriminant locus with `a ≠ 0` the double root `−3b/(2a)` and the simple root `−2r`
are two distinct equilibria — the cardinality drop itself, with the exact witness. -/
theorem cuspDoubleRoot_of_D_zero {a b : ℝ} (hD : cuspDiscriminant a b = 0) (ha : a ≠ 0) :
    ∃ r, equilibriumCubic a b r = 0 ∧ 3 * r ^ 2 + a = 0 ∧
      equilibriumCubic a b (-2 * r) = 0 ∧ r ≠ -2 * r := by
  obtain ⟨r, hr, hr2⟩ : ∃ r, equilibriumCubic a b r = 0 ∧ 3 * r ^ 2 + a = 0 :=
    (cuspFold_iff_discrim a b).mpr hD
  refine ⟨r, hr, hr2, ?_, ?_⟩
  · have hrel : equilibriumCubic a b (-2 * r) =
      equilibriumCubic a b r - (3 * r) * (3 * r ^ 2 + a) := by
      unfold equilibriumCubic
      ring
    rw [hrel, hr2, mul_zero, sub_zero, hr]
  · intro he
    have hr0 : r = 0 := by linarith
    rw [hr0] at hr2
    apply ha
    linarith

/-- **The equilibrium count of the doc's cubic.** A unique equilibrium exists exactly when the
discriminant is positive or `(a, b) = (0, 0)` (the cusp point, where `x³` has the triple root `0`);
on the open regions the count is `3` below `4a³+27b²=0` and `1` above — the cardinality of
`∂V/∂x`'s zero set changes exactly at the doc's locus. -/
theorem cuspUniqueRoot_iff (a b : ℝ) :
    (∃! x, equilibriumCubic a b x = 0) ↔
      (0 < cuspDiscriminant a b ∨ (a = 0 ∧ b = 0)) := by
  constructor
  · intro huniq
    obtain ⟨x₀, hx₀, hsel⟩ := huniq
    by_contra hneg
    have hngt : ¬(0 < cuspDiscriminant a b) := fun h => hneg (Or.inl h)
    have hnorigin : ¬(a = 0 ∧ b = 0) := fun h => hneg (Or.inr h)
    rcases lt_trichotomy (cuspDiscriminant a b) 0 with hd | hd | hd
    · exfalso
      obtain ⟨x₁, x₂, _, _, _, h₁, h₂, _⟩ := cusp_three_roots_of_discrim_neg hd
      linarith [hsel x₁ h₁, hsel x₂ h₂]
    · have ha0 : a ≠ 0 := by
        intro ha0
        apply hnorigin
        refine ⟨ha0, ?_⟩
        unfold cuspDiscriminant at hd
        rw [ha0] at hd
        nlinarith [pow_two_nonneg b]
      obtain ⟨r, hr, hr2, h2, hne⟩ := cuspDoubleRoot_of_D_zero hd ha0
      have A := hsel r hr
      have B := hsel (-2 * r) h2
      exact hne (A.trans B.symm)
    · exfalso
      exact hngt hd
  · rintro (hD | ⟨ha0, hb0⟩)
    · set m : ℝ := 1 + |a| + |b| with hmdef
      have hgrow := cusp_growth hmdef
      have hnM : equilibriumCubic a b (-m) < 0 := by
        unfold equilibriumCubic
        exact hgrow.2
      have hpM : (0 : ℝ) < equilibriumCubic a b m := by
        unfold equilibriumCubic
        exact hgrow.1
      obtain ⟨w, _, hw⟩ : ∃ x ∈ Ioo (-m) m, equilibriumCubic a b x = 0 :=
        intermediate_value_Ioo (by nlinarith [abs_nonneg a, abs_nonneg b, hmdef] : (-m : ℝ) ≤ m)
          (continuous_equilibriumCubic a b).continuousOn (mem_Ioo.mpr ⟨hnM, hpM⟩)
      refine ⟨w, hw, fun y hy => ?_⟩
      by_contra hne
      have := cusp_two_roots_imp_discrim_nonpos ⟨y, w, hne, hy, hw⟩
      linarith
    · refine ⟨0, ?_, fun y hy => ?_⟩
      · unfold equilibriumCubic
        rw [ha0, hb0]
        norm_num
      · unfold equilibriumCubic at hy
        rw [ha0, hb0] at hy
        simp only [zero_mul, add_zero] at hy
        have h3 : y * (y * y) = 0 := by
          rw [show (y : ℝ) ^ 3 = y * (y * y) from by ring] at hy
          exact hy
        rcases eq_zero_or_eq_zero_of_mul_eq_zero h3 with h | h
        · exact h
        · exact mul_self_eq_zero.mp h

/-- **The fold locus of the cusp splits into two branches over `a < 0`.** `4a³ + 27b² = 0` with
`a < 0` is exactly `b = ±2·(−a/3)^{3/2}`: two smooth arcs meeting only at the cusp point `(0,0)`
(where the fold is the triple root of `x³`). This is the two-parameter unfolding in which folds
appear/split — the doc's `A₂` picture as an exhibited family instance, not a classification. -/
theorem cuspFoldBranches {a b : ℝ} (ha : a < 0) :
    cuspDiscriminant a b = 0 ↔
      (b = 2 * (-(a / 3)) ^ ((3 : ℝ) / 2) ∨ b = -(2 * (-(a / 3)) ^ ((3 : ℝ) / 2))) := by
  set c : ℝ := (-(a / 3)) ^ ((3 : ℝ) / 2) with hcdef
  have hx : (0 : ℝ) < -(a / 3) := by nlinarith
  have hc2 : c ^ 2 = -a ^ 3 / 27 := by
    rw [show c ^ 2 = c * c by ring, hcdef,
      ← Real.rpow_add hx ((3 : ℝ) / 2) ((3 : ℝ) / 2)]
    have he : ((3 : ℝ) / 2) + ((3 : ℝ) / 2) = (3 : ℝ) := by norm_num
    rw [he]
    have hc3 : (-(a / 3) : ℝ) ^ (3 : ℝ) = (-(a / 3)) ^ 2 * (-(a / 3)) := by
      rw [show ((3 : ℝ) = ((3 : ℕ) : ℝ)) from by norm_cast, Real.rpow_natCast, pow_succ, pow_two]
    rw [hc3]
    ring
  have hc2' : (2 * c) ^ 2 = -(4 * a ^ 3) / 27 := by nlinarith
  constructor
  · intro hD
    unfold cuspDiscriminant at hD
    have hsq : b ^ 2 = (2 * c) ^ 2 := by nlinarith [hc2']
    rcases eq_or_eq_neg_of_sq_eq_sq b (2 * c) hsq with hh | hh
    · exact Or.inl (by rw [hh, hcdef])
    · exact Or.inr (by rw [hh, hcdef])
  · rintro (hh | hh)
    · rw [hh]
      unfold cuspDiscriminant
      nlinarith [hc2']
    · rw [hh]
      unfold cuspDiscriminant
      nlinarith [hc2']

end Cusp

section Affine

/-- The affine Burgers datum `u₀(x) = α + βx`. For this family the characteristic projection is
affine-linear, so every threshold statement below is an exact linear equation — the airtight
bridge between the carrier's fold locus and discriminant-style degeneracy. -/
def affineDatum (α β : ℝ) : ℝ → ℝ := fun x => α + β * x

theorem deriv_affineDatum (α β x : ℝ) : deriv (affineDatum α β) x = β := by
  have h1 : HasDerivAt (fun y : ℝ => (α : ℝ)) 0 x := hasDerivAt_const x α
  have h2 : HasDerivAt (fun y : ℝ => β * y) (β * 1) x := (hasDerivAt_id' x).const_mul β
  have hs : HasDerivAt (fun y : ℝ => α + β * y) (0 + β * 1) x := h1.add h2
  have hnorm : (0 + β * 1 : ℝ) = β := by ring
  rw [hnorm] at hs
  have hfun : (fun y : ℝ => α + β * y) = affineDatum α β := rfl
  rw [hfun] at hs
  exact hs.deriv

theorem differentiable_affineDatum (α β : ℝ) : Differentiable ℝ (affineDatum α β) := by
  show Differentiable ℝ (fun x : ℝ => α + β * x)
  exact (differentiable_const α).add (differentiable_id.const_mul β)

theorem affineStretch_eq (α β t x : ℝ) :
    characteristicStretch (affineDatum α β) t x = 1 + t * β := by
  unfold characteristicStretch
  rw [deriv_affineDatum]

/-- **Exact injectivity criterion.** `x ↦ x + t(α + βx) = (1 + βt)x + αt` is injective iff
`1 + β·t ≠ 0`. -/
theorem affine_injective_iff (α β t : ℝ) :
    Function.Injective (characteristicMap (affineDatum α β) t) ↔ 1 + β * t ≠ 0 := by
  constructor
  · intro hinj
    by_contra h
    have h01 : characteristicMap (affineDatum α β) t 0 =
        characteristicMap (affineDatum α β) t 1 := by
      dsimp only [characteristicMap, affineDatum]
      nlinarith [h]
    exact absurd (hinj h01) (by norm_num)
  · intro hne x₁ x₂ hab
    dsimp only [characteristicMap, affineDatum] at hab
    have h : (1 + β * t) * (x₁ - x₂) = 0 := by nlinarith [hab]
    have h2 : (1 + β * t) * (x₁ - x₂) = (1 + β * t) * 0 := by rw [h, mul_zero]
    have := mul_left_cancel₀ hne h2
    linarith

/-- The fold locus of affine data: `(x, t)` folds iff `0 ≤ t` and `1 + t·β = 0` — the stretch
polynomial's root, i.e. the linear-data discriminant vanishing. -/
theorem affine_foldLocus_iff (α β : ℝ) (x t : ℝ) :
    (x, t) ∈ foldLocus (affineDatum α β) ↔ 0 ≤ t ∧ 1 + t * β = 0 := by
  constructor
  · rintro ⟨ht, hs⟩
    rw [affineStretch_eq] at hs
    exact ⟨ht, hs⟩
  · rintro ⟨ht, hs⟩
    exact ⟨ht, by rw [affineStretch_eq]; exact hs⟩

/-- **Fold iff `β < 0`, through the carrier.** The fold locus of the affine datum is nonempty
exactly when the datum has negative slope — discharged by the carrier's own
`foldLocus_nonempty_iff` plus `deriv_affineDatum`. -/
theorem affine_fold_iff_beta_neg (α β : ℝ) :
    (foldLocus (affineDatum α β)).Nonempty ↔ β < 0 := by
  rw [foldLocus_nonempty_iff]
  constructor
  · rintro ⟨x, hx⟩
    rwa [deriv_affineDatum] at hx
  · intro hβ
    exact ⟨0, by rw [deriv_affineDatum]; exact hβ⟩

theorem affine_hasBoundedNegativeSlope (α β : ℝ) :
    hasBoundedNegativeSlope (affineDatum α β) := by
  refine ⟨(-β) ⊔ 0, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := hy
  show ((-deriv (affineDatum α β) x) ⊔ 0) ≤ (-β) ⊔ 0
  rw [deriv_affineDatum]

/-- `M⁻ = (−β) ⊔ 0` for affine data: the sharp negative slope is the constant `−β` when the data
compresses and `0` otherwise. -/
theorem affine_negativeSlope (α β : ℝ) : negativeSlope (affineDatum α β) = (-β) ⊔ 0 := by
  unfold negativeSlope
  rw [show (fun x : ℝ => (-deriv (affineDatum α β) x) ⊔ 0) = fun _ : ℝ => (-β) ⊔ 0 from by
    funext x
    rw [deriv_affineDatum]]
  exact ciSup_const

/-- **Exact threshold.** Where a fold exists (`β < 0`): the first fold time is `t* = −1/β`, it is
the *unique* fold time, and it equals `1/M⁻` exactly — the carrier's two-sided threshold constant
attained, not merely bounded. -/
theorem affine_foldTime_exact {α β : ℝ} (hβ : β < 0) :
    -1 / β = (negativeSlope (affineDatum α β))⁻¹ ∧
    (∀ t : ℝ, (∃ x, (x, t) ∈ foldLocus (affineDatum α β)) ↔ (0 ≤ t ∧ t = -1 / β)) := by
  have hbn : β ≠ 0 := ne_of_lt hβ
  constructor
  · rw [affine_negativeSlope]
    have : (-β) ⊔ 0 = -β := sup_eq_left.mpr (by linarith)
    rw [this]
    field_simp [hbn]
  · intro t
    constructor
    · rintro ⟨x, hx⟩
      rw [affine_foldLocus_iff] at hx
      exact ⟨hx.1, by
        have h12 : 1 + t * β = 0 := hx.2
        field_simp [hbn]
        linarith⟩
    · rintro ⟨ht, rfl⟩
      refine ⟨0, ?_⟩
      rw [affine_foldLocus_iff]
      exact ⟨by
        have h1 : (1 : ℝ) / β < 0 := div_neg_of_pos_of_neg zero_lt_one hβ
        have h2 : (-1 / β : ℝ) = -(1 / β) := by ring
        rw [h2]
        linarith, by field_simp [hbn]; ring⟩

/-- **Carrier path below the threshold.** `injective_characteristicMap_of_lt_fold` applied to the
affine datum reproduces the exact criterion on `t < −1/β`: the carrier's `1/M⁻` bound is sharp. -/
theorem affine_injective_of_lt_foldTime {α β : ℝ} (hβ : β < 0) {t : ℝ} (ht : 0 ≤ t)
    (h : t < -1 / β) :
    Function.Injective (characteristicMap (affineDatum α β) t) :=
  injective_characteristicMap_of_lt_fold (differentiable_affineDatum α β)
    (affine_hasBoundedNegativeSlope α β) ht
    (by
      have hbn : β ≠ 0 := ne_of_lt hβ
      have h1 : (-1 / β) * β = -1 := by field_simp [hbn]
      have h3 : (-1 / β) * β < t * β := mul_lt_mul_of_neg_right h hβ
      rw [affine_negativeSlope]
      have hsup : t * ((-β) ⊔ 0) = t * (-β) := by
        rw [sup_eq_left.mpr (by linarith)]
      rw [hsup]
      nlinarith [h1, h3])

/-- **Full collapse at `t*`:** every characteristic lands on the single caustic point
`(−1/β, −α/β)` — the affine datum's fold is infinitely degenerate (all higher `x`-derivatives of
the stretch vanish), which is why the generic `A₁` structure lives in the quadratic section. -/
theorem affine_caustic_collapse {α β : ℝ} (hβ : β ≠ 0) :
    characteristicMap (affineDatum α β) (-1 / β) = fun _ : ℝ => -α / β := by
  funext x
  dsimp only [characteristicMap, affineDatum]
  field_simp [hβ]
  ring

/-- Beyond `t*` the affine projection is still injective but orientation-reversed: characteristics
have crossed (order is inverted) even though no value is repeated — the degenerate caustic, with
no multi-valued phase. (This is why the carrier's breakdown theorem needs bounded data: the affine
family is exactly the case where negative stretch does not manufacture a repeated value.) -/
theorem affine_beyond_foldTime_anti {α β : ℝ} (hβ : β < 0) {t : ℝ} (h : -1 / β < t) :
    StrictAnti (characteristicMap (affineDatum α β) t) := by
  have hbn : β ≠ 0 := ne_of_lt hβ
  have h1 : (-1 / β) * β = -1 := by field_simp [hbn]
  have hlt : 1 + t * β < 0 := by
    have h2 : t * β < (-1 / β) * β := mul_lt_mul_of_neg_right h hβ
    nlinarith [h1]
  refine strictAnti_of_deriv_neg (fun x => ?_)
  rw [deriv_characteristicMap (differentiable_affineDatum α β) t x, affineStretch_eq]
  exact hlt

/-- **Affine fiber trichotomy (the discriminant of the linear equilibrium data).** For the carrier's
projection over affine data, the fiber over `y` is a singleton exactly off the fold time `1+βt ≠ 0`,
all of `ℝ` at the caustic value `y = α·t`, and empty otherwise — the projection-side cardinality
change at the vanishing of the linear stretch, mirroring `1 ↔ 3` on the cubic side. -/
theorem affineFiber_unique {α β t y : ℝ} (hne : 1 + β * t ≠ 0) :
    ∃! x, characteristicMap (affineDatum α β) t x = y := by
  have hne1 : (1 + t * β : ℝ) ≠ 0 := by
    rw [mul_comm t β]
    exact hne
  refine ⟨(y - α * t) / (1 + β * t), ?_, ?_⟩
  · dsimp only [characteristicMap, affineDatum]
    field_simp [hne]
    ring
  · intro x hx
    dsimp only [characteristicMap, affineDatum] at hx
    have h2 : (1 + t * β) * x = y - α * t := by nlinarith [hx]
    field_simp [hne1]
    nlinarith

theorem affineFiber_all {α β t y : ℝ} (h1 : 1 + β * t = 0) (hy : y = α * t) (x : ℝ) :
    characteristicMap (affineDatum α β) t x = y := by
  dsimp only [characteristicMap, affineDatum]
  have h3 : (1 + β * t) * x = 0 := by rw [h1, zero_mul]
  have h2 : (1 + β * t) * x = x + β * x * t := by ring
  nlinarith [h2, h3, hy]

theorem affineFiber_none {α β t y : ℝ} (h1 : 1 + β * t = 0) (hy : y ≠ α * t) :
    ∀ x, characteristicMap (affineDatum α β) t x ≠ y := by
  intro x hx
  dsimp only [characteristicMap, affineDatum] at hx
  have h3 : (1 + β * t) * x = 0 := by rw [h1, zero_mul]
  have h2 : (1 + β * t) * x = x + β * x * t := by ring
  have h4 : x + β * x * t = 0 := by linarith
  apply hy
  nlinarith [hx, h4]

theorem cuspFoldCardinalityEquivalence (α β : ℝ) :
    (∃ t : ℝ, 0 ≤ t ∧ ∃ y, ¬ ∃! x, characteristicMap (affineDatum α β) t x = y) ↔ β < 0 := by
  constructor
  · rintro ⟨t, ht, y, hy⟩
    by_contra hc
    push Not at hc
    have hge : (0 : ℝ) ≤ β := by linarith
    have hne : 1 + β * t ≠ 0 := by
      intro h
      have : 1 + β * t ≥ 1 := by nlinarith [mul_nonneg ht hge]
      linarith
    exact hy (affineFiber_unique hne)
  · intro hβ
    have hbn : β ≠ 0 := ne_of_lt hβ
    have ht : (0 : ℝ) ≤ -1 / β := by
      have : (1 : ℝ) / β < 0 := div_neg_of_pos_of_neg zero_lt_one hβ
      have : (-1 / β : ℝ) = -(1 / β) := by ring
      rw [this]
      linarith
    have h1 : 1 + β * (-1 / β) = 0 := by field_simp [hbn]; ring
    refine ⟨-1 / β, ht, α * (-1 / β), ?_⟩
    intro hu
    obtain ⟨x₀, hx₀, huniq⟩ := hu
    have A := huniq 0 (affineFiber_all h1 rfl 0)
    have B := huniq 1 (affineFiber_all h1 rfl 1)
    have : (1 : ℝ) = 0 := B.trans A.symm
    exact absurd this one_ne_zero

end Affine

section Quadratic

/-- The quadratic Burgers datum `u₀(x) = γ + βx + δx²` — the smallest family whose folds are
genuinely non-degenerate (`A₁`): the affine family collapses all characteristics at once. -/
def quadDatum (γ β δ : ℝ) : ℝ → ℝ := fun x => γ + β * x + δ * x ^ 2

theorem deriv_quadDatum (γ β δ x : ℝ) : deriv (quadDatum γ β δ) x = β + 2 * δ * x := by
  have h1 : HasDerivAt (fun y : ℝ => (γ : ℝ)) 0 x := hasDerivAt_const x γ
  have h2 : HasDerivAt (fun y : ℝ => β * y) (β * 1) x := (hasDerivAt_id' x).const_mul β
  have h12 : HasDerivAt (fun y : ℝ => γ + β * y) (0 + β * 1) x := h1.add h2
  have h3 : HasDerivAt (fun y : ℝ => δ * y ^ 2) (δ * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul δ
  have hs : HasDerivAt (fun y : ℝ => γ + β * y + δ * y ^ 2)
      ((0 + β * 1) + δ * (2 * x ^ (2 - 1))) x := h12.add h3
  have hnorm : (0 + β * 1 : ℝ) + δ * (2 * x ^ (2 - 1)) = β + 2 * δ * x := by
    have hp1 : (x : ℝ) ^ (2 - 1) = x := by norm_num
    rw [hp1]
    ring
  rw [hnorm] at hs
  have hfun : (fun y : ℝ => γ + β * y + δ * y ^ 2) = quadDatum γ β δ := rfl
  rw [hfun] at hs
  exact hs.deriv

theorem differentiable_quadDatum (γ β δ : ℝ) : Differentiable ℝ (quadDatum γ β δ) := by
  have h1 : Differentiable ℝ (fun x : ℝ => (γ : ℝ)) := differentiable_const γ
  have h2 : Differentiable ℝ (fun x : ℝ => β * x) := differentiable_id.const_mul β
  have h3 : Differentiable ℝ (fun x : ℝ => δ * x ^ 2) :=
    (differentiable_id.pow 2).const_mul δ
  have hs : Differentiable ℝ (fun x : ℝ => γ + β * x + δ * x ^ 2) := (h1.add h2).add h3
  have hfun : (fun x : ℝ => γ + β * x + δ * x ^ 2) = quadDatum γ β δ := rfl
  rw [← hfun]
  exact hs

theorem quadStretch_eq (γ β δ t x : ℝ) :
    characteristicStretch (quadDatum γ β δ) t x = 1 + t * (β + 2 * δ * x) := by
  unfold characteristicStretch
  rw [deriv_quadDatum]

/-- The unique fold abscissa of the quadratic projection at time `t` (`t·δ ≠ 0`). -/
def quadFoldPoint (β δ t : ℝ) : ℝ := -(1 + β * t) / (2 * t * δ)

theorem quadFoldPoint_eq (β δ t : ℝ) (ht : t ≠ 0) (hδ : δ ≠ 0) :
    1 + t * (β + 2 * δ * quadFoldPoint β δ t) = 0 := by
  dsimp only [quadFoldPoint]
  have hden : (2 : ℝ) * t * δ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ht) hδ
  field_simp [hden]
  ring

/-- **The quadratic fold locus is a graph over `t > 0`**: `(x, t)` folds iff `0 ≤ t` and
`t·(β + 2δx) = −1`; no fold at `t = 0`, exactly one at every `t > 0`. -/
theorem quadFoldLocus_iff (γ β δ : ℝ) (x t : ℝ) :
    (x, t) ∈ foldLocus (quadDatum γ β δ) ↔ 0 ≤ t ∧ t * (β + 2 * δ * x) = -1 := by
  constructor
  · rintro ⟨ht, hs⟩
    rw [quadStretch_eq] at hs
    exact ⟨ht, by linarith⟩
  · rintro ⟨ht, hs⟩
    exact ⟨ht, by rw [quadStretch_eq]; linarith⟩

theorem quadFoldLocus_unique (γ β δ : ℝ) (hδ : δ ≠ 0) (t : ℝ) (ht : 0 < t) :
    ∃! x, (x, t) ∈ foldLocus (quadDatum γ β δ) := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hfold : characteristicStretch (quadDatum γ β δ) t (quadFoldPoint β δ t) = 0 := by
    unfold characteristicStretch
    rw [deriv_quadDatum]
    exact quadFoldPoint_eq β δ t ht0 hδ
  refine ⟨quadFoldPoint β δ t, ⟨le_of_lt ht, hfold⟩, fun y hy => ?_⟩
  obtain ⟨_, hy2⟩ := hy
  unfold characteristicStretch at hy2
  rw [deriv_quadDatum] at hy2
  have h1 : 1 + t * (β + 2 * δ * quadFoldPoint β δ t) = 0 := quadFoldPoint_eq β δ t ht0 hδ
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero (ne_of_gt ht) hδ)
  nlinarith

/-- **Genuine `A₁`: quadratic contact.** For `t ≠ 0`, `δ ≠ 0` the fold point is non-degenerate:
the stretch vanishes there and its derivative is `2δt ≠ 0`. Contrast the carrier's
`sineDatum_first_fold_degenerate` (cubic contact at the first fold): the quadratic datum has
generic folds at every time. -/
theorem quadFold_nondegenerate (γ β δ t : ℝ) (ht : t ≠ 0) (hδ : δ ≠ 0) :
    deriv (characteristicMap (quadDatum γ β δ) t) (quadFoldPoint β δ t) = 0 ∧
      deriv (fun x => deriv (characteristicMap (quadDatum γ β δ) t) x) (quadFoldPoint β δ t) =
        2 * δ * t := by
  have hst : deriv (characteristicMap (quadDatum γ β δ) t) =
      fun x : ℝ => 1 + t * (β + 2 * δ * x) := by
    funext x
    rw [deriv_characteristicMap (differentiable_quadDatum γ β δ) t x, quadStretch_eq]
  constructor
  · rw [hst]
    show (1 : ℝ) + t * (β + 2 * δ * quadFoldPoint β δ t) = 0
    exact quadFoldPoint_eq β δ t ht hδ
  · rw [show (fun x => deriv (characteristicMap (quadDatum γ β δ) t) x) =
      (fun x : ℝ => 1 + t * (β + 2 * δ * x)) from hst]
    have hh : HasDerivAt (fun w : ℝ => 1 + t * (β + 2 * δ * w)) (t * (2 * δ))
        (quadFoldPoint β δ t) := by
      have h6 : (fun w : ℝ => 1 + t * β + t * (2 * δ) * w) =
          (fun w : ℝ => 1 + t * (β + 2 * δ * w)) := by
        funext w
        ring
      have h4 : HasDerivAt (fun w : ℝ => (1 : ℝ) + t * β + t * (2 * δ) * w) (t * (2 * δ))
          (quadFoldPoint β δ t) := by
        have h5 : HasDerivAt (fun w : ℝ => (1 : ℝ) + t * β) 0 (quadFoldPoint β δ t) :=
          hasDerivAt_const _ _
        have h4' : HasDerivAt (fun w : ℝ => (t * (2 * δ)) * w) (t * (2 * δ))
            (quadFoldPoint β δ t) := by
          convert (hasDerivAt_id' _).const_mul (t * (2 * δ)) using 1
          · ring
        convert h5.add h4' using 1
        · ring
      rw [← h6]
      exact h4
    rw [hh.deriv]
    ring

/-- The caustic value: the image of the unique fold point, `y_c(t) = Φ_t(x*)`. -/
def quadCaustic (γ β δ t : ℝ) : ℝ :=
  characteristicMap (quadDatum γ β δ) t (quadFoldPoint β δ t)

/-- Unfolding of the carrier map for the quadratic datum (definitional, used to align goals). -/
theorem characteristicMap_quadDatum (γ β δ t x : ℝ) :
    characteristicMap (quadDatum γ β δ) t x = x + (γ + β * x + δ * x ^ 2) * t := rfl

/-- Unfolding of the caustic value (definitional). -/
theorem quadCaustic_eq (γ β δ t : ℝ) :
    quadCaustic γ β δ t = quadFoldPoint β δ t +
      (γ + β * quadFoldPoint β δ t + δ * quadFoldPoint β δ t ^ 2) * t := rfl

/-- **Completing the square.** The quadratic projection is exactly a square in the Lagrangian
coordinate: `Φ_t(x) − y = tδ·(x − x*)² + (y_c − y)`. This is the identity that turns every fiber
count into a statement about `z² = r`. -/
theorem quadCompleteSquare (γ β δ t x y : ℝ) (ht : t ≠ 0) (hδ : δ ≠ 0) :
    characteristicMap (quadDatum γ β δ) t x - y =
      t * δ * (x - quadFoldPoint β δ t) ^ 2 + (quadCaustic γ β δ t - y) := by
  have hrel : (1 : ℝ) + t * β + 2 * t * δ * quadFoldPoint β δ t = 0 := by
    rw [show ((1 : ℝ) + t * β + 2 * t * δ * quadFoldPoint β δ t) =
        1 + t * (β + 2 * δ * quadFoldPoint β δ t) from by ring]
    exact quadFoldPoint_eq β δ t ht hδ
  rw [characteristicMap_quadDatum, quadCaustic_eq]
  linear_combination (x - quadFoldPoint β δ t) * hrel

/-- **Fiber ⇔ square.** For `t·δ ≠ 0`, `y` is attained by the quadratic projection at `x` exactly
when `(x − x*)² = (y − y_c)/(tδ)` — the fiber equation reduced to `z² = r`. -/
theorem quadFiber_iff_sq {γ β δ t y x : ℝ} (ht : t ≠ 0) (hδ : δ ≠ 0) :
    characteristicMap (quadDatum γ β δ) t x = y ↔
      (x - quadFoldPoint β δ t) ^ 2 = (y - quadCaustic γ β δ t) / (t * δ) := by
  have htd : t * δ ≠ 0 := mul_ne_zero ht hδ
  have hcs := quadCompleteSquare γ β δ t x y ht hδ
  rw [characteristicMap_quadDatum, quadCaustic_eq] at hcs
  have htd2 : t * δ ≠ 0 := mul_ne_zero ht hδ
  constructor
  · intro hx
    rw [characteristicMap_quadDatum] at hx
    have h2 : t * δ * (x - quadFoldPoint β δ t) ^ 2 =
        y - (quadFoldPoint β δ t + (γ + β * quadFoldPoint β δ t +
          δ * quadFoldPoint β δ t ^ 2) * t) := by
      rw [hx] at hcs
      rw [sub_self] at hcs
      linarith
    rw [quadCaustic_eq]
    field_simp [htd2]
    nlinarith [h2]
  · intro h2
    rw [quadCaustic_eq] at h2
    have h3 : t * δ * (x - quadFoldPoint β δ t) ^ 2 =
        y - (quadFoldPoint β δ t + (γ + β * quadFoldPoint β δ t +
          δ * quadFoldPoint β δ t ^ 2) * t) := by
      field_simp [htd2] at h2 ⊢
      nlinarith
    have h4 : x + (γ + β * x + δ * x ^ 2) * t - y = 0 := by linarith
    rw [characteristicMap_quadDatum]
    linarith

/-- **Two fibers above/below (per the sign of `tδ`): the caustic crossing.** Where the discriminant
`Δ(t,y) = (1+βt)² − 4(tδ)(tγ−y) = 4(tδ)²·r` is positive, the value `y` has exactly two Lagrangian
preimages — the multi-valued classical solution, born at the fold. -/
theorem quadFiber_two {γ β δ t y : ℝ} (ht : t ≠ 0) (hδ : δ ≠ 0)
    (h : 0 < (y - quadCaustic γ β δ t) / (t * δ)) :
    ∃ x₁ x₂, x₁ ≠ x₂ ∧ characteristicMap (quadDatum γ β δ) t x₁ = y ∧
      characteristicMap (quadDatum γ β δ) t x₂ = y := by
  set r := (y - quadCaustic γ β δ t) / (t * δ) with hrdef
  have hr : 0 < r := h
  have hsqrt : Real.sqrt r > 0 := Real.sqrt_pos.mpr hr
  set p := quadFoldPoint β δ t with hpdef
  refine ⟨p + Real.sqrt r, p - Real.sqrt r, ?_, ?_, ?_⟩
  · intro he
    linarith [hsqrt]
  · rw [quadFiber_iff_sq ht hδ]
    have h5 : (p + Real.sqrt r - p) ^ 2 = (Real.sqrt r) ^ 2 := by ring
    rw [h5, Real.sq_sqrt hr.le]
  · rw [quadFiber_iff_sq ht hδ]
    have h5 : (p - Real.sqrt r - p) ^ 2 = (Real.sqrt r) ^ 2 := by ring
    rw [h5, Real.sq_sqrt hr.le]

/-- **The unique fiber is the caustic point:** at `y = y_c` the two preimages collide into the fold
point — discriminant zero, the single double root. -/
theorem quadFiber_unique {γ β δ t y : ℝ} (ht : t ≠ 0) (hδ : δ ≠ 0)
    (h : (y - quadCaustic γ β δ t) / (t * δ) = 0) :
    ∃! x, characteristicMap (quadDatum γ β δ) t x = y := by
  refine ⟨quadFoldPoint β δ t, ?_, fun w hw => ?_⟩
  · show characteristicMap (quadDatum γ β δ) t (quadFoldPoint β δ t) = y
    rw [quadFiber_iff_sq ht hδ]
    have h2 : (quadFoldPoint β δ t - quadFoldPoint β δ t) ^ 2 = (0 : ℝ) := by ring
    rw [h2]
    exact h.symm
  · dsimp only at hw
    rw [quadFiber_iff_sq ht hδ] at hw
    have h2 : (w - quadFoldPoint β δ t) * (w - quadFoldPoint β δ t) = 0 := by
      rw [← pow_two]
      exact hw.trans h
    exact sub_eq_zero.mp (mul_self_eq_zero.mp h2)

/-- **No fiber across the caustic:** on the other side the value is never attained — the same sign
law the cusp cubic obeys, now for the characteristic projection's fibers. -/
theorem quadFiber_none {γ β δ t y : ℝ} (ht : t ≠ 0) (hδ : δ ≠ 0)
    (h : (y - quadCaustic γ β δ t) / (t * δ) < 0) :
    ∀ x, characteristicMap (quadDatum γ β δ) t x ≠ y := by
  intro x hx
  rw [quadFiber_iff_sq ht hδ] at hx
  nlinarith [pow_two_nonneg (x - quadFoldPoint β δ t)]

end Quadratic

section Similarity

/-- **The similarity branch is a carrier characteristic map at time 1:**
`forwardScalar a z q = characteristicMap (fun w ↦ −z²·w^a) 1 q`. The doc's
`F(q; τ, z) = q − z²q^{2h} − τ` is the equilibrium equation of the carrier's own projection map —
the construction's "no fold before the deadline" and the carrier's stretch story are the same
object at `t = 1`, `τ` the shift. -/
theorem forwardScalar_charMap (a z q : ℝ) :
    forwardScalar a z q = characteristicMap (fun w : ℝ => -(z ^ 2) * w ^ a) 1 q := by
  rw [forwardScalar, characteristicMap_apply]
  ring

/-- The carrier's stretch of the similarity datum is the module's `scalarSlope`:
`deriv (forwardScalar a z ·) q = 1 − z²·a·q^{a−1}` for `q > 0` (`Navier/Construction/
SimilarityCoordinates.lean`). -/
theorem deriv_forwardScalar {a z q : ℝ} (hq : 0 < q) :
    deriv (fun w => forwardScalar a z w) q = scalarSlope a z q := by
  have h1 : HasDerivAt (fun w : ℝ => (w : ℝ)) 1 q := hasDerivAt_id' q
  have h2 : HasDerivAt (fun w : ℝ => w ^ a) (a * q ^ (a - 1)) q :=
    Real.hasDerivAt_rpow_const (Or.inl hq.ne')
  have h3 : HasDerivAt (fun w : ℝ => z ^ 2 * w ^ a) (z ^ 2 * (a * q ^ (a - 1))) q :=
    h2.const_mul (z ^ 2)
  have h4 : HasDerivAt (fun w : ℝ => w - z ^ 2 * w ^ a) (1 - z ^ 2 * (a * q ^ (a - 1))) q :=
    h1.sub h3
  have hf : (fun w : ℝ => w - z ^ 2 * w ^ a) = (fun w => forwardScalar a z w) := rfl
  have h5 := h4.deriv
  rw [hf] at h5
  have h6 : (1 : ℝ) - z ^ 2 * (a * q ^ (a - 1)) = scalarSlope a z q := by
    dsimp only [scalarSlope]
    ring
  exact h5.trans h6

/-- **The doc's certificate, quantitative.** At every root `forwardScalar a z q = τ`:
`scalarSlope a z q = 1 − a + a·τ/q`. This is the displayed identity
`∂F/∂q = 1 − 2h + 2h·τ/q` of `docs/CATASTROPHE_CONNECTIONS.md` (`a = 2h`) as a checked lemma. -/
theorem foldMargin_similarity {a τ z q : ℝ} (ha : 0 < a) (ha1 : a < 1) (hq : 0 < q)
    (hroot : forwardScalar a z q = τ) :
    scalarSlope a z q = 1 - a + a * (τ / q) := by
  have hz : z ^ 2 * q ^ a = q - τ := by
    dsimp only [forwardScalar] at hroot
    linarith
  have _ha0 : (0 : ℝ) ≤ a := le_of_lt ha
  have _ha10 : a ≤ 1 := le_of_lt ha1
  dsimp only [scalarSlope]
  rw [Real.rpow_sub_one hq.ne']
  field_simp [hq.ne']
  nlinarith [hz, ha, ha1]

/-- **Strict margin.** For `τ > 0` the slope at the root exceeds `1 − a = 1 − 2h`: the doc's
`> 1 − 2h` as a checked inequality — the distance to a fold, measured in the stretch, is at least
`1 − a + a·τ/q > 1 − a`. -/
theorem foldMargin_strict {a τ z q : ℝ} (ha : 0 < a) (ha1 : a < 1) (hq : 0 < q) (hτ : 0 < τ)
    (hroot : forwardScalar a z q = τ) :
    1 - a < scalarSlope a z q := by
  rw [foldMargin_similarity ha ha1 hq hroot]
  nlinarith [div_pos hτ hq]

/-- Slope margin at the root, non-strict form (`τ ≥ 0`): `scalarSlope ≥ 1 − a`. -/
theorem foldMargin_ge {a τ z q : ℝ} (ha : 0 < a) (ha1 : a < 1) (hq : 0 < q) (hτ : 0 ≤ τ)
    (hroot : forwardScalar a z q = τ) :
    1 - a ≤ scalarSlope a z q := by
  rw [foldMargin_similarity ha ha1 hq hroot]
  nlinarith [div_nonneg hτ hq.le, ha.le, ha1]

/-- **No fold before the deadline.** For `τ > 0` the physical scalar branch never develops a fold:
no root of the similarity equation is a double root (the carrier's fold condition is the vanishing
of the stretch, i.e. of `scalarSlope`, at a root — impossible on the branch by `foldMargin_strict`). -/
theorem similarity_no_fold {a τ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hτ : 0 < τ) (z : ℝ) :
    ¬ ∃ q, 0 < q ∧ forwardScalar a z q = τ ∧ scalarSlope a z q = 0 := by
  rintro ⟨q, hq, hroot, hslope⟩
  rw [foldMargin_similarity ha ha1 hq hroot] at hslope
  have : (0 : ℝ) < a * (τ / q) := mul_pos ha (div_pos hτ hq)
  linarith [sub_nonneg.mpr ha1.le, this]

/-- **Where the fold actually is.** A double root forces `τ = q·(a−1)/a < 0`: the fold locus of the
construction's own `(τ, z)` data family lives strictly below `τ = 0`, so the whole physical
half-plane is regular — the quantitative no-fold statement the doc's identity claims. -/
theorem similarity_fold_forces_negative_tau {a z q τ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hq : 0 < q)
    (hroot : forwardScalar a z q = τ) (hslope : scalarSlope a z q = 0) : τ < 0 := by
  have hzq : z ^ 2 * q ^ (a - 1) * a = 1 := by
    dsimp only [scalarSlope] at hslope
    linarith
  have hz2 : 0 < z ^ 2 := by
    by_contra hc
    push Not at hc
    have hz2eq : z ^ 2 = 0 := by nlinarith [pow_two_nonneg z]
    have hz0 : z = 0 := by
      rw [pow_two] at hz2eq
      exact mul_self_eq_zero.mp hz2eq
    rw [hz0] at hzq
    norm_num at hzq
  have h2 : q ^ (1 - a) * q ^ (a - 1) = 1 := by
    have h : (1 - a : ℝ) + (a - 1) = 0 := by ring
    rw [← Real.rpow_add hq, h, Real.rpow_zero]
  have hqa : q ^ (1 - a) = a * z ^ 2 := by
    calc q ^ (1 - a) = q ^ (1 - a) * 1 := (mul_one _).symm
      _ = q ^ (1 - a) * (z ^ 2 * q ^ (a - 1) * a) := by rw [hzq]
      _ = (q ^ (1 - a) * q ^ (a - 1)) * (z ^ 2 * a) := by ring
      _ = 1 * (z ^ 2 * a) := by rw [h2]
      _ = a * z ^ 2 := by ring
  have hzq2 : z ^ 2 * q ^ a = q / a := by
    have h4 : q = q ^ (1 - a) * q ^ a := by
      have h5 : (1 - a : ℝ) + a = 1 := by ring
      rw [← Real.rpow_add hq, h5, Real.rpow_one]
    rw [hqa] at h4
    field_simp [ha.ne', ne_of_gt hz2]
    nlinarith
  dsimp only [forwardScalar] at hroot
  have h6 : τ = q - q / a := by linarith
  have h7 : q - q / a = q * (a - 1) / a := by
    field_simp [ha.ne']
  rw [h6, h7]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hq (by linarith)) ha

/-- **The fold curve of the construction's data family, computed.** For `0 < a < 1`: a double root
of `forwardScalar a z · = τ` exists iff `z ≠ 0` and
`τ = −(1−a)/a · (a·z²)^{1/(1−a)}`, the unique fold abscissa being `q = (a·z²)^{1/(1−a)}`. This is
the repository's own two-parameter `(τ, z)` family exhibiting the fold-appearance/disappearance
across a codimension-1 curve meeting at the cusp point `(z, τ) = (0, 0)`, and it shows
`τ > 0` is disjoint from the fold locus (`similarity_no_fold`). -/
theorem similarity_foldCurve {a z τ : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (∃ q, 0 < q ∧ forwardScalar a z q = τ ∧ scalarSlope a z q = 0) ↔
      (0 < z ^ 2 ∧ τ = -(1 - a) / a * (a * z ^ 2) ^ (1 / (1 - a))) := by
  constructor
  · rintro ⟨q, hq, hroot, hslope⟩
    have hzq : z ^ 2 * q ^ (a - 1) * a = 1 := by
      dsimp only [scalarSlope] at hslope
      linarith
    have hz2 : 0 < z ^ 2 := by
      by_contra hc
      push Not at hc
      have hz2eq : z ^ 2 = 0 := by nlinarith [pow_two_nonneg z]
      have hz0 : z = 0 := by
        rw [pow_two] at hz2eq
        exact mul_self_eq_zero.mp hz2eq
      rw [hz0] at hzq
      norm_num at hzq
    have hp : 0 < a * z ^ 2 := mul_pos ha hz2
    have h2 : q ^ (1 - a) * q ^ (a - 1) = 1 := by
      have h : (1 - a : ℝ) + (a - 1) = 0 := by ring
      rw [← Real.rpow_add hq, h, Real.rpow_zero]
    have hqa : q ^ (1 - a) = a * z ^ 2 := by
      calc q ^ (1 - a) = q ^ (1 - a) * 1 := (mul_one _).symm
        _ = q ^ (1 - a) * (z ^ 2 * q ^ (a - 1) * a) := by rw [hzq]
        _ = (q ^ (1 - a) * q ^ (a - 1)) * (z ^ 2 * a) := by ring
        _ = 1 * (z ^ 2 * a) := by rw [h2]
        _ = a * z ^ 2 := by ring
    have hqval : q = (a * z ^ 2) ^ (1 / (1 - a)) := by
      have h3 : (q ^ (1 - a)) ^ (1 / (1 - a)) = q := by
        rw [← Real.rpow_mul hq.le,
          show ((1 - a) * (1 / (1 - a)) : ℝ) = 1 by field_simp, Real.rpow_one]
      rw [← h3, hqa]
    have hzq2 : z ^ 2 * q ^ a = q / a := by
      have h4 : q = q ^ (1 - a) * q ^ a := by
        have h5 : (1 - a : ℝ) + a = 1 := by ring
        rw [← Real.rpow_add hq, h5, Real.rpow_one]
      rw [hqa] at h4
      field_simp [ha.ne', ne_of_gt hp]
      nlinarith
    dsimp only [forwardScalar] at hroot
    refine ⟨hz2, ?_⟩
    have h6 : τ = q - q / a := by linarith
    rw [h6, hqval]
    field_simp [ha.ne']
    ring
  · rintro ⟨hz, rfl⟩
    set q : ℝ := (a * z ^ 2) ^ (1 / (1 - a)) with hqdef
    have hp : 0 < a * z ^ 2 := mul_pos ha hz
    have hq : 0 < q := Real.rpow_pos_of_pos hp (1 / (1 - a))
    have h1 : q ^ (1 - a) = a * z ^ 2 := by
      rw [hqdef, ← Real.rpow_mul hp.le,
        show ((1 / (1 - a)) * (1 - a) : ℝ) = 1 by field_simp, Real.rpow_one]
    have hnp : (a * z ^ 2 : ℝ) ≠ 0 := ne_of_gt hp
    have h2 : q ^ (a - 1) = 1 / (a * z ^ 2) := by
      rw [show (a - 1 : ℝ) = -(1 - a) by ring, Real.rpow_neg hq.le, h1, inv_eq_one_div]
    have hslope : scalarSlope a z q = 0 := by
      dsimp only [scalarSlope]
      rw [h2]
      have h5 : z ^ 2 * a * (1 / (a * z ^ 2)) = 1 := by
        rw [mul_comm (z ^ 2) a, mul_one_div, div_self hnp]
      linarith
    have hzq2 : z ^ 2 * q ^ a = q / a := by
      have h4 : q = q ^ (1 - a) * q ^ a := by
        have h5 : (1 - a : ℝ) + a = 1 := by ring
        rw [← Real.rpow_add hq, h5, Real.rpow_one]
      rw [h1] at h4
      field_simp [ha.ne', ne_of_gt hp]
      nlinarith
    refine ⟨q, hq, ?_, hslope⟩
    dsimp only [forwardScalar]
    rw [hzq2]
    field_simp [ha.ne']
    ring

/-- **The doc's `h = 1/6` resonance, computed.** At `a = 1/3` (`2h = 1/3`, i.e. `h = 1/6` — the
threshold exponent of the doc's scaling-law paragraph) the fold curve of `similarity_foldCurve` is
the semicubical parabola `τ = −2/(3√3)·|z|³` — the same contact type as the cusp discriminant
`27b² = −4a³`. A computed identity for this family's own curve, not a classification claim. -/
theorem similarity_foldCurve_oneThird {τ z : ℝ}
    (hτ : τ = -(1 - (1 / 3 : ℝ)) / (1 / 3) *
      (((1 / 3) * z ^ 2) ^ ((1 : ℝ) / (1 - (1 / 3))))) :
    τ = -2 / (3 * Real.sqrt 3) * |z| ^ 3 := by
  have hexp : (1 : ℝ) / (1 - (1 / 3)) = (3 : ℝ) / 2 := by norm_num
  have hc : -(1 - (1 / 3 : ℝ)) / (1 / 3) = -(2 : ℝ) := by norm_num
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hbase : ((1 / 3 : ℝ) * z ^ 2) ^ ((3 : ℝ) / 2) = |z| ^ 3 / (3 * Real.sqrt 3) := by
    have hsq : (0 : ℝ) ≤ (1 / 3 : ℝ) * z ^ 2 := by nlinarith [pow_two_nonneg z]
    have h6 : ((3 : ℝ) / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
    rw [h6]
    have h1 : ((1 / 3 : ℝ) * z ^ 2) ^ ((1 : ℝ) + (1 / 2 : ℝ)) =
        ((1 / 3 : ℝ) * z ^ 2) * Real.sqrt ((1 / 3 : ℝ) * z ^ 2) := by
      rcases hsq.eq_or_lt with he | hgt
      · rw [← he,
          Real.zero_rpow (by norm_num : ((1 : ℝ) + (1 / 2 : ℝ)) ≠ 0),
          Real.sqrt_zero, mul_zero]
      · rw [Real.rpow_add hgt (1 : ℝ) (1 / 2 : ℝ), Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [h1]
    have hs3 : Real.sqrt ((1 / 3 : ℝ)) = 1 / Real.sqrt 3 := by
      have hlt : Real.sqrt ((1 / 3 : ℝ)) * Real.sqrt ((1 / 3 : ℝ)) = (1 / 3 : ℝ) :=
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ (1 / 3 : ℝ))
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) :=
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      have hrt : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (1 / 3 : ℝ) := by
        field_simp [h3.ne']
        nlinarith [hsq3]
      have hL : 0 ≤ Real.sqrt ((1 / 3 : ℝ)) := Real.sqrt_nonneg _
      have hR : 0 ≤ 1 / Real.sqrt 3 := div_nonneg zero_le_one (Real.sqrt_nonneg 3)
      rcases mul_self_eq_mul_self_iff.mp (hlt.trans hrt.symm) with hh | hh
      · exact hh
      · linarith [hL, hR, hh]
    have h2 : Real.sqrt ((1 / 3 : ℝ) * z ^ 2) = |z| / Real.sqrt 3 := by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ (1 / 3 : ℝ) by norm_num) (z ^ 2),
        Real.sqrt_sq_eq_abs, hs3]
      ring
    rw [h2]
    have hz2 : z ^ 2 * |z| = |z| ^ 3 := by
      by_cases hz0 : (0 : ℝ) ≤ z
      · rw [abs_of_nonneg hz0]
        ring
      · rw [abs_of_neg (by linarith : z < 0)]
        ring
    calc ((1 / 3 : ℝ) * z ^ 2) * (|z| / Real.sqrt 3)
        = (z ^ 2 * |z|) / (3 * Real.sqrt 3) := by field_simp [h3.ne']
      _ = |z| ^ 3 / (3 * Real.sqrt 3) := by rw [hz2]
  have hbase2 :
      ((1 / 3 : ℝ) * z ^ 2) ^ ((1 : ℝ) / (1 - (1 / 3))) = |z| ^ 3 / (3 * Real.sqrt 3) :=
    (congrArg (fun e : ℝ => ((1 / 3 : ℝ) * z ^ 2) ^ e) hexp).trans hbase
  rw [hτ, hc, hbase2]
  ring

/-- **Distance to the fold in the construction's own coordinate.** A root of
`forwardScalar a z · = τ` satisfies `q^{1−a} − a·z² = τ·q^{−a} + (1−a)·z²`: the fold abscissa is
exactly where `q^{1−a} = a·z²` (`similarity_foldCurve`), so the physical root (`τ > 0`) sits beyond
every fold candidate by a positive measured amount — a distance-to-catastrophe for the actual
similarity coordinate. -/
theorem similarity_rootFoldGap {a τ z q : ℝ} (ha : 0 < a) (ha1 : a < 1) (hq : 0 < q) (hτ : 0 < τ)
    (hroot : forwardScalar a z q = τ) :
    q ^ (1 - a) - a * z ^ 2 = τ / q ^ a + (1 - a) * z ^ 2 ∧
      (0 : ℝ) < q ^ (1 - a) - a * z ^ 2 := by
  have _ha0 : (0 : ℝ) ≤ a := le_of_lt ha
  have hfac : forwardScalar a z q = q ^ a * (q ^ (1 - a) - z ^ 2) := forwardScalar_factor hq a z
  rw [hroot] at hfac
  have haq : 0 < q ^ a := Real.rpow_pos_of_pos hq a
  have h1 : q ^ (1 - a) - z ^ 2 = τ / q ^ a := by
    field_simp [haq.ne']
    nlinarith
  have h2 : q ^ (1 - a) - a * z ^ 2 = τ / q ^ a + (1 - a) * z ^ 2 := by nlinarith
  exact ⟨h2, by
    have : (0 : ℝ) < τ / q ^ a := div_pos hτ haq
    nlinarith [sub_nonneg.mpr ha1.le, pow_two_nonneg z, this, ha]⟩

end Similarity

section Robustness

/-- **Quantitative stability of "no fold": distance `m` in the `C¹` derivative norm.** If a map's
derivative is bounded below by `m > 0`, then any `C¹` perturbation whose derivative is smaller than
`m` everywhere cannot create a fold (a double zero) anywhere — the fold locus is at `C¹`-distance
at least `m`. Read against the carrier: for slope-bounded data the stretch bound
`−u₀' ≤ M, t·M < 1` supplies `m = 1 − t·M` (`injective_characteristicMap_of_slope_bound`'s
hypotheses, restated as a fold-distance law). -/
theorem foldFree_of_slope_margin {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    {m : ℝ} (hm : 0 < m) (hf' : ∀ x, m ≤ deriv f x) (hg' : ∀ x, |deriv g x| < m) :
    ∀ x, ¬(f x + g x = 0 ∧ deriv (fun y => f y + g y) x = 0) := by
  have _hm0 : (0 : ℝ) ≤ m := le_of_lt hm
  intro x ⟨_, hsum⟩
  have hd : deriv (fun y => f y + g y) x = deriv f x + deriv g x :=
    deriv_add (hf x) (hg x)
  rw [hd] at hsum
  have hlb := (abs_lt.mp (hg' x)).1
  nlinarith [hf' x, hlb, hm]

/-- **No-fold margin in the carrier's own vocabulary.** For slope-bounded data with `t·M < 1`, the
time-`t` slice of the carrier's `foldLocus` is empty (the stretch is `≥ 1 − t·M > 0` everywhere)
and the projection is injective via the carrier theorem — the quantitative distance-to-fold
statement, discharged through `Navier/Routes/RH/CharacteristicFold.lean`. -/
theorem foldFree_characteristic_of_slope_bound {u₀ : ℝ → ℝ} (hu : Differentiable ℝ u₀)
    {M t : ℝ} (ht : 0 ≤ t) (hM : ∀ x, -deriv u₀ x ≤ M) (hMt : t * M < 1) :
    (∀ x, (x, t) ∉ foldLocus u₀) ∧ Function.Injective (characteristicMap u₀ t) := by
  refine ⟨fun x hx => ?_, injective_characteristicMap_of_slope_bound hu ht hM hMt⟩
  obtain ⟨_, hs⟩ := hx
  unfold characteristicStretch at hs
  have h2 : deriv u₀ x ≥ -M := by linarith [hM x]
  have h3 : t * deriv u₀ x ≥ -(t * M) := by nlinarith [mul_le_mul_of_nonneg_left h2 ht]
  linarith

end Robustness

end Navier.Routes.RH.Catastrophe
