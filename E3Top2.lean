import Navier.Analysis.ContinuousLeiLinSpace
import Navier.Analysis.ContinuousLeiLinTimeDuhamel
import Navier.Analysis.ContinuousLeiLinDissipation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Navier.Analysis.ContinuousLeiLinSelfMapTop1

/-!
# Continuous Lei--Lin mild self-map budgets on `R^3`

The lattice driver `CriticalMildSmallDataGlobal.smallDataGlobalMild` closes its
fixed point on two budget facts evaluated on the spacetime ball
`sup_t ‖v t‖ <= 2 * ‖a‖`:

1. the image `X⁻¹` bound `‖mild image t‖ <= ‖a‖ + (3 * ν⁻¹) * (2 * ‖a‖)²`
   (lattice `norm_criticalMildImage_gap_le`);
2. the same bound for the time-integrated dissipation of the image, so the
   complete spacetime ball is preserved.

This module supplies the exact continuous analogues on the literal Fourier
carrier: the mild self-map `continuousMildImage` (free heat term plus the
quadratic Duhamel term of `ContinuousLeiLinTimeDuhamel`) obeys

* `coordinateXm1Mass` budget: the image's coordinate `X⁻¹` mass at every
  time is bounded by `coordinateXm1Mass a` plus `3` times the time integral
  of the interpolated mass product `coordinateXm1Mass * coordinateX1Mass`
  (`continuousMildImage_coordinateXm1Mass_le`);
* `coordinateX1Mass` budget: the image's time-integrated `X¹` mass on a
  horizon `[0, T]` is bounded by `ν⁻¹` times the same shape
  (`integral_coordinateX1Mass_continuousMildImage_le`).

Combined with the ball hypotheses `coordinateXm1Mass (u s) <= 2 * R` and
`∫₀ᵀ coordinateX1Mass (u s) ds <= 2 * ν⁻¹ * R` for `R := coordinateXm1Mass a`,
the two budgets close self-map-wise: the image `X⁻¹` budget is
`R + 12 * ν⁻¹ * R²` and the image dissipation budget `ν⁻¹ * (R + 12 * ν⁻¹ * R²)`,
so `R <= ν / 16` (the lattice threshold) gives `(7/4) * R` and
`(7/4) * ν⁻¹ * R` — strictly inside `(2 * R, 2 * ν⁻¹ * R)`.  This is the
weight-compatible transport of the `ε = ν / 16` small-data threshold from the
Fourier lattice onto the whole-space carrier, with the attained constant
reported honestly (lattice-matching `ν / 16`; the raw budget closes already at
`ν / 12`).  The fixed-point obligations named by this
module as its residual — contraction of the image on the spacetime metric and
completeness of the ball — were discharged downstream: the linear contraction
(factor `3/4` at `R ≤ ν / 16`, consuming this module's mild-image budgets) is
`Navier.Analysis.ContinuousLeiLinMildFixedPoint.mildLift_contraction`, built
from the `X¹` slot chain of
`Navier/Analysis/ContinuousLeiLinBanachContraction.lean`
(`X1_slot_admissible_reduction`) and the `X⁻¹` slot of
`Navier/Analysis/ContinuousLeiLinAdmissibleContraction.lean`; the fixed point
itself is `actual_existsUnique_mildFixedPoint`, conditional on the named
`MildAssemblyLeaves` bundle; completeness of the ball subtype is the instance
`Navier.Analysis.ContinuousLeiLinLinkedComplete.linkedAdmissibleBoxComplete`.
What remains open is the non-degenerate discharge of that leaf bundle (the
every-time `X¹` leaf `hmX1Time`), recorded in
`Navier/Analysis/ContinuousLeiLinMildAssemblyLeaves.lean`.

Reference: T. Kato, Math. Z. 187 (1984), "Strong `L^p`-solutions of the
Navier--Stokes equation in `R^m`"; Z. Lei and F. Lin, Comm. Pure Appl. Math.
64 (2011), Sec. 2--3 for the critical-space self-map scheme whose continuous
analogue is assembled here.
Mathlib inputs: `integral_mono`, `integral_add`, `integral_undef`,
`Measurable.pow_const`, `HasFiniteIntegral.mono`, `Integrable.mono`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section

open MeasureTheory Set Filter Topology BigOperators
open scoped NNReal ENNReal
open Navier.Analysis.ContinuousLeiLinSpace
open Navier.Analysis.ContinuousLeiLinTimeDuhamel
open Navier.Analysis.ComplexLerayNorm
open Navier.Analysis.ContinuousLeiLinDissipation

namespace Navier.Analysis.ContinuousLeiLinSelfMap

/-! ## Split note (GRID-WARP-RETRY2-1205)
Part of the former single `Navier.Analysis.ContinuousLeiLinSelfMap` file, split
so single-module elaboration stays under the fixed 8192MB group-RSS budget
(single-file peak was group RSS 8218-8539MB). Every declaration keeps its
namespace and statement byte-identical; this file imports the previous part.
Helper lemmas (`ball_modulus_sqrt_bounds`, `ball_modulus_duhamel_w`,
`ball_modulus_duhamel_v`) were extracted from the proof of
`continuousMildImage_sub_coordinateXm1Mass_le_ball_modulus` (identical
statement) to keep single-module elaboration under the budget.
-/
/-- Chunk H, step 3: the per-slot weighted interpolation inside the time
square root: `sqrt (∫ X⁰(u)²) <= sqrt (∫ X⁻¹(u) * X¹(u))`, from the pointwise
`X⁰` interpolation inequality of `ContinuousLeiLinTimeDuhamel` fed through
`integral_mono_of_nonneg`. -/
theorem sqrt_X0_sq_le_sqrt_Xm1_mul_X1
    (u : ℝ -> ES -> ComplexSpace) (T : ℝ)
    (hum1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖u r η j‖))
    (hu1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖u r η j‖))
    (hmixed : Integrable (fun s : ℝ =>
        coordinateXm1Mass (u s) * coordinateX1Mass (u s))
        (volume.restrict (Icc (0 : ℝ) T))) :
    Real.sqrt (∫ s in Icc (0 : ℝ) T, coordinateX0Mass (u s) ^ 2) <=
      Real.sqrt (∫ s in Icc (0 : ℝ) T,
        coordinateXm1Mass (u s) * coordinateX1Mass (u s)) := by
  refine Real.sqrt_le_sqrt
      (integral_mono_of_nonneg (μ := volume.restrict (Icc (0 : ℝ) T))
        ?_ hmixed ?_)
  · filter_upwards with s
    exact pow_two_nonneg _
  · filter_upwards with s
    exact coordinateX0Mass_sq_le_coordinateXm1Mass_mul_coordinateX1Mass (u s)
      (fun i => hum1 s i) (fun i => hu1 s i)

/-- Chunk H, step 3b: a slot whose pointwise `X⁻¹` mass is at most `2 R` on
the interval and whose total `X¹` mass is at most `2 ν⁻¹ R` has time
`L²`-`X⁰` square root at most `2 R sqrt ν⁻¹`.  This is the square-root form
of the ball budget used by the lift. -/
private theorem sqrt_integral_X0_sq_le_two_R_mul_sqrt_invNu
    (u : ℝ -> ES -> ComplexSpace) (ν t R : ℝ) (hν : 0 < ν) (hR : 0 <= R)
    (hum1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖u r η j‖))
    (hu1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖u r η j‖))
    (hmixed : Integrable (fun s : ℝ =>
        coordinateXm1Mass (u s) * coordinateX1Mass (u s))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hXm1 : ∀ s ∈ Icc (0 : ℝ) t, coordinateXm1Mass (u s) <= 2 * R)
    (hX1int : Integrable (fun s : ℝ => coordinateX1Mass (u s))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hX1 : ∫ s in Icc (0 : ℝ) t, coordinateX1Mass (u s) <= 2 * ν⁻¹ * R) :
    Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateX0Mass (u s) ^ 2) <=
      2 * R * Real.sqrt ν⁻¹ := by
  refine (sqrt_X0_sq_le_sqrt_Xm1_mul_X1 u t hum1 hu1 hmixed).trans ?_
  refine ((Real.sqrt_le_sqrt ?_).trans_eq
    (Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) <= 2) hR)
      (Real.sqrt_nonneg _))))
  calc ∫ s in Icc (0 : ℝ) t, coordinateXm1Mass (u s) * coordinateX1Mass (u s)
      <= ∫ s in Icc (0 : ℝ) t, (2 * R) * coordinateX1Mass (u s) := by
        refine integral_mono_of_nonneg (μ := volume.restrict (Icc (0 : ℝ) t))
          ?_ (Integrable.smul (2 * R) hX1int) ?_
        · filter_upwards with s
          exact mul_nonneg (coordinateXm1Mass_nonneg (u s))
            (coordinateX1Mass_nonneg (u s))
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact mul_le_mul_of_nonneg_right (hXm1 s hs)
            (coordinateX1Mass_nonneg (u s))
    _ = (2 * R) * ∫ s in Icc (0 : ℝ) t, coordinateX1Mass (u s) := by
        exact integral_smul (μ := volume.restrict (Icc (0 : ℝ) t))
          (c := 2 * R) (f := fun s => coordinateX1Mass (u s))
    _ <= (2 * R) * (2 * ν⁻¹ * R) :=
        mul_le_mul_of_nonneg_left hX1
          (mul_nonneg (by norm_num : (0 : ℝ) <= 2) hR)
    _ = 4 * ν⁻¹ * R ^ 2 := by ring
    _ = (2 * R * Real.sqrt ν⁻¹) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hν.le)]
        ring


/-- Split-off sqrt bounds for `continuousMildImage_sub_coordinateXm1Mass_le_ball_modulus`
    (proved with the exact subproofs of the original; the main theorem keeps its
    statement and delegates these three bounds here). -/
theorem ball_modulus_sqrt_bounds
    (ν : ℝ) (hν : 0 < ν)
    (u v : ℝ -> ES -> ComplexSpace) (R t : ℝ) (hR : 0 <= R)
    (wXm1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖(u - v) r η j‖))
    (wX1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖(u - v) r η j‖))
    (hmixedW : Integrable (fun s : ℝ =>
        coordinateXm1Mass ((u - v) s) * coordinateX1Mass ((u - v) s))
        (volume.restrict (Icc (0 : ℝ) t)))
    (uXm1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖u r η j‖))
    (uX1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖u r η j‖))
    (hmixedU : Integrable (fun s : ℝ =>
        coordinateXm1Mass (u s) * coordinateX1Mass (u s))
        (volume.restrict (Icc (0 : ℝ) t)))
    (vXm1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖v r η j‖))
    (vX1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖v r η j‖))
    (hmixedV : Integrable (fun s : ℝ =>
        coordinateXm1Mass (v s) * coordinateX1Mass (v s))
        (volume.restrict (Icc (0 : ℝ) t)))
    (huXm1 : ∀ s ∈ Icc (0 : ℝ) t, coordinateXm1Mass (u s) <= 2 * R)
    (huX1int : Integrable (fun s : ℝ => coordinateX1Mass (u s))
        (volume.restrict (Icc (0 : ℝ) t)))
    (huX1 : ∫ s in Icc (0 : ℝ) t, coordinateX1Mass (u s) <= 2 * ν⁻¹ * R)
    (hvXm1 : ∀ s ∈ Icc (0 : ℝ) t, coordinateXm1Mass (v s) <= 2 * R)
    (hvX1int : Integrable (fun s : ℝ => coordinateX1Mass (v s))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hvX1 : ∫ s in Icc (0 : ℝ) t, coordinateX1Mass (v s) <= 2 * ν⁻¹ * R)
    (A C : ℝ) (hAd : A = Real.sqrt (∫ s in Icc (0 : ℝ) t,
      coordinateXm1Mass ((u - v) s) * coordinateX1Mass ((u - v) s)))
    (hCd : C = 2 * R * Real.sqrt ν⁻¹) :
    Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateX0Mass ((u - v) s) ^ 2) <= A ∧
    Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateX0Mass (u s) ^ 2) <= C ∧
    Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateX0Mass (v s) ^ 2) <= C := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hAd]
    exact sqrt_X0_sq_le_sqrt_Xm1_mul_X1 (u - v) t wXm1 wX1 hmixedW
  · rw [hCd]
    exact sqrt_integral_X0_sq_le_two_R_mul_sqrt_invNu u ν t R hν hR uXm1 uX1
      hmixedU huXm1 huX1int huX1
  · rw [hCd]
    exact sqrt_integral_X0_sq_le_two_R_mul_sqrt_invNu v ν t R hν hR vXm1 vX1
      hmixedV hvXm1 hvX1int hvX1

/-- Duhamel-side bound used by `continuousMildImage_sub_coordinateXm1Mass_le_ball_modulus`. -/
theorem ball_modulus_duhamel_w
    (ν : ℝ) (t : ℝ) (hν : 0 < ν) (u v : ℝ -> ES -> ComplexSpace)
    (hbWU : ∀ i : Fin 3, Integrable (fun p : ES × ℝ =>
        (‖p.1‖⁻¹ : ℝ) • heatMode ν (t - p.2)
          (fun ζ : ES => continuousNavierSource (u - v) u p.2 ζ i) p.1)
        (volume.prod (volume.restrict (Icc (0 : ℝ) t))))
    (hfWU : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (heatMode ν (t - s)
          (fun ζ : ES => continuousNavierSource (u - v) u s ζ i)))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hgWU : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (fun ζ : ES => continuousNavierSource (u - v) u s ζ i))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hb0WU : ∀ s ∈ Icc (0 : ℝ) t, ∀ i : Fin 3,
        Integrable (fun ξ : ES =>
          ‖ξ‖⁻¹ * ‖continuousNavierSource (u - v) u s ξ i‖))
    (hs1WU : ∀ s ∈ Icc (0 : ℝ) t, Integrable (fun ξ : ES => ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource (u - v) u s ξ)))
    (hiWU : Integrable (fun s : ℝ => ∫ ξ : ES, ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource (u - v) u s ξ))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hmw : ∀ r j, AEStronglyMeasurable (fun η : ES => (u - v) r η j))
    (hmu : ∀ r j, AEStronglyMeasurable (fun η : ES => u r η j))
    (hmw0 : ∀ r j, Integrable (fun η : ES => ‖(u - v) r η j‖))
    (hmu0 : ∀ r j, Integrable (fun η : ES => ‖u r η j‖))
    (hprodWU : IntegrableOn (fun r =>
        coordinateX0Mass ((u - v) r) * coordinateX0Mass (u r)) (Icc (0 : ℝ) t))
    (hw2 : Integrable (fun s : ℝ => coordinateX0Mass ((u - v) s) ^ 2)
        (volume.restrict (Icc (0 : ℝ) t)))
    (hu2 : Integrable (fun s : ℝ => coordinateX0Mass (u s) ^ 2)
        (volume.restrict (Icc (0 : ℝ) t))) :
    coordinateXm1Mass (continuousDuhamel ν (u - v) u t) <=
      3 * (Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateX0Mass ((u - v) s) ^ 2) *
        Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateX0Mass (u s) ^ 2)) :=
  coordinateXm1Mass_continuousDuhamel_le_sqrt_product_X0_sq (u - v) u ν t hν
    hbWU hfWU hgWU hb0WU hs1WU hiWU hmw hmu hmw0 hmu0 hprodWU hw2 hu2

/-- Duhamel-side bound used by `continuousMildImage_sub_coordinateXm1Mass_le_ball_modulus`. -/
theorem ball_modulus_duhamel_v
    (ν : ℝ) (t : ℝ) (hν : 0 < ν) (u v : ℝ -> ES -> ComplexSpace)
    (hbVW : ∀ i : Fin 3, Integrable (fun p : ES × ℝ =>
        (‖p.1‖⁻¹ : ℝ) • heatMode ν (t - p.2)
          (fun ζ : ES => continuousNavierSource v (u - v) p.2 ζ i) p.1)
        (volume.prod (volume.restrict (Icc (0 : ℝ) t))))
    (hfVW : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (heatMode ν (t - s)
          (fun ζ : ES => continuousNavierSource v (u - v) s ζ i)))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hgVW : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (fun ζ : ES => continuousNavierSource v (u - v) s ζ i))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hb0VW : ∀ s ∈ Icc (0 : ℝ) t, ∀ i : Fin 3,
        Integrable (fun ξ : ES =>
          ‖ξ‖⁻¹ * ‖continuousNavierSource v (u - v) s ξ i‖))
    (hs1VW : ∀ s ∈ Icc (0 : ℝ) t, Integrable (fun ξ : ES => ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource v (u - v) s ξ)))
    (hiVW : Integrable (fun s : ℝ => ∫ ξ : ES, ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource v (u - v) s ξ))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hmv : ∀ r j, AEStronglyMeasurable (fun η : ES => v r η j))
    (hmw : ∀ r j, AEStronglyMeasurable (fun η : ES => (u - v) r η j))
    (hmv0 : ∀ r j, Integrable (fun η : ES => ‖v r η j‖))
    (hmw0 : ∀ r j, Integrable (fun η : ES => ‖(u - v) r η j‖))
    (hprodVW : IntegrableOn (fun r =>
        coordinateX0Mass (v r) * coordinateX0Mass ((u - v) r)) (Icc (0 : ℝ) t))
    (hv2 : Integrable (fun s : ℝ => coordinateX0Mass (v s) ^ 2)
        (volume.restrict (Icc (0 : ℝ) t)))
    (hw2 : Integrable (fun s : ℝ => coordinateX0Mass ((u - v) s) ^ 2)
        (volume.restrict (Icc (0 : ℝ) t))) :
    coordinateXm1Mass (continuousDuhamel ν v (u - v) t) <=
      3 * (Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateX0Mass (v s) ^ 2) *
        Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateX0Mass ((u - v) s) ^ 2)) :=
  coordinateXm1Mass_continuousDuhamel_le_sqrt_product_X0_sq v (u - v) ν t hν
    hbVW hfVW hgVW hb0VW hs1VW hiVW hmv hmw hmv0 hmw0 hprodVW hv2 hw2

/-- Product bounds used by `continuousMildImage_sub_coordinateXm1Mass_le_ball_modulus`
    (the two `gcongr` steps of the original proof, proved here verbatim). -/
theorem ball_modulus_b_bounds (ν : ℝ) (t : ℝ) (u v : ℝ -> ES -> ComplexSpace)
    (A C : ℝ)
    (hw_sqrt : Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateX0Mass ((u - v) s) ^ 2) <= A)
    (hu_sqrt : Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateX0Mass (u s) ^ 2) <= C)
    (hv_sqrt : Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateX0Mass (v s) ^ 2) <= C)
    (hDwu : coordinateXm1Mass (continuousDuhamel ν (u - v) u t) <=
      3 * (Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateX0Mass ((u - v) s) ^ 2) *
        Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateX0Mass (u s) ^ 2)))
    (hDvw : coordinateXm1Mass (continuousDuhamel ν v (u - v) t) <=
      3 * (Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateX0Mass (v s) ^ 2) *
        Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateX0Mass ((u - v) s) ^ 2))) :
    coordinateXm1Mass (continuousDuhamel ν (u - v) u t) <= 3 * (A * C) ∧
      coordinateXm1Mass (continuousDuhamel ν v (u - v) t) <= 3 * (C * A) := by
  constructor
  · exact hDwu.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hw_sqrt hu_sqrt (Real.sqrt_nonneg _)
        (le_trans (Real.sqrt_nonneg _) hw_sqrt))
      (by norm_num : (0 : ℝ) <= 3))
  · exact hDvw.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hv_sqrt hw_sqrt (Real.sqrt_nonneg _)
        (le_trans (Real.sqrt_nonneg _) hv_sqrt))
      (by norm_num : (0 : ℝ) <= 3))

/-- Final arithmetic step of `continuousMildImage_sub_coordinateXm1Mass_le_ball_modulus`. -/
theorem ball_modulus_sum (ν R t : ℝ) (u v : ℝ -> ES -> ComplexSpace) (A C : ℝ)
    (hAd : A = Real.sqrt (∫ s in Icc (0 : ℝ) t,
      coordinateXm1Mass ((u - v) s) * coordinateX1Mass ((u - v) s)))
    (hCd : C = 2 * R * Real.sqrt ν⁻¹) :
    (3 : ℝ) * (A * C) + 3 * (C * A) = 12 * Real.sqrt ν⁻¹ * R * A := by
  rw [hAd, hCd]
  ring

/-- Chunk H, step 4: the square-root (Hölder-½) modulus of continuity of the
mild image on the whole-space ball.  Combining the difference decomposition
`continuousMildImage_sub_coordinateXm1Mass_le`, the transported Cauchy--Schwarz
slot budget `coordinateXm1Mass_continuousDuhamel_le_sqrt_product_X0_sq`, and
the ball budgets `<= 2 R` (pointwise `X⁻¹`) and `<= 2 ν⁻¹ R` (total `X¹`), the
`X⁻¹` distance of two mild images is bounded by

`12 * sqrt ν⁻¹ * R * sqrt (∫₀ᵗ X⁻¹(u − v) · X¹(u − v))`.

Honest status: this is a quadratic/Hölder-½ modulus with a ball-radius factor,
NOT a linear Banach contraction constant; the linear-constant obligation of the
module header was subsequently closed at factor `3/4` by
`ContinuousLeiLinMildFixedPoint.mildLift_contraction` (downstream of this
modulus — it consumes the slot budgets assembled here), and completeness of
the ball subtype is the instance
`ContinuousLeiLinLinkedComplete.linkedAdmissibleBoxComplete`.  The
attained constant is `12 sqrt ν⁻¹ R` against the mixed `X⁻¹·X¹` feed of the
difference slot. -/
theorem ball_modulus_main
    (ν : ℝ) (hν : 0 < ν) (a : ES -> ComplexSpace)
    (u v : ℝ -> ES -> ComplexSpace) (R t : ℝ) (hR : 0 <= R)
    (hpol : ∀ i : Fin 3, ∀ ξ : ES, ∀ s ∈ Icc (0 : ℝ) t,
        continuousNavierSource u u s ξ i - continuousNavierSource v v s ξ i =
          continuousNavierSource (u - v) u s ξ i +
            continuousNavierSource v (u - v) s ξ i)
    (huv : ∀ i : Fin 3, ∀ ξ : ES, Integrable (fun s : ℝ =>
        heatMode ν (t - s) (fun ζ : ES => continuousNavierSource u u s ζ i) ξ)
        (volume.restrict (Icc (0 : ℝ) t)))
    (hvv : ∀ i : Fin 3, ∀ ξ : ES, Integrable (fun s : ℝ =>
        heatMode ν (t - s) (fun ζ : ES => continuousNavierSource v v s ζ i) ξ)
        (volume.restrict (Icc (0 : ℝ) t)))
    (hwu : ∀ i : Fin 3, ∀ ξ : ES, Integrable (fun s : ℝ =>
        heatMode ν (t - s) (fun ζ : ES =>
          continuousNavierSource (u - v) u s ζ i) ξ)
        (volume.restrict (Icc (0 : ℝ) t)))
    (hvw : ∀ i : Fin 3, ∀ ξ : ES, Integrable (fun s : ℝ =>
        heatMode ν (t - s) (fun ζ : ES =>
          continuousNavierSource v (u - v) s ζ i) ξ)
        (volume.restrict (Icc (0 : ℝ) t)))
    (hDwu : ∀ i : Fin 3, Integrable (fun ξ : ES =>
        ‖ξ‖⁻¹ * ‖continuousDuhamel ν (u - v) u t ξ i‖))
    (hDvw : ∀ i : Fin 3, Integrable (fun ξ : ES =>
        ‖ξ‖⁻¹ * ‖continuousDuhamel ν v (u - v) t ξ i‖))
    (hmw : ∀ r j, AEStronglyMeasurable (fun η : ES => (u - v) r η j))
    (hmw0 : ∀ r j, Integrable (fun η : ES => ‖(u - v) r η j‖))
    (hmu : ∀ r j, AEStronglyMeasurable (fun η : ES => u r η j))
    (hmu0 : ∀ r j, Integrable (fun η : ES => ‖u r η j‖))
    (hmv : ∀ r j, AEStronglyMeasurable (fun η : ES => v r η j))
    (hmv0 : ∀ r j, Integrable (fun η : ES => ‖v r η j‖))
    (hw2 : Integrable (fun s : ℝ => coordinateX0Mass ((u - v) s) ^ 2)
        (volume.restrict (Icc (0 : ℝ) t)))
    (hu2 : Integrable (fun s : ℝ => coordinateX0Mass (u s) ^ 2)
        (volume.restrict (Icc (0 : ℝ) t)))
    (hv2 : Integrable (fun s : ℝ => coordinateX0Mass (v s) ^ 2)
        (volume.restrict (Icc (0 : ℝ) t)))
    (hbWU : ∀ i : Fin 3, Integrable (fun p : ES × ℝ =>
        (‖p.1‖⁻¹ : ℝ) • heatMode ν (t - p.2)
          (fun ζ : ES => continuousNavierSource (u - v) u p.2 ζ i) p.1)
        (volume.prod (volume.restrict (Icc (0 : ℝ) t))))
    (hfWU : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (heatMode ν (t - s)
          (fun ζ : ES => continuousNavierSource (u - v) u s ζ i)))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hgWU : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (fun ζ : ES => continuousNavierSource (u - v) u s ζ i))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hb0WU : ∀ s ∈ Icc (0 : ℝ) t, ∀ i : Fin 3,
        Integrable (fun ξ : ES =>
          ‖ξ‖⁻¹ * ‖continuousNavierSource (u - v) u s ξ i‖))
    (hs1WU : ∀ s ∈ Icc (0 : ℝ) t, Integrable (fun ξ : ES => ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource (u - v) u s ξ)))
    (hiWU : Integrable (fun s : ℝ => ∫ ξ : ES, ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource (u - v) u s ξ))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hprodWU : IntegrableOn (fun r =>
        coordinateX0Mass ((u - v) r) * coordinateX0Mass (u r)) (Icc (0 : ℝ) t))
    (hbVW : ∀ i : Fin 3, Integrable (fun p : ES × ℝ =>
        (‖p.1‖⁻¹ : ℝ) • heatMode ν (t - p.2)
          (fun ζ : ES => continuousNavierSource v (u - v) p.2 ζ i) p.1)
        (volume.prod (volume.restrict (Icc (0 : ℝ) t))))
    (hfVW : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (heatMode ν (t - s)
          (fun ζ : ES => continuousNavierSource v (u - v) s ζ i)))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hgVW : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (fun ζ : ES => continuousNavierSource v (u - v) s ζ i))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hb0VW : ∀ s ∈ Icc (0 : ℝ) t, ∀ i : Fin 3,
        Integrable (fun ξ : ES =>
          ‖ξ‖⁻¹ * ‖continuousNavierSource v (u - v) s ξ i‖))
    (hs1VW : ∀ s ∈ Icc (0 : ℝ) t, Integrable (fun ξ : ES => ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource v (u - v) s ξ)))
    (hiVW : Integrable (fun s : ℝ => ∫ ξ : ES, ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource v (u - v) s ξ))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hprodVW : IntegrableOn (fun r =>
        coordinateX0Mass (v r) * coordinateX0Mass ((u - v) r)) (Icc (0 : ℝ) t))
    (wXm1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖(u - v) r η j‖))
    (wX1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖(u - v) r η j‖))
    (hmixedW : Integrable (fun s : ℝ =>
        coordinateXm1Mass ((u - v) s) * coordinateX1Mass ((u - v) s))
        (volume.restrict (Icc (0 : ℝ) t)))
    (uXm1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖u r η j‖))
    (uX1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖u r η j‖))
    (hmixedU : Integrable (fun s : ℝ =>
        coordinateXm1Mass (u s) * coordinateX1Mass (u s))
        (volume.restrict (Icc (0 : ℝ) t)))
    (vXm1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖v r η j‖))
    (vX1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖v r η j‖))
    (hmixedV : Integrable (fun s : ℝ =>
        coordinateXm1Mass (v s) * coordinateX1Mass (v s))
        (volume.restrict (Icc (0 : ℝ) t)))
    (huXm1 : ∀ s ∈ Icc (0 : ℝ) t, coordinateXm1Mass (u s) <= 2 * R)
    (huX1int : Integrable (fun s : ℝ => coordinateX1Mass (u s))
        (volume.restrict (Icc (0 : ℝ) t)))
    (huX1 : ∫ s in Icc (0 : ℝ) t, coordinateX1Mass (u s) <= 2 * ν⁻¹ * R)
    (hvXm1 : ∀ s ∈ Icc (0 : ℝ) t, coordinateXm1Mass (v s) <= 2 * R)
    (hvX1int : Integrable (fun s : ℝ => coordinateX1Mass (v s))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hvX1 : ∫ s in Icc (0 : ℝ) t, coordinateX1Mass (v s) <= 2 * ν⁻¹ * R) :
    coordinateXm1Mass (fun ξ : ES =>
        continuousMildImage ν hν a u t ξ - continuousMildImage ν hν a v t ξ) <=
      12 * Real.sqrt ν⁻¹ * R *
        Real.sqrt (∫ s in Icc (0 : ℝ) t,
          coordinateXm1Mass ((u - v) s) * coordinateX1Mass ((u - v) s)) := by
  let hDwuP := ball_modulus_duhamel_w ν t hν u v hbWU hfWU hgWU hb0WU hs1WU hiWU
    hmw hmu hmw0 hmu0 hprodWU hw2 hu2
  let hDvwP := ball_modulus_duhamel_v ν t hν u v hbVW hfVW hgVW hb0VW hs1VW hiVW
    hmv hmw hmv0 hmw0 hprodVW hv2 hw2
  let hsqrt := ball_modulus_sqrt_bounds ν hν u v R t hR wXm1 wX1 hmixedW uXm1 uX1
    hmixedU vXm1 vX1 hmixedV huXm1 huX1int huX1 hvXm1 hvX1int hvX1 (Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateXm1Mass ((u - v) s) * coordinateX1Mass ((u - v) s))) (2 * R * Real.sqrt ν⁻¹) rfl rfl
  let hbb := ball_modulus_b_bounds ν t u v (Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateXm1Mass ((u - v) s) * coordinateX1Mass ((u - v) s))) (2 * R * Real.sqrt ν⁻¹)
    hsqrt.1 hsqrt.2.1 hsqrt.2.2 hDwuP hDvwP
  let hsum := ball_modulus_sum ν R t u v (Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateXm1Mass ((u - v) s) * coordinateX1Mass ((u - v) s))) (2 * R * Real.sqrt ν⁻¹) rfl rfl
  exact (continuousMildImage_sub_coordinateXm1Mass_le ν hν a u v t hpol huv hvv hwu hvw
    hDwu hDvw).trans ((add_le_add hbb.1 hbb.2).trans hsum.le)

