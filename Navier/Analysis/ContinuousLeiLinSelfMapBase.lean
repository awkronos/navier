import Navier.Analysis.ContinuousLeiLinSpace
import Navier.Analysis.ContinuousLeiLinTimeDuhamel
import Navier.Analysis.ContinuousLeiLinDissipation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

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
-/
/-!
## Subadditivity of the coordinate masses

In the current Bochner convention the integral of a non-integrable function is
`0`, so subadditivity needs no measurability bookkeeping: a non-integrable sum
only strengthens the inequality.
-/

/-- The homogeneous `X⁻¹` mass is subadditive. -/
theorem normXm1_add_le (f g : ES -> ℂ)
    (hf : Integrable (fun ξ : ES => ‖ξ‖⁻¹ * ‖f ξ‖))
    (hg : Integrable (fun ξ : ES => ‖ξ‖⁻¹ * ‖g ξ‖)) :
    normXm1 (fun ξ : ES => f ξ + g ξ) ≤ normXm1 f + normXm1 g := by
  unfold normXm1
  have hw (ξ : ES) : 0 ≤ ‖ξ‖⁻¹ := inv_nonneg.mpr (norm_nonneg ξ)
  have hsum : Integrable (fun ξ : ES => ‖ξ‖⁻¹ * ‖f ξ‖ + ‖ξ‖⁻¹ * ‖g ξ‖) :=
    hf.add hg
  by_cases hL : Integrable (fun ξ : ES => ‖ξ‖⁻¹ * ‖(fun x : ES => f x + g x) ξ‖)
  · refine le_trans (integral_mono hL hsum ?_) ((integral_add hf hg).le)
    intro ξ
    calc
      ‖ξ‖⁻¹ * ‖(fun x : ES => f x + g x) ξ‖
          ≤ ‖ξ‖⁻¹ * (‖f ξ‖ + ‖g ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le (f ξ) (g ξ)) (hw ξ)
      _ = ‖ξ‖⁻¹ * ‖f ξ‖ + ‖ξ‖⁻¹ * ‖g ξ‖ := by rw [mul_add]
  · rw [integral_undef hL]
    refine add_nonneg ?_ ?_
    · exact integral_nonneg fun ξ => mul_nonneg (hw ξ) (norm_nonneg _)
    · exact integral_nonneg fun ξ => mul_nonneg (hw ξ) (norm_nonneg _)

/-- The homogeneous `X¹` mass is subadditive. -/
theorem normX1_add_le (f g : ES -> ℂ)
    (hf : Integrable (fun ξ : ES => ‖ξ‖ * ‖f ξ‖))
    (hg : Integrable (fun ξ : ES => ‖ξ‖ * ‖g ξ‖)) :
    normX1 (fun ξ : ES => f ξ + g ξ) ≤ normX1 f + normX1 g := by
  unfold normX1
  have hw (ξ : ES) : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  have hsum : Integrable (fun ξ : ES => ‖ξ‖ * ‖f ξ‖ + ‖ξ‖ * ‖g ξ‖) :=
    hf.add hg
  by_cases hL : Integrable (fun ξ : ES => ‖ξ‖ * ‖(fun x : ES => f x + g x) ξ‖)
  · refine le_trans (integral_mono hL hsum ?_) ((integral_add hf hg).le)
    intro ξ
    calc
      ‖ξ‖ * ‖(fun x : ES => f x + g x) ξ‖
          ≤ ‖ξ‖ * (‖f ξ‖ + ‖g ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le (f ξ) (g ξ)) (hw ξ)
      _ = ‖ξ‖ * ‖f ξ‖ + ‖ξ‖ * ‖g ξ‖ := by rw [mul_add]
  · rw [integral_undef hL]
    refine add_nonneg ?_ ?_
    · exact integral_nonneg fun ξ => mul_nonneg (hw ξ) (norm_nonneg _)
    · exact integral_nonneg fun ξ => mul_nonneg (hw ξ) (norm_nonneg _)

/-- Coordinate aggregation of `X⁻¹` subadditivity. -/
theorem coordinateXm1Mass_add_le (u v : ES -> ComplexSpace)
    (hu : ∀ i : Fin 3, Integrable (fun ξ : ES => ‖ξ‖⁻¹ * ‖u ξ i‖))
    (hv : ∀ i : Fin 3, Integrable (fun ξ : ES => ‖ξ‖⁻¹ * ‖v ξ i‖)) :
    coordinateXm1Mass (fun ξ : ES => u ξ + v ξ) ≤
      coordinateXm1Mass u + coordinateXm1Mass v := by
  unfold coordinateXm1Mass
  refine (Finset.sum_le_sum
    (f := fun i : Fin 3 => normXm1 (fun ξ : ES => u ξ i + v ξ i))
    (g := fun i : Fin 3 =>
      normXm1 (fun ξ : ES => u ξ i) + normXm1 (fun ξ : ES => v ξ i)) ?_).trans ?_
  · intro i _
    exact normXm1_add_le (fun ξ : ES => u ξ i) (fun ξ : ES => v ξ i) (hu i) (hv i)
  · rw [Finset.sum_add_distrib]

/-- Coordinate aggregation of `X¹` subadditivity. -/
theorem coordinateX1Mass_add_le (u v : ES -> ComplexSpace)
    (hu : ∀ i : Fin 3, Integrable (fun ξ : ES => ‖ξ‖ * ‖u ξ i‖))
    (hv : ∀ i : Fin 3, Integrable (fun ξ : ES => ‖ξ‖ * ‖v ξ i‖)) :
    coordinateX1Mass (fun ξ : ES => u ξ + v ξ) ≤
      coordinateX1Mass u + coordinateX1Mass v := by
  unfold coordinateX1Mass
  refine (Finset.sum_le_sum
    (f := fun i : Fin 3 => normX1 (fun ξ : ES => u ξ i + v ξ i))
    (g := fun i : Fin 3 =>
      normX1 (fun ξ : ES => u ξ i) + normX1 (fun ξ : ES => v ξ i)) ?_).trans ?_
  · intro i _
    exact normX1_add_le (fun ξ : ES => u ξ i) (fun ξ : ES => v ξ i) (hu i) (hv i)
  · rw [Finset.sum_add_distrib]

/-!
## The mild self-map
-/

/-- The whole-space mild image at time `t`: the free heat term plus the
quadratic Duhamel term driven by the trajectory itself. -/
def continuousMildImage (ν : ℝ) (_hν : 0 < ν) (a : ES -> ComplexSpace)
    (u : ℝ -> ES -> ComplexSpace) (t : ℝ) (ξ : ES) : ComplexSpace :=
  heatVec ν t a ξ + continuousDuhamel ν u u t ξ

theorem continuousMildImage_coord_apply (ν : ℝ) (hν : 0 < ν)
    (a : ES -> ComplexSpace) (u : ℝ -> ES -> ComplexSpace)
    (t : ℝ) (ξ : ES) (i : Fin 3) :
    continuousMildImage ν hν a u t ξ i =
      heatVec ν t a ξ i + continuousDuhamel ν u u t ξ i := rfl

/-- The coordinate `X⁻¹` weight of the free heat term is integrable whenever
the datum's is: the heat multiplier is bounded by `1` for `t >= 0`. -/
theorem heatVecXm1Integrable (a : ES -> ComplexSpace)
    (ha : ∀ i : Fin 3, Integrable (fun ξ : ES => ‖ξ‖⁻¹ * ‖a ξ i‖))
    (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) (i : Fin 3) :
    Integrable (fun ξ : ES => ‖ξ‖⁻¹ * ‖heatVec ν t a ξ i‖) := by
  have hw (ξ : ES) : 0 ≤ ‖ξ‖⁻¹ := inv_nonneg.mpr (norm_nonneg ξ)
  have hexpm : Measurable (fun ξ : ES => Real.exp (-(ν * ‖ξ‖ ^ 2 * t))) := by
    refine Real.measurable_exp.comp ?_
    refine Measurable.neg ?_
    refine Measurable.mul (Measurable.mul ?_ ?_) ?_
    · exact measurable_const
    · have hnorm : Measurable (fun ξ : ES => ‖ξ‖) := continuous_norm.measurable
      exact hnorm.pow_const 2
    · exact measurable_const
  have hexp_aesm :
      AEStronglyMeasurable (fun ξ : ES => Real.exp (-(ν * ‖ξ‖ ^ 2 * t))) :=
    hexpm.aestronglyMeasurable
  have hexp_pos : ∀ ξ : ES, 0 < Real.exp (-(ν * ‖ξ‖ ^ 2 * t)) :=
    fun ξ => Real.exp_pos _
  have hexp_le : ∀ ξ : ES, Real.exp (-(ν * ‖ξ‖ ^ 2 * t)) ≤ 1 := by
    intro ξ
    refine Real.exp_le_one_iff.mpr ?_
    have h1 : 0 ≤ ν * ‖ξ‖ ^ 2 * t := by positivity
    nlinarith
  have hpe (ξ : ES) : ‖ξ‖⁻¹ * ‖heatVec ν t a ξ i‖ =
      Real.exp (-(ν * ‖ξ‖ ^ 2 * t)) * (‖ξ‖⁻¹ * ‖a ξ i‖) := by
    show ‖ξ‖⁻¹ * ‖heatMode ν t (fun ζ : ES => a ζ i) ξ‖ = _
    have h1 : ‖heatMode ν t (fun ζ : ES => a ζ i) ξ‖ =
        Real.exp (-(ν * ‖ξ‖ ^ 2 * t)) * ‖a ξ i‖ := by
      rw [heatMode]
      show ‖((Real.exp (-(ν * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) * (fun ζ : ES => a ζ i) ξ‖ = _
      rw [Complex.norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hexp_pos ξ).le]
    rw [h1]
    ring
  have hR : Integrable (fun ξ : ES =>
      Real.exp (-(ν * ‖ξ‖ ^ 2 * t)) * (‖ξ‖⁻¹ * ‖a ξ i‖)) := by
    refine ⟨hexp_aesm.mul (ha i).aestronglyMeasurable,
      HasFiniteIntegral.mono (ha i).hasFiniteIntegral
        (Eventually.of_forall fun ξ => ?_)⟩
    have hn : 0 ≤ ‖ξ‖⁻¹ * ‖a ξ i‖ := mul_nonneg (hw ξ) (norm_nonneg _)
    have hn2 : 0 ≤ Real.exp (-(ν * ‖ξ‖ ^ 2 * t)) := (hexp_pos ξ).le
    rw [Real.norm_of_nonneg (mul_nonneg hn2 hn), Real.norm_of_nonneg hn]
    nlinarith [hexp_le ξ]
  exact hR.congr (Eventually.of_forall fun ξ => (hpe ξ).symm)


/-!
## The `X⁻¹` self-map budget
-/

/-- Coordinate aggregation of the chunk-4 per-coordinate mild feed: the
coordinate `X⁻¹` mass of the quadratic Duhamel term at time `t` is bounded by
`3` times the time integral of the interpolated mass product, the exact
continuous analogue of the lattice fixed-point input
`(3 * ν⁻¹) * (2 * ‖a‖)²` after the gap budget is applied. -/
theorem coordinateXm1Mass_continuousDuhamel_self_le_integral_product
    (u : ℝ → ES → ComplexSpace) (ν t : ℝ) (hν : 0 < ν)
    (hb : ∀ i : Fin 3, Integrable (fun p : ES × ℝ =>
        (‖p.1‖⁻¹ : ℝ) •
          heatMode ν (t - p.2) (fun ζ : ES => continuousNavierSource u u p.2 ζ i) p.1)
        (volume.prod (volume.restrict (Icc (0 : ℝ) t))))
    (hf : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (heatMode ν (t - s) (fun ζ : ES => continuousNavierSource u u s ζ i)))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hg : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (fun ζ : ES => continuousNavierSource u u s ζ i))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hb0 : ∀ s ∈ Icc (0 : ℝ) t, ∀ i : Fin 3,
        Integrable (fun ξ : ES => ‖ξ‖⁻¹ * ‖continuousNavierSource u u s ξ i‖))
    (hs1 : ∀ s ∈ Icc (0 : ℝ) t,
        Integrable (fun ξ : ES => ‖ξ‖⁻¹ *
          complexEuclideanNorm (continuousNavierSource u u s ξ)))
    (hi : Integrable (fun s : ℝ =>
        ∫ ξ : ES, ‖ξ‖⁻¹ * complexEuclideanNorm (continuousNavierSource u u s ξ))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hu : ∀ r j, AEStronglyMeasurable (fun η : ES => u r η j))
    (hu0 : ∀ r j, Integrable (fun η : ES => ‖u r η j‖))
    (hum1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖u r η j‖))
    (hu1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖u r η j‖))
    (h0sq : IntegrableOn (fun r => coordinateX0Mass (u r) ^ 2) (Icc (0 : ℝ) t))
    (hmixed : IntegrableOn (fun r =>
        coordinateXm1Mass (u r) * coordinateX1Mass (u r)) (Icc (0 : ℝ) t)) :
    coordinateXm1Mass (continuousDuhamel ν u u t) ≤
      3 * ∫ s in Icc (0 : ℝ) t,
        coordinateXm1Mass (u s) * coordinateX1Mass (u s) := by
  unfold coordinateXm1Mass
  refine (Finset.sum_le_sum
    (f := fun i : Fin 3 => normXm1 (fun ξ : ES => continuousDuhamel ν u u t ξ i))
    (g := fun _ : Fin 3 =>
      ∫ s in Icc (0 : ℝ) t, coordinateXm1Mass (u s) * coordinateX1Mass (u s)) ?_).trans_eq ?_
  · intro i _
    exact normXm1_continuousDuhamel_self_le_coordinateXm1X1 u ν t i hν (hb i) (hf i) (hg i)
      (fun s hs => hb0 s hs i) hs1 hi hu hu0 hum1 hu1 h0sq hmixed
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (↑(3 : ℕ) : ℝ) = 3 from rfl]
    delta coordinateXm1Mass
    rfl

