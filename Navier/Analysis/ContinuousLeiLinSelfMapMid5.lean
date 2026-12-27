import Navier.Analysis.ContinuousLeiLinSpace
import Navier.Analysis.ContinuousLeiLinTimeDuhamel
import Navier.Analysis.ContinuousLeiLinDissipation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Navier.Analysis.ContinuousLeiLinSelfMapMid4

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
/-- Mixed-slot Duhamel `X⁻¹` budget: for two (not necessarily equal) feed
slots `a`, `b`, the coordinate `X⁻¹` mass of the Duhamel integral is bounded
by `3` times the time-integrated product of the two coordinate `X⁰` masses.
This is the polarization-side companion of
`coordinateXm1Mass_continuousDuhamel_self_le_integral_product`: the heat-Fubini
stage `normXm1_continuousDuhamel_le` feeds the coordinate/Euclidean comparison,
and the genuine mixed bilinear feed
`integral_normXm1_continuousNavierSource_le` closes with the `X⁰ × X⁰` product. -/
theorem coordinateXm1Mass_continuousDuhamel_le_integral_X0_product
    (a b : ℝ → ES → ComplexSpace) (ν t : ℝ) (hν : 0 < ν)
    (hb : ∀ i : Fin 3, Integrable (fun p : ES × ℝ =>
        (‖p.1‖⁻¹ : ℝ) •
          heatMode ν (t - p.2) (fun ζ : ES => continuousNavierSource a b p.2 ζ i) p.1)
        (volume.prod (volume.restrict (Icc (0 : ℝ) t))))
    (hf : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (heatMode ν (t - s) (fun ζ : ES => continuousNavierSource a b s ζ i)))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hg : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (fun ζ : ES => continuousNavierSource a b s ζ i))
        (volume.restrict (Icc (0 : ℝ) t)))
    (hb0 : ∀ s ∈ Icc (0 : ℝ) t, ∀ i : Fin 3,
        Integrable (fun ξ : ES => ‖ξ‖⁻¹ * ‖continuousNavierSource a b s ξ i‖))
    (hs1 : ∀ s ∈ Icc (0 : ℝ) t,
        Integrable (fun ξ : ES => ‖ξ‖⁻¹ *
          complexEuclideanNorm (continuousNavierSource a b s ξ)))
    (hi : Integrable (fun s : ℝ =>
        ∫ ξ : ES, ‖ξ‖⁻¹ * complexEuclideanNorm (continuousNavierSource a b s ξ))
        (volume.restrict (Icc (0 : ℝ) t)))
    (ha : ∀ r j, AEStronglyMeasurable (fun η : ES => a r η j))
    (hbs : ∀ r i, AEStronglyMeasurable (fun η : ES => b r η i))
    (ha0 : ∀ r j, Integrable (fun η : ES => ‖a r η j‖))
    (hb00 : ∀ r i, Integrable (fun η : ES => ‖b r η i‖))
    (hprod : IntegrableOn (fun r =>
        coordinateX0Mass (a r) * coordinateX0Mass (b r)) (Icc (0 : ℝ) t)) :
    coordinateXm1Mass (continuousDuhamel ν a b t) ≤
      3 * ∫ s in Icc (0 : ℝ) t,
        coordinateX0Mass (a s) * coordinateX0Mass (b s) := by
  have hmT : MeasurableSet (Icc (0 : ℝ) t) := isClosed_Icc.measurableSet
  unfold coordinateXm1Mass
  refine (Finset.sum_le_sum
    (f := fun i : Fin 3 => normXm1 (fun ξ : ES => continuousDuhamel ν a b t ξ i))
    (g := fun _ : Fin 3 =>
      ∫ s in Icc (0 : ℝ) t, coordinateX0Mass (a s) * coordinateX0Mass (b s)) ?_).trans_eq ?_
  · intro i _
    refine le_trans (normXm1_continuousDuhamel_le a b ν t i hν (hb i) (hf i) (hg i)
      (fun s hs => hb0 s hs i)) ?_
    refine le_trans (integral_mono_ae (hg i) hi ?_) ?_
    · filter_upwards [ae_restrict_mem hmT] with s hs
      refine le_of_eq (rfl : normXm1 (fun ξ : ES =>
          continuousNavierSource a b s ξ i) =
          ∫ ξ : ES, ‖ξ‖⁻¹ * ‖continuousNavierSource a b s ξ i‖) |>.trans ?_
      refine integral_mono (hb0 s hs i) (hs1 s hs) (fun ξ =>
        mul_le_mul_of_nonneg_left
          (norm_coord_le_complexEuclideanNorm (continuousNavierSource a b s ξ) i)
          (inv_nonneg.mpr (norm_nonneg ξ)))
    · exact integral_normXm1_continuousNavierSource_le a b (Icc (0 : ℝ) t)
        ha hbs ha0 hb00 hmT hi hprod
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (↑(3 : ℕ) : ℝ) = 3 from rfl]

/-- `normXm1` is subadditive for pointwise sums, using explicit weighted
integrability of both summands. -/
private theorem normXm1_scalar_add_le (a b : ES → ℂ)
    (ha : Integrable (fun ξ : ES => ‖ξ‖⁻¹ * ‖a ξ‖))
    (hb : Integrable (fun ξ : ES => ‖ξ‖⁻¹ * ‖b ξ‖)) :
    normXm1 (fun ξ : ES => a ξ + b ξ) ≤ normXm1 a + normXm1 b := by
  have hnonneg : 0 ≤ᵐ[volume] fun ξ : ES => ‖ξ‖⁻¹ * ‖a ξ + b ξ‖ :=
    ae_of_all volume (fun ξ =>
      mul_nonneg (inv_nonneg.mpr (norm_nonneg ξ)) (norm_nonneg _))
  have hkey : (fun ξ : ES => ‖ξ‖⁻¹ * ‖a ξ + b ξ‖) ≤ᵐ[volume]
      fun ξ : ES => ‖ξ‖⁻¹ * (‖a ξ‖ + ‖b ξ‖) :=
    ae_of_all volume (fun ξ =>
      mul_le_mul_of_nonneg_left (norm_add_le (a ξ) (b ξ))
        (inv_nonneg.mpr (norm_nonneg ξ)))
  have hg : Integrable (fun ξ : ES => ‖ξ‖⁻¹ * (‖a ξ‖ + ‖b ξ‖)) :=
    Integrable.congr (ha.add hb)
      (ae_of_all volume (fun ξ : ES => (mul_add _ _ _).symm))
  have h1 : (∫ ξ : ES, ‖ξ‖⁻¹ * ‖a ξ + b ξ‖) ≤
      ∫ ξ : ES, ‖ξ‖⁻¹ * (‖a ξ‖ + ‖b ξ‖) :=
    integral_mono_of_nonneg (μ := volume) hnonneg hg hkey
  have h2 : ∫ ξ : ES, ‖ξ‖⁻¹ * (‖a ξ‖ + ‖b ξ‖) ≤ normXm1 a + normXm1 b := by
    refine le_of_eq ?_
    show (∫ ξ : ES, ‖ξ‖⁻¹ * (‖a ξ‖ + ‖b ξ‖)) =
      (∫ ξ : ES, ‖ξ‖⁻¹ * ‖a ξ‖) + ∫ ξ : ES, ‖ξ‖⁻¹ * ‖b ξ‖
    rw [integral_congr_ae (μ := volume)
      (ae_of_all volume (fun ξ : ES => mul_add _ _ _))]
    exact integral_add ha hb
  exact le_trans (le_of_eq (rfl : normXm1 (fun ξ : ES => a ξ + b ξ) =
      ∫ ξ : ES, ‖ξ‖⁻¹ * ‖a ξ + b ξ‖) |>.trans h1) h2

/-- The mild-image difference budget: the shared free heat evolution cancels,
and the Duhamel difference splits by polarization into the two mixed slots.
`coordinateXm1Mass (mild u t − mild v t)` is bounded by the sum of the two
mixed Duhamel `X⁻¹` masses; the numerical budget
`coordinateXm1Mass_continuousDuhamel_le_integral_X0_product` closes each side
with the `X⁰ × X⁰` product feed. -/
theorem continuousMildImage_sub_coordinateXm1Mass_le
    (ν : ℝ) (hν : 0 < ν) (a : ES → ComplexSpace)
    (u v : ℝ → ES → ComplexSpace) (t : ℝ)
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
        heatMode ν (t - s) (fun ζ : ES => continuousNavierSource (u - v) u s ζ i) ξ)
        (volume.restrict (Icc (0 : ℝ) t)))
    (hvw : ∀ i : Fin 3, ∀ ξ : ES, Integrable (fun s : ℝ =>
        heatMode ν (t - s) (fun ζ : ES => continuousNavierSource v (u - v) s ζ i) ξ)
        (volume.restrict (Icc (0 : ℝ) t)))
    (hDwu : ∀ i : Fin 3, Integrable (fun ξ : ES =>
        ‖ξ‖⁻¹ * ‖continuousDuhamel ν (u - v) u t ξ i‖))
    (hDvw : ∀ i : Fin 3, Integrable (fun ξ : ES =>
        ‖ξ‖⁻¹ * ‖continuousDuhamel ν v (u - v) t ξ i‖)) :
    coordinateXm1Mass (fun ξ : ES =>
        continuousMildImage ν hν a u t ξ - continuousMildImage ν hν a v t ξ) ≤
      coordinateXm1Mass (continuousDuhamel ν (u - v) u t) +
        coordinateXm1Mass (continuousDuhamel ν v (u - v) t) := by
  have hfe (i : Fin 3) (ξ : ES) :
      (fun ξ : ES => continuousMildImage ν hν a u t ξ i -
        continuousMildImage ν hν a v t ξ i) ξ =
      (fun ξ : ES => continuousDuhamel ν (u - v) u t ξ i +
        continuousDuhamel ν v (u - v) t ξ i) ξ := by
    show continuousMildImage ν hν a u t ξ i - continuousMildImage ν hν a v t ξ i = _
    rw [continuousMildImage_coord_apply, continuousMildImage_coord_apply]
    rw [add_sub_add_left_eq_sub]
    exact continuousDuhamel_self_sub_self ν u v t ξ i (fun s hs => hpol i ξ s hs)
      (huv i ξ) (hvv i ξ) (hwu i ξ) (hvw i ξ)
  unfold coordinateXm1Mass
  refine (Finset.sum_le_sum
    (f := fun i : Fin 3 => normXm1 (fun ξ : ES =>
        continuousMildImage ν hν a u t ξ i - continuousMildImage ν hν a v t ξ i))
    (g := fun i : Fin 3 => normXm1 (fun ξ : ES =>
        continuousDuhamel ν (u - v) u t ξ i) + normXm1 (fun ξ : ES =>
        continuousDuhamel ν v (u - v) t ξ i)) ?_).trans ?_
  · intro i _
    refine (le_of_eq (congrArg normXm1 (funext (hfe i)))).trans ?_
    exact normXm1_scalar_add_le (fun ξ : ES => continuousDuhamel ν (u - v) u t ξ i)
      (fun ξ : ES => continuousDuhamel ν v (u - v) t ξ i) (hDwu i) (hDvw i)
  · rw [Finset.sum_add_distrib]

/-!
## Chunk H: the square-root (Cauchy--Schwarz) ball modulus

The difference feed `∫ X⁰(w) X⁰(u)` closes by real Cauchy--Schwarz in the
square-root form `sqrt(∫ X⁰(w)²) sqrt(∫ X⁰(u)²)`; the fixed-time CS bridge
`X⁰² ≤ X⁻¹ · X¹` then promotes both factors to `sqrt(∫ Xm1 · X1)`, and the
ball budgets at `R ≤ ν/16` give `sqrt(∫ Xm1(u) X1(u)) ≤ 2 sqrt(ν⁻¹) R`.
The mild image difference therefore obeys a modulus that vanishes with the
distance quantity — the attained form of the contraction obligation, which is
quadratic (Hölder one-half), not linear.
-/

/-- Real Cauchy--Schwarz in square-root form for pointwise products of
nonnegative functions: from `0 <= (sqrt(B) f - sqrt(A) g)^2` at the optimal
scale; the zero-mass cases use `integral_eq_zero_of_ae`. -/
theorem integral_mul_le_sqrt_mul_sqrt (μ : Measure ℝ) (f g : ℝ → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ) :
    ∫ x, f x * g x ∂μ ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hscaled (c d : ℝ) :
      (∫ x : ℝ, c • f x ^ 2 + d • g x ^ 2 ∂μ) =
        c • (∫ x, f x ^ 2 ∂μ) + d • (∫ x, g x ^ 2 ∂μ) :=
    (integral_add (Integrable.smul c hf2) (Integrable.smul d hg2)).trans
      (congrArg₂ (fun x y : ℝ => x + y)
        (integral_smul (μ := μ) (c := c) (f := fun x : ℝ => f x ^ 2))
        (integral_smul (μ := μ) (c := d) (f := fun x : ℝ => g x ^ 2)))
  set A := ∫ x, f x ^ 2 ∂μ with hAd
  set B := ∫ x, g x ^ 2 ∂μ with hBd
  have hA : 0 ≤ A := integral_nonneg (fun x => sq_nonneg _)
  have hB : 0 ≤ B := integral_nonneg (fun x => sq_nonneg _)
  by_cases hA0 : A = 0
  · have hsqae : (fun x : ℝ => f x ^ 2) =ᵐ[μ] fun _ => (0 : ℝ) :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all μ fun x => sq_nonneg _) hf2).mp hA0
    have hL : ∫ x, f x * g x ∂μ = 0 :=
      integral_eq_zero_of_ae (μ := μ) (by
        filter_upwards [hsqae] with x hx
        have hx' : f x = 0 := by nlinarith
        rw [hx']
        simp)
    rw [hL]
    positivity
  by_cases hB0 : B = 0
  · have hsqae : (fun x : ℝ => g x ^ 2) =ᵐ[μ] fun _ => (0 : ℝ) :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all μ fun x => sq_nonneg _) hg2).mp hB0
    have hL : ∫ x, f x * g x ∂μ = 0 :=
      integral_eq_zero_of_ae (μ := μ) (by
        filter_upwards [hsqae] with x hx
        have hx' : g x = 0 := by nlinarith
        rw [hx']
        simp)
    rw [hL]
    positivity
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    set s := Real.sqrt (Real.sqrt (B / A)) with hs
    have hs0 : 0 < s :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hBpos hApos))
    have hI : Integrable (fun x : ℝ =>
        (s ^ 2 / 2) • f x ^ 2 + (1 / (2 * s ^ 2)) • g x ^ 2) μ :=
      (Integrable.smul (s ^ 2 / 2) hf2).add (Integrable.smul (1 / (2 * s ^ 2)) hg2)
    have hpoint (x : ℝ) : f x * g x ≤ (s ^ 2 / 2) • f x ^ 2 + (1 / (2 * s ^ 2)) • g x ^ 2 := by
      have hs2 : s ≠ 0 := hs0.ne'
      have key : (s * f x - g x / s) ^ 2 =
          s ^ 2 * f x ^ 2 - 2 * (f x * g x) + g x ^ 2 / s ^ 2 := by
        field_simp [hs2]
        ring
      have hsq : 0 ≤ s ^ 2 * f x ^ 2 - 2 * (f x * g x) + g x ^ 2 / s ^ 2 := by
        rw [← key]; exact sq_nonneg _
      have hlt : f x * g x ≤ (s ^ 2 / 2) * f x ^ 2 + (1 / (2 * s ^ 2)) * g x ^ 2 := by
        have hdiv : g x ^ 2 / s ^ 2 = (1 / s ^ 2) * g x ^ 2 := by
          field_simp [hs2]
        have h2 : 2 * (f x * g x) ≤ s ^ 2 * f x ^ 2 + (1 / s ^ 2) * g x ^ 2 := by
          linarith
        have hhalf : f x * g x ≤ (s ^ 2 / 2) * f x ^ 2 +
            (1 / s ^ 2) * g x ^ 2 / 2 := by linarith
        have hfinv : (1 / s ^ 2) * g x ^ 2 / 2 = (1 / (2 * s ^ 2)) * g x ^ 2 := by
          field_simp [hs2]
        linarith
      simp only [smul_eq_mul]
      exact hlt
    have hstep : ∫ x, f x * g x ∂μ ≤
        (s ^ 2 / 2) • ∫ x, f x ^ 2 ∂μ + (1 / (2 * s ^ 2)) • ∫ x, g x ^ 2 ∂μ := by
      refine le_trans (integral_mono_of_nonneg ?_ hI ?_) ?_
      · filter_upwards with x
        exact mul_nonneg (hf0 x) (hg0 x)
      · filter_upwards with x
        exact hpoint x
      · exact (hscaled (s ^ 2 / 2) (1 / (2 * s ^ 2))).le
    have hs2e : s ^ 2 = Real.sqrt (B / A) := by
      rw [hs, Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mpr (div_pos hBpos hApos)))]
    have halg : (s ^ 2 / 2) • A + (1 / (2 * s ^ 2)) • B =
        Real.sqrt A * Real.sqrt B := by
      simp only [smul_eq_mul]
      rw [hs2e]
      have hne : 2 * Real.sqrt A * Real.sqrt B ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hApos).ne')
          (Real.sqrt_pos.mpr hBpos).ne'
      rw [Real.sqrt_div hBpos.le A]
      refine ((mul_left_inj' hne).mp ?_)
      ring_nf
      field_simp [hApos.ne', hBpos.ne', (Real.sqrt_pos.mpr hApos).ne',
        (Real.sqrt_pos.mpr hBpos).ne']
      rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
      ring
    exact le_trans hstep (le_of_eq halg)
