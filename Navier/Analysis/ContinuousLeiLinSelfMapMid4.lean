import Navier.Analysis.ContinuousLeiLinSpace
import Navier.Analysis.ContinuousLeiLinTimeDuhamel
import Navier.Analysis.ContinuousLeiLinDissipation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Navier.Analysis.ContinuousLeiLinSelfMapMid3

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
/-- Ball-closure arithmetic at `R ≤ ν/16`: given the per-time `Xm1` budget
(`B2`) and the spacetime `X¹` budget (`D3`) for the mild image, and ball
membership of the trial trajectory `u`, the image lands in the `(7/4)R`
`Xm1`-ball and the `(7/4)ν⁻¹R` spacetime-`X¹`-ball. The threshold `ν/16`
enters only through `ν⁻¹ * R ≤ 1/16`, and the attained constants are exactly
`7/4` times the radius in each norm. -/
theorem continuousMildImage_self_map_ball
    (ν R T : ℝ) (hν : 0 < ν) (hR : 0 ≤ R) (hT : 0 ≤ T) (hRν : R ≤ ν / 16)
    (a : ES -> ComplexSpace) (u : ℝ -> ES -> ComplexSpace)
    (haR : coordinateXm1Mass a ≤ R)
    (hballXm1 : ∀ t ∈ Icc (0 : ℝ) T, coordinateXm1Mass (u t) ≤ (2 : ℝ) * R)
    (hballX1 : ∫ s in Icc (0 : ℝ) T, coordinateX1Mass (u s) ≤ (2 : ℝ) * ν⁻¹ * R)
    (hX1i : ∀ t ∈ Icc (0 : ℝ) T,
        IntegrableOn (fun s : ℝ => coordinateX1Mass (u s)) (Icc (0 : ℝ) t) volume)
    (hprod : ∀ t ∈ Icc (0 : ℝ) T,
        IntegrableOn (fun s : ℝ =>
          coordinateXm1Mass (u s) * coordinateX1Mass (u s)) (Icc (0 : ℝ) t) volume)
    (hB1 : ∀ t ∈ Icc (0 : ℝ) T,
        coordinateXm1Mass (continuousMildImage ν hν a u t) ≤
          coordinateXm1Mass a + (3 : ℝ) * ∫ s in Icc (0 : ℝ) t,
            coordinateXm1Mass (u s) * coordinateX1Mass (u s))
    (hD3 : ∫ t in Icc (0 : ℝ) T, coordinateX1Mass (continuousMildImage ν hν a u t) ≤
        ν⁻¹ * coordinateXm1Mass a +
          (3 : ℝ) * ν⁻¹ * ∫ s in Icc (0 : ℝ) T,
            coordinateXm1Mass (u s) * coordinateX1Mass (u s)) :
    (∀ t ∈ Icc (0 : ℝ) T,
        coordinateXm1Mass (continuousMildImage ν hν a u t) ≤ (7 / 4 : ℝ) * R) ∧
      ∫ t in Icc (0 : ℝ) T, coordinateX1Mass (continuousMildImage ν hν a u t) ≤
        (7 / 4 : ℝ) * ν⁻¹ * R := by
  have hy : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν.le
  have hsl : ν⁻¹ * R ≤ (1 / 16 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left hRν hy) ?_
    field_simp [hν.ne']
    exact le_rfl
  have hx1n (v : ES -> ComplexSpace) : 0 ≤ coordinateX1Mass v :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ξ =>
      mul_nonneg (norm_nonneg ξ) (norm_nonneg _)
  have hballX1' (t) (ht : t ∈ Icc (0 : ℝ) T) :
      ∫ s in Icc (0 : ℝ) t, coordinateX1Mass (u s) ≤ (2 : ℝ) * ν⁻¹ * R :=
    le_trans (setIntegral_Icc_mono ht.2 (fun s => coordinateX1Mass (u s))
      (fun s => hx1n (u s)) (hX1i t ht) (hX1i T ⟨hT, le_rfl⟩)) hballX1
  have hI1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ∫ s in Icc (0 : ℝ) t,
          coordinateXm1Mass (u s) * coordinateX1Mass (u s) ≤
        (4 : ℝ) * ν⁻¹ * R * R := by
    have hmt : MeasurableSet (Icc (0 : ℝ) t) := isClosed_Icc.measurableSet
    refine le_trans (setIntegral_mono_on (μ := volume)
        (f := fun s => coordinateXm1Mass (u s) * coordinateX1Mass (u s))
        (g := fun s => (2 * R) • coordinateX1Mass (u s))
        (hf := hprod t ht) (hg := (hX1i t ht).smul (2 * R)) hmt ?_) ?_
    · intro s hs
      show coordinateXm1Mass (u s) * coordinateX1Mass (u s) ≤
        (2 * R) • coordinateX1Mass (u s)
      rw [smul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (hballXm1 s ⟨hs.1, le_trans hs.2 ht.2⟩) (hx1n (u s))
    · rw [MeasureTheory.integral_smul (2 * R) (fun s : ℝ => coordinateX1Mass (u s)),
        smul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (hballX1' t ht)
        (by nlinarith : (0 : ℝ) ≤ (2 : ℝ) * R)) (le_of_eq (by ring))
  refine ⟨fun t ht => ?_, ?_⟩
  · refine le_trans (hB1 t ht) ?_
    have h3 : (3 : ℝ) * ∫ s in Icc (0 : ℝ) t,
          coordinateXm1Mass (u s) * coordinateX1Mass (u s) ≤
        (3 : ℝ) * (4 * ν⁻¹ * R * R) :=
      mul_le_mul_of_nonneg_left (hI1 t ht) (by norm_num : (0 : ℝ) ≤ (3 : ℝ))
    have h12 : (12 : ℝ) * R * (ν⁻¹ * R) ≤ (12 : ℝ) * R * (1 / 16) :=
      mul_le_mul_of_nonneg_left hsl (by nlinarith : (0 : ℝ) ≤ (12 : ℝ) * R)
    nlinarith
  · refine le_trans hD3 ?_
    have hI1T : ∫ s in Icc (0 : ℝ) T,
          coordinateXm1Mass (u s) * coordinateX1Mass (u s) ≤
        (4 : ℝ) * ν⁻¹ * R * R := hI1 T ⟨hT, le_rfl⟩
    have h1T : ν⁻¹ * coordinateXm1Mass a ≤ ν⁻¹ * R :=
      mul_le_mul_of_nonneg_left haR hy
    have h3T : (3 : ℝ) * ν⁻¹ * ∫ s in Icc (0 : ℝ) T,
          coordinateXm1Mass (u s) * coordinateX1Mass (u s) ≤
        (3 : ℝ) * ν⁻¹ * (4 * ν⁻¹ * R * R) :=
      mul_le_mul_of_nonneg_left hI1T (by nlinarith : (0 : ℝ) ≤ (3 : ℝ) * ν⁻¹)
    have hsq : (12 : ℝ) * (ν⁻¹ * R) * (ν⁻¹ * R) ≤
        (12 : ℝ) * (ν⁻¹ * R) * (1 / 16) :=
      mul_le_mul_of_nonneg_left hsl (by nlinarith : (0 : ℝ) ≤ (12 : ℝ) * (ν⁻¹ * R))
    nlinarith

/-- The fixed-point-set form: the `(7/4)`-ball sits inside the radius-`2` ball,
so the mild solution map sends the closed `2R` / `2ν⁻¹R` ball to itself. -/
theorem continuousMildImage_self_map_ball_twoR
    (ν R T : ℝ) (hν : 0 < ν) (hR : 0 ≤ R) (hT : 0 ≤ T) (hRν : R ≤ ν / 16)
    (a : ES -> ComplexSpace) (u : ℝ -> ES -> ComplexSpace)
    (haR : coordinateXm1Mass a ≤ R)
    (hballXm1 : ∀ t ∈ Icc (0 : ℝ) T, coordinateXm1Mass (u t) ≤ (2 : ℝ) * R)
    (hballX1 : ∫ s in Icc (0 : ℝ) T, coordinateX1Mass (u s) ≤ (2 : ℝ) * ν⁻¹ * R)
    (hX1i : ∀ t ∈ Icc (0 : ℝ) T,
        IntegrableOn (fun s : ℝ => coordinateX1Mass (u s)) (Icc (0 : ℝ) t) volume)
    (hprod : ∀ t ∈ Icc (0 : ℝ) T,
        IntegrableOn (fun s : ℝ =>
          coordinateXm1Mass (u s) * coordinateX1Mass (u s)) (Icc (0 : ℝ) t) volume)
    (hB1 : ∀ t ∈ Icc (0 : ℝ) T,
        coordinateXm1Mass (continuousMildImage ν hν a u t) ≤
          coordinateXm1Mass a + (3 : ℝ) * ∫ s in Icc (0 : ℝ) t,
            coordinateXm1Mass (u s) * coordinateX1Mass (u s))
    (hD3 : ∫ t in Icc (0 : ℝ) T, coordinateX1Mass (continuousMildImage ν hν a u t) ≤
        ν⁻¹ * coordinateXm1Mass a +
          (3 : ℝ) * ν⁻¹ * ∫ s in Icc (0 : ℝ) T,
            coordinateXm1Mass (u s) * coordinateX1Mass (u s)) :
    (∀ t ∈ Icc (0 : ℝ) T,
        coordinateXm1Mass (continuousMildImage ν hν a u t) ≤ (2 : ℝ) * R) ∧
      ∫ t in Icc (0 : ℝ) T, coordinateX1Mass (continuousMildImage ν hν a u t) ≤
        (2 : ℝ) * ν⁻¹ * R := by
  obtain ⟨h1, h2⟩ := continuousMildImage_self_map_ball ν R T hν hR hT hRν a u
    haR hballXm1 hballX1 hX1i hprod hB1 hD3
  have hy : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν.le
  exact ⟨fun t ht => le_trans (h1 t ht) (by nlinarith : (7 / 4 : ℝ) * R ≤ (2 : ℝ) * R),
    le_trans h2 (by nlinarith : (7 / 4 : ℝ) * ν⁻¹ * R ≤ (2 : ℝ) * ν⁻¹ * R)⟩

/-!
## Chunk G: polarization and the difference Duhamel budget

The fixed-point difference `mild u − mild v` cancels the shared free heat term
and reduces to the Duhamel difference.  The Navier source polarizes bilinearly,
`src u u − src v v = src (u−v) u + src v (u−v)`, under explicit pointwise
convolution integrability, the Duhamel integral is linear in the source, and
the mixed-slot `X⁻¹` budget then applies to each polarization half with the
general `X⁰`-product feed.
-/

open scoped Convolution in
/-- Bilinear polarization of the scalar volume convolution against the
complex product: `u ⋆ v − u' ⋆ v' = (u − u') ⋆ v + u' ⋆ (v − v')`, valid
pointwise at every frequency where the four convolution integrals are
integrable (the stated hypotheses). -/
private theorem convolution_pol (u u' v v' : ES → ℂ)
    (huu : ∀ ξ : ES, Integrable (fun η => u η * v (ξ - η)))
    (hu'v' : ∀ ξ : ES, Integrable (fun η => u' η * v' (ξ - η)))
    (hdv : ∀ ξ : ES, Integrable (fun η => (u - u') η * v (ξ - η)))
    (hu'd : ∀ ξ : ES, Integrable (fun η => u' η * (v - v') (ξ - η))) :
    u ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] v -
        u' ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] v' =
      (u - u') ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] v +
        u' ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (v - v') := by
  refine funext (fun ξ => ?_)
  have h1 : (u ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] v) ξ =
      ∫ η, u η * v (ξ - η) := rfl
  have h2 : (u' ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] v') ξ =
      ∫ η, u' η * v' (ξ - η) := rfl
  have h3 : ((u - u') ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] v) ξ =
      ∫ η, (u - u') η * v (ξ - η) := rfl
  have h4 : (u' ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (v - v')) ξ =
      ∫ η, u' η * (v - v') (ξ - η) := rfl
  rw [Pi.sub_apply, Pi.add_apply, h1, h2, h3, h4]
  rw [← integral_sub (huu ξ) (hu'v' ξ),
      ← integral_add (hdv ξ) (hu'd ξ)]
  refine integral_congr_ae (ae_of_all volume (fun η => ?_))
  simp only [Pi.sub_apply]
  ring

/-- Bilinear polarization of the Navier source: the difference of diagonal
sources splits as `src (u−v) u + src v (u−v)`.  The Leray projector is a
complex-linear map and the raw convection is coordinatewise a frequency
convolution against `Complex.I •`, so the scalar convolution polarization
`convolution_pol` transports through both layers. -/
theorem continuousNavierSource_self_sub_self
    (u v : ℝ -> ES -> ComplexSpace) (t : ℝ)
    (h1 : ∀ j i : Fin 3, ∀ ξ : ES,
        Integrable (fun η : ES => u t η j * u t (ξ - η) i))
    (h2 : ∀ j i : Fin 3, ∀ ξ : ES,
        Integrable (fun η : ES => v t η j * v t (ξ - η) i))
    (h3 : ∀ j i : Fin 3, ∀ ξ : ES,
        Integrable (fun η : ES => (u - v) t η j * u t (ξ - η) i))
    (h4 : ∀ j i : Fin 3, ∀ ξ : ES,
        Integrable (fun η : ES => v t η j * (u - v) t (ξ - η) i)) :
    continuousNavierSource u u t - continuousNavierSource v v t =
      continuousNavierSource (u - v) u t + continuousNavierSource v (u - v) t := by
  refine funext (fun ξ => ?_)
  have h1' : (continuousNavierSource u u t) ξ =
      continuousLeray ξ (Complex.I • rawNavierConvection (u t) (u t) ξ) := rfl
  have h2' : (continuousNavierSource v v t) ξ =
      continuousLeray ξ (Complex.I • rawNavierConvection (v t) (v t) ξ) := rfl
  have h3' : (continuousNavierSource (u - v) u t) ξ =
      continuousLeray ξ (Complex.I • rawNavierConvection ((u - v) t) (u t) ξ) := rfl
  have h4' : (continuousNavierSource v (u - v) t) ξ =
      continuousLeray ξ (Complex.I • rawNavierConvection (v t) ((u - v) t) ξ) := rfl
  rw [Pi.sub_apply, Pi.add_apply, h1', h2', h3', h4']
  have rawpol : rawNavierConvection (u t) (u t) ξ -
      rawNavierConvection (v t) (v t) ξ =
      rawNavierConvection ((u - v) t) (u t) ξ +
        rawNavierConvection (v t) ((u - v) t) ξ := by
    refine funext (fun i => ?_)
    rw [Pi.sub_apply, Pi.add_apply]
    rw [rawNavierConvection, rawNavierConvection, rawNavierConvection,
      rawNavierConvection]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← mul_sub, ← mul_add]
    refine congrArg (fun w : ℂ => (ξ j : ℂ) * w) ?_
    have eqf := congrFun (convolution_pol (fun η : ES => u t η j)
        (fun η : ES => v t η j) (fun η : ES => u t η i) (fun η : ES => v t η i)
        (h1 j i) (h2 j i) (h3 j i) (h4 j i)) ξ
    exact eqf
  calc continuousLeray ξ (Complex.I • rawNavierConvection (u t) (u t) ξ) -
        continuousLeray ξ (Complex.I • rawNavierConvection (v t) (v t) ξ)
      = continuousLeray ξ (Complex.I • rawNavierConvection (u t) (u t) ξ -
          Complex.I • rawNavierConvection (v t) (v t) ξ) :=
        ((Navier.Analysis.ComplexLerayProjection.complexLeray (Navier.Analysis.FourierMajorant.spaceProj ξ)).map_sub _ _).symm
    _ = continuousLeray ξ (Complex.I •
          (rawNavierConvection (u t) (u t) ξ -
            rawNavierConvection (v t) (v t) ξ)) :=
        congrArg (continuousLeray ξ) (smul_sub _ _ _).symm
    _ = continuousLeray ξ (Complex.I •
          (rawNavierConvection ((u - v) t) (u t) ξ +
            rawNavierConvection (v t) ((u - v) t) ξ)) :=
        congrArg (fun z : ComplexSpace => continuousLeray ξ (Complex.I • z)) rawpol
    _ = continuousLeray ξ (Complex.I • rawNavierConvection ((u - v) t) (u t) ξ) +
        continuousLeray ξ (Complex.I • rawNavierConvection (v t) ((u - v) t) ξ) := by
      show Navier.Analysis.ComplexLerayProjection.complexLeray
          (Navier.Analysis.FourierMajorant.spaceProj ξ)
          (Complex.I • (rawNavierConvection ((u - v) t) (u t) ξ +
            rawNavierConvection (v t) ((u - v) t) ξ)) =
        Navier.Analysis.ComplexLerayProjection.complexLeray
            (Navier.Analysis.FourierMajorant.spaceProj ξ)
            (Complex.I • rawNavierConvection ((u - v) t) (u t) ξ) +
          Navier.Analysis.ComplexLerayProjection.complexLeray
            (Navier.Analysis.FourierMajorant.spaceProj ξ)
            (Complex.I • rawNavierConvection (v t) ((u - v) t) ξ)
      rw [smul_add]
      exact (Navier.Analysis.ComplexLerayProjection.complexLeray
        (Navier.Analysis.FourierMajorant.spaceProj ξ)).map_add _ _

/-- The Duhamel difference splits into the two polarization halves: the
`[0,t]` integral is linear in the source, and the heat multiplier distributes. -/
theorem continuousDuhamel_self_sub_self
    (ν : ℝ) (u v : ℝ -> ES -> ComplexSpace) (t : ℝ) (ξ : ES) (i : Fin 3)
    (hpol : ∀ s ∈ Icc (0 : ℝ) t,
        continuousNavierSource u u s ξ i - continuousNavierSource v v s ξ i =
          continuousNavierSource (u - v) u s ξ i +
            continuousNavierSource v (u - v) s ξ i)
    (huv : Integrable (fun s : ℝ =>
        heatMode ν (t - s) (fun ζ : ES => continuousNavierSource u u s ζ i) ξ)
        (volume.restrict (Icc (0 : ℝ) t)))
    (hvv : Integrable (fun s : ℝ =>
        heatMode ν (t - s) (fun ζ : ES => continuousNavierSource v v s ζ i) ξ)
        (volume.restrict (Icc (0 : ℝ) t)))
    (hwu : Integrable (fun s : ℝ =>
        heatMode ν (t - s) (fun ζ : ES => continuousNavierSource (u - v) u s ζ i) ξ)
        (volume.restrict (Icc (0 : ℝ) t)))
    (hvw : Integrable (fun s : ℝ =>
        heatMode ν (t - s) (fun ζ : ES => continuousNavierSource v (u - v) s ζ i) ξ)
        (volume.restrict (Icc (0 : ℝ) t))) :
    continuousDuhamel ν u u t ξ i - continuousDuhamel ν v v t ξ i =
      continuousDuhamel ν (u - v) u t ξ i +
        continuousDuhamel ν v (u - v) t ξ i := by
  have hmT : MeasurableSet (Icc (0 : ℝ) t) := isClosed_Icc.measurableSet
  show (∫ s in Icc (0 : ℝ) t,
          heatMode ν (t - s) (fun ζ : ES => continuousNavierSource u u s ζ i) ξ) -
      (∫ s in Icc (0 : ℝ) t,
          heatMode ν (t - s) (fun ζ : ES => continuousNavierSource v v s ζ i) ξ) =
      (∫ s in Icc (0 : ℝ) t,
          heatMode ν (t - s) (fun ζ : ES => continuousNavierSource (u - v) u s ζ i) ξ) +
      (∫ s in Icc (0 : ℝ) t,
          heatMode ν (t - s) (fun ζ : ES => continuousNavierSource v (u - v) s ζ i) ξ)
  rw [← integral_sub huv hvv, ← integral_add hwu hvw]
  refine integral_congr_ae (by
      filter_upwards [ae_restrict_mem hmT] with s hs
      simp only [heatMode]
      rw [← mul_sub, ← mul_add, hpol s hs])

