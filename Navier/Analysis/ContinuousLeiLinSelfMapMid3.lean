import Navier.Analysis.ContinuousLeiLinSpace
import Navier.Analysis.ContinuousLeiLinTimeDuhamel
import Navier.Analysis.ContinuousLeiLinDissipation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Navier.Analysis.ContinuousLeiLinSelfMapMid2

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
/-- The coordinate-aggregated spacetime `X¹` budget of the quadratic Duhamel
term: the `OUTPUT`-time integral of the `X¹` mass of `continuousDuhamel ν u u`
is bounded by `3 * ν⁻¹` times the time integral of the interpolated mass
product — the exact continuous analogue of the lattice spacetime half of the
fixed-point budget.  The scalar `ν⁻¹` is the gap substitute
`integral_normX1_heatMode_le`; the factor `3` and the interpolation come from
summing the coordinate budgets and the diagonal estimate. -/
theorem integral_coordinateX1Mass_continuousDuhamel_self_le_integral_product_ae
    (u : ℝ → ES → ComplexSpace) (ν T : ℝ) (hν : 0 < ν)
    (hD0 : ∀ i : Fin 3, Integrable (fun t : ℝ =>
        normX1 (fun ξ : ES => continuousDuhamel ν u u t ξ i))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hDξ : ∀ i : Fin 3, ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
        Integrable (fun ξ : ES =>
          ‖ξ‖ * ‖continuousDuhamel ν u u t ξ i‖))
    (hW1 : ∀ i : Fin 3, ∀ t ∈ Icc (0 : ℝ) T, AEMeasurable
        (fun p : ES × ℝ => kernelFun u i ν p.1 t p.2)
        (volume.prod (volume.restrict (Icc (0 : ℝ) T))))
    (hW : ∀ i : Fin 3, AEMeasurable
        (fun z : ℝ × (ES × ℝ) => kernelFun u i ν z.2.1 z.1 z.2.2)
        ((volume.restrict (Icc (0 : ℝ) T)).prod
          (volume.prod (volume.restrict (Icc (0 : ℝ) T)))))
    (hb0 : ∀ i : Fin 3, ∀ s ∈ Icc (0 : ℝ) T, Integrable (fun ξ : ES =>
        ‖ξ‖⁻¹ * ‖continuousNavierSource u u s ξ i‖))
    (hg : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (fun ξ : ES => continuousNavierSource u u s ξ i))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hJ : ∀ i : Fin 3, AEMeasurable (fun p : ES × ℝ =>
        ENNReal.ofReal (‖p.1‖⁻¹ * ‖continuousNavierSource u u p.2 p.1 i‖))
        (volume.prod (volume.restrict (Icc (0 : ℝ) T))))
    (hs1 : ∀ s ∈ Icc (0 : ℝ) T, Integrable (fun ξ : ES => ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource u u s ξ)))
    (hi : Integrable (fun s : ℝ => ∫ ξ : ES, ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource u u s ξ))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hu : ∀ r j, AEStronglyMeasurable (fun η : ES => u r η j))
    (hu0 : ∀ r j, Integrable (fun η : ES => ‖u r η j‖))
    (hum1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖u r η j‖))
    (hu1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖u r η j‖))
    (h0sq : IntegrableOn (fun r => coordinateX0Mass (u r) ^ 2) (Icc (0 : ℝ) T))
    (hmixed : IntegrableOn (fun r =>
        coordinateXm1Mass (u r) * coordinateX1Mass (u r)) (Icc (0 : ℝ) T)) :
    ∫ t in Icc (0 : ℝ) T, coordinateX1Mass (continuousDuhamel ν u u t) ≤
      (3 : ℝ) * ν⁻¹ * ∫ s in Icc (0 : ℝ) T,
        coordinateXm1Mass (u s) * coordinateX1Mass (u s) := by
  have hmT : MeasurableSet (Icc (0 : ℝ) T) := isClosed_Icc.measurableSet
  have hw1 (ξ : ES) : 0 ≤ ‖ξ‖⁻¹ := inv_nonneg.mpr (norm_nonneg ξ)
  -- per-coordinate source budget against the ℓ²-majorant of the full source
  have hsrc (i : Fin 3) :
      (∫ s in Icc (0 : ℝ) T, normXm1 (fun ξ : ES =>
          continuousNavierSource u u s ξ i)) ≤
        ∫ s in Icc (0 : ℝ) T, ∫ ξ : ES, ‖ξ‖⁻¹ *
          complexEuclideanNorm (continuousNavierSource u u s ξ) := by
    refine setIntegral_mono_on (hf := hg i) (hg := hi) hmT fun s hs => ?_
    show (∫ ξ : ES, ‖ξ‖⁻¹ * ‖continuousNavierSource u u s ξ i‖) ≤
      ∫ ξ : ES, ‖ξ‖⁻¹ * complexEuclideanNorm (continuousNavierSource u u s ξ)
    exact MeasureTheory.integral_mono (hb0 i s hs) (hs1 s hs) fun ξ =>
      mul_le_mul_of_nonneg_left
        (norm_coord_le_complexEuclideanNorm (continuousNavierSource u u s ξ) i) (hw1 ξ)
  -- sum the coordinate spacetime budgets
  have hL : ∫ t in Icc (0 : ℝ) T, coordinateX1Mass (continuousDuhamel ν u u t)
      = ∑ i : Fin 3, ∫ t in Icc (0 : ℝ) T,
          normX1 (fun ξ : ES => continuousDuhamel ν u u t ξ i) := by
    unfold coordinateX1Mass
    exact integral_finset_sum (f := fun i (t : ℝ) => normX1 (fun ξ : ES =>
      continuousDuhamel ν u u t ξ i)) Finset.univ (fun i _ => hD0 i)
  rw [hL]
  refine (Finset.sum_le_sum
    (f := fun i : Fin 3 => ∫ t in Icc (0 : ℝ) T,
        normX1 (fun ξ : ES => continuousDuhamel ν u u t ξ i))
    (g := fun i : Fin 3 => ν⁻¹ * ∫ s in Icc (0 : ℝ) T,
        normXm1 (fun ξ : ES => continuousNavierSource u u s ξ i)) ?_).trans ?_
  · intro i _
    exact integral_normX1_continuousDuhamel_self_le_source_ae u ν T i hν (hD0 i) (hDξ i)
      (hW1 i) (hW i) (hb0 i) (hg i) (hJ i)
  · rw [← Finset.mul_sum]
    have hstep : (∑ i : Fin 3, ∫ s in Icc (0 : ℝ) T, normXm1 (fun ξ : ES =>
          continuousNavierSource u u s ξ i)) ≤
        (3 : ℝ) * ∫ s in Icc (0 : ℝ) T,
          coordinateXm1Mass (u s) * coordinateX1Mass (u s) := by
      refine le_trans (Finset.sum_le_sum
        (f := fun i : Fin 3 => ∫ s in Icc (0 : ℝ) T, normXm1 (fun ξ : ES =>
            continuousNavierSource u u s ξ i))
        (g := fun _ : Fin 3 => ∫ s in Icc (0 : ℝ) T, ∫ ξ : ES, ‖ξ‖⁻¹ *
            complexEuclideanNorm (continuousNavierSource u u s ξ)) (fun i _ => hsrc i)) ?_
      have hsum3 : (∑ i : Fin 3, ∫ s in Icc (0 : ℝ) T, ∫ ξ : ES, ‖ξ‖⁻¹ *
            complexEuclideanNorm (continuousNavierSource u u s ξ))
          = (3 : ℝ) * ∫ s in Icc (0 : ℝ) T, ∫ ξ : ES, ‖ξ‖⁻¹ *
            complexEuclideanNorm (continuousNavierSource u u s ξ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          show (↑(3 : ℕ) : ℝ) = (3 : ℝ) from rfl]
      rw [hsum3]
      exact mul_le_mul_of_nonneg_left
        (integral_normXm1_continuousNavierSource_self_le_coordinateXm1X1 u
          (Icc (0 : ℝ) T) hu hu0 hum1 hu1 hmT hi h0sq hmixed)
        (by norm_num : (0 : ℝ) ≤ (3 : ℝ))
    refine le_trans (mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hν.le)) ?_
    exact le_of_eq (by ring)

/-- The original all-time section-integrability API, obtained from the
almost-everywhere estimate. -/
theorem integral_coordinateX1Mass_continuousDuhamel_self_le_integral_product
    (u : ℝ → ES → ComplexSpace) (ν T : ℝ) (hν : 0 < ν)
    (hD0 : ∀ i : Fin 3, Integrable (fun t : ℝ =>
        normX1 (fun ξ : ES => continuousDuhamel ν u u t ξ i))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hDξ : ∀ i : Fin 3, ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun ξ : ES =>
        ‖ξ‖ * ‖continuousDuhamel ν u u t ξ i‖))
    (hW1 : ∀ i : Fin 3, ∀ t ∈ Icc (0 : ℝ) T, AEMeasurable
        (fun p : ES × ℝ => kernelFun u i ν p.1 t p.2)
        (volume.prod (volume.restrict (Icc (0 : ℝ) T))))
    (hW : ∀ i : Fin 3, AEMeasurable
        (fun z : ℝ × (ES × ℝ) => kernelFun u i ν z.2.1 z.1 z.2.2)
        ((volume.restrict (Icc (0 : ℝ) T)).prod
          (volume.prod (volume.restrict (Icc (0 : ℝ) T)))))
    (hb0 : ∀ i : Fin 3, ∀ s ∈ Icc (0 : ℝ) T, Integrable (fun ξ : ES =>
        ‖ξ‖⁻¹ * ‖continuousNavierSource u u s ξ i‖))
    (hg : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (fun ξ : ES => continuousNavierSource u u s ξ i))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hJ : ∀ i : Fin 3, AEMeasurable (fun p : ES × ℝ =>
        ENNReal.ofReal (‖p.1‖⁻¹ * ‖continuousNavierSource u u p.2 p.1 i‖))
        (volume.prod (volume.restrict (Icc (0 : ℝ) T))))
    (hs1 : ∀ s ∈ Icc (0 : ℝ) T, Integrable (fun ξ : ES => ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource u u s ξ)))
    (hi : Integrable (fun s : ℝ => ∫ ξ : ES, ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource u u s ξ))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hu : ∀ r j, AEStronglyMeasurable (fun η : ES => u r η j))
    (hu0 : ∀ r j, Integrable (fun η : ES => ‖u r η j‖))
    (hum1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖u r η j‖))
    (hu1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖u r η j‖))
    (h0sq : IntegrableOn (fun r => coordinateX0Mass (u r) ^ 2) (Icc (0 : ℝ) T))
    (hmixed : IntegrableOn (fun r =>
        coordinateXm1Mass (u r) * coordinateX1Mass (u r)) (Icc (0 : ℝ) T)) :
    ∫ t in Icc (0 : ℝ) T, coordinateX1Mass (continuousDuhamel ν u u t) ≤
      (3 : ℝ) * ν⁻¹ * ∫ s in Icc (0 : ℝ) T,
        coordinateXm1Mass (u s) * coordinateX1Mass (u s) := by
  have hmT : MeasurableSet (Icc (0 : ℝ) T) := isClosed_Icc.measurableSet
  have hDξae : ∀ i : Fin 3, ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
      Integrable (fun ξ : ES =>
        ‖ξ‖ * ‖continuousDuhamel ν u u t ξ i‖) := by
    intro i
    filter_upwards [ae_restrict_mem hmT] with t ht
    exact hDξ i t ht
  exact integral_coordinateX1Mass_continuousDuhamel_self_le_integral_product_ae
    u ν T hν hD0 hDξae hW1 hW hb0 hg hJ hs1 hi hu hu0 hum1 hu1 h0sq hmixed

/-- Monotonicity of the nonnegative `Icc` set integral in the horizon:
`∫₀ᵗ f ≤ ∫₀ᵀ f` whenever `t ≤ T` and `f ≥ 0` pointwise, both integrable. -/
theorem setIntegral_Icc_mono {t T : ℝ} (htT : t ≤ T) (f : ℝ → ℝ)
    (hfm : ∀ x, 0 ≤ f x)
    (hft : Integrable f (volume.restrict (Icc (0 : ℝ) t)))
    (hfT : Integrable f (volume.restrict (Icc (0 : ℝ) T))) :
    ∫ s in Icc (0 : ℝ) t, f s ≤ ∫ s in Icc (0 : ℝ) T, f s := by
  have h1 : ENNReal.ofReal (∫ s in Icc (0 : ℝ) t, f s) =
      ∫⁻ s, ENNReal.ofReal (f s) ∂(volume.restrict (Icc (0 : ℝ) t)) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hft
      (ae_of_all (volume.restrict (Icc (0 : ℝ) t)) hfm)
  have h2 : ENNReal.ofReal (∫ s in Icc (0 : ℝ) T, f s) =
      ∫⁻ s, ENNReal.ofReal (f s) ∂(volume.restrict (Icc (0 : ℝ) T)) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfT
      (ae_of_all (volume.restrict (Icc (0 : ℝ) T)) hfm)
  have hle : ∫⁻ s, ENNReal.ofReal (f s) ∂(volume.restrict (Icc (0 : ℝ) t)) ≤
      ∫⁻ s, ENNReal.ofReal (f s) ∂(volume.restrict (Icc (0 : ℝ) T)) :=
    MeasureTheory.lintegral_mono'
      (Measure.restrict_mono_set volume
        (Icc_subset_Icc (le_refl (0 : ℝ)) htT)) le_rfl
  refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hfm)).mp ?_
  calc ENNReal.ofReal (∫ s in Icc (0 : ℝ) t, f s)
      = ∫⁻ s, ENNReal.ofReal (f s) ∂(volume.restrict (Icc (0 : ℝ) t)) := h1
    _ ≤ ∫⁻ s, ENNReal.ofReal (f s) ∂(volume.restrict (Icc (0 : ℝ) T)) := hle
    _ = ENNReal.ofReal (∫ s in Icc (0 : ℝ) T, f s) := h2.symm

/-- The spacetime `X¹` budget of the mild image: the heat half costs
`ν⁻¹ * coordinateXm1Mass a` (dissipation gap substitute), the Duhamel half
costs `3 * ν⁻¹` times the interpolated mass-product integral. -/
theorem integral_coordinateX1Mass_continuousMildImage_le_ae
    (ν : ℝ) (hν : 0 < ν) (a : ES -> ComplexSpace)
    (ha : ∀ i : Fin 3, Integrable (fun ξ : ES => ‖ξ‖⁻¹ * ‖a ξ i‖))
    (ha1 : ∀ i : Fin 3, Integrable (fun ξ : ES => ‖ξ‖ * ‖a ξ i‖))
    (u : ℝ → ES → ComplexSpace) (T : ℝ) (hT : 0 ≤ T)
    (hIt : Integrable (fun t : ℝ =>
        coordinateX1Mass (continuousMildImage ν hν a u t))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hHt : Integrable (fun t : ℝ => coordinateX1Mass (heatVec ν t a))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hD0 : ∀ i : Fin 3, Integrable (fun t : ℝ =>
        normX1 (fun ξ : ES => continuousDuhamel ν u u t ξ i))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hDξ : ∀ i : Fin 3, ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
        Integrable (fun ξ : ES =>
          ‖ξ‖ * ‖continuousDuhamel ν u u t ξ i‖))
    (hW1 : ∀ i : Fin 3, ∀ t ∈ Icc (0 : ℝ) T, AEMeasurable
        (fun p : ES × ℝ => kernelFun u i ν p.1 t p.2)
        (volume.prod (volume.restrict (Icc (0 : ℝ) T))))
    (hW : ∀ i : Fin 3, AEMeasurable
        (fun z : ℝ × (ES × ℝ) => kernelFun u i ν z.2.1 z.1 z.2.2)
        ((volume.restrict (Icc (0 : ℝ) T)).prod
          (volume.prod (volume.restrict (Icc (0 : ℝ) T)))))
    (hb0 : ∀ i : Fin 3, ∀ s ∈ Icc (0 : ℝ) T, Integrable (fun ξ : ES =>
        ‖ξ‖⁻¹ * ‖continuousNavierSource u u s ξ i‖))
    (hg : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (fun ξ : ES => continuousNavierSource u u s ξ i))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hJ : ∀ i : Fin 3, AEMeasurable (fun p : ES × ℝ =>
        ENNReal.ofReal (‖p.1‖⁻¹ * ‖continuousNavierSource u u p.2 p.1 i‖))
        (volume.prod (volume.restrict (Icc (0 : ℝ) T))))
    (hs1 : ∀ s ∈ Icc (0 : ℝ) T, Integrable (fun ξ : ES => ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource u u s ξ)))
    (hi : Integrable (fun s : ℝ => ∫ ξ : ES, ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource u u s ξ))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hu : ∀ r j, AEStronglyMeasurable (fun η : ES => u r η j))
    (hu0 : ∀ r j, Integrable (fun η : ES => ‖u r η j‖))
    (hum1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖u r η j‖))
    (hu1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖u r η j‖))
    (h0sq : IntegrableOn (fun r => coordinateX0Mass (u r) ^ 2) (Icc (0 : ℝ) T))
    (hmixed : IntegrableOn (fun r =>
        coordinateXm1Mass (u r) * coordinateX1Mass (u r)) (Icc (0 : ℝ) T)) :
    ∫ t in Icc (0 : ℝ) T, coordinateX1Mass (continuousMildImage ν hν a u t) ≤
      ν⁻¹ * coordinateXm1Mass a +
        (3 : ℝ) * ν⁻¹ * ∫ s in Icc (0 : ℝ) T,
          coordinateXm1Mass (u s) * coordinateX1Mass (u s) := by
  have hmT : MeasurableSet (Icc (0 : ℝ) T) := isClosed_Icc.measurableSet
  have hDt : Integrable (fun t : ℝ => coordinateX1Mass (continuousDuhamel ν u u t))
      (volume.restrict (Icc (0 : ℝ) T)) :=
    integrable_finsetSum (f := fun i (t : ℝ) => normX1 (fun ξ : ES =>
      continuousDuhamel ν u u t ξ i)) Finset.univ (fun i _ => hD0 i)
  have hDξall : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ i : Fin 3,
      Integrable (fun ξ : ES =>
        ‖ξ‖ * ‖continuousDuhamel ν u u t ξ i‖) :=
    Filter.eventually_all.mpr hDξ
  refine le_trans (integral_mono_ae hIt (hHt.add hDt) (by
      filter_upwards [ae_restrict_mem hmT, hDξall] with t ht hDξt
      exact coordinateX1Mass_add_le (heatVec ν t a) (continuousDuhamel ν u u t)
        (fun i => heatVecX1Integrable a ha1 ν t hν ht.1 i) hDξt)) ?_
  refine (le_of_eq (integral_add hHt hDt)).trans ?_
  exact add_le_add (integral_coordinateX1Mass_heatVec_le a ha ν T hν hT)
    (integral_coordinateX1Mass_continuousDuhamel_self_le_integral_product_ae
      u ν T hν hD0 hDξ hW1 hW hb0 hg hJ hs1 hi hu hu0 hum1 hu1 h0sq hmixed)

/-- The original all-time section-integrability API, retained as a
corollary of `integral_coordinateX1Mass_continuousMildImage_le_ae`. -/
theorem integral_coordinateX1Mass_continuousMildImage_le
    (ν : ℝ) (hν : 0 < ν) (a : ES -> ComplexSpace)
    (ha : ∀ i : Fin 3, Integrable (fun ξ : ES => ‖ξ‖⁻¹ * ‖a ξ i‖))
    (ha1 : ∀ i : Fin 3, Integrable (fun ξ : ES => ‖ξ‖ * ‖a ξ i‖))
    (u : ℝ → ES → ComplexSpace) (T : ℝ) (hT : 0 ≤ T)
    (hIt : Integrable (fun t : ℝ =>
        coordinateX1Mass (continuousMildImage ν hν a u t))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hHt : Integrable (fun t : ℝ => coordinateX1Mass (heatVec ν t a))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hD0 : ∀ i : Fin 3, Integrable (fun t : ℝ =>
        normX1 (fun ξ : ES => continuousDuhamel ν u u t ξ i))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hDξ : ∀ i : Fin 3, ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun ξ : ES =>
        ‖ξ‖ * ‖continuousDuhamel ν u u t ξ i‖))
    (hW1 : ∀ i : Fin 3, ∀ t ∈ Icc (0 : ℝ) T, AEMeasurable
        (fun p : ES × ℝ => kernelFun u i ν p.1 t p.2)
        (volume.prod (volume.restrict (Icc (0 : ℝ) T))))
    (hW : ∀ i : Fin 3, AEMeasurable
        (fun z : ℝ × (ES × ℝ) => kernelFun u i ν z.2.1 z.1 z.2.2)
        ((volume.restrict (Icc (0 : ℝ) T)).prod
          (volume.prod (volume.restrict (Icc (0 : ℝ) T)))))
    (hb0 : ∀ i : Fin 3, ∀ s ∈ Icc (0 : ℝ) T, Integrable (fun ξ : ES =>
        ‖ξ‖⁻¹ * ‖continuousNavierSource u u s ξ i‖))
    (hg : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (fun ξ : ES => continuousNavierSource u u s ξ i))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hJ : ∀ i : Fin 3, AEMeasurable (fun p : ES × ℝ =>
        ENNReal.ofReal (‖p.1‖⁻¹ * ‖continuousNavierSource u u p.2 p.1 i‖))
        (volume.prod (volume.restrict (Icc (0 : ℝ) T))))
    (hs1 : ∀ s ∈ Icc (0 : ℝ) T, Integrable (fun ξ : ES => ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource u u s ξ)))
    (hi : Integrable (fun s : ℝ => ∫ ξ : ES, ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource u u s ξ))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hu : ∀ r j, AEStronglyMeasurable (fun η : ES => u r η j))
    (hu0 : ∀ r j, Integrable (fun η : ES => ‖u r η j‖))
    (hum1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖u r η j‖))
    (hu1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖u r η j‖))
    (h0sq : IntegrableOn (fun r => coordinateX0Mass (u r) ^ 2) (Icc (0 : ℝ) T))
    (hmixed : IntegrableOn (fun r =>
        coordinateXm1Mass (u r) * coordinateX1Mass (u r)) (Icc (0 : ℝ) T)) :
    ∫ t in Icc (0 : ℝ) T, coordinateX1Mass (continuousMildImage ν hν a u t) ≤
      ν⁻¹ * coordinateXm1Mass a +
        (3 : ℝ) * ν⁻¹ * ∫ s in Icc (0 : ℝ) T,
          coordinateXm1Mass (u s) * coordinateX1Mass (u s) := by
  have hmT : MeasurableSet (Icc (0 : ℝ) T) := isClosed_Icc.measurableSet
  have hDξae : ∀ i : Fin 3, ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
      Integrable (fun ξ : ES =>
        ‖ξ‖ * ‖continuousDuhamel ν u u t ξ i‖) := by
    intro i
    filter_upwards [ae_restrict_mem hmT] with t ht
    exact hDξ i t ht
  exact integral_coordinateX1Mass_continuousMildImage_le_ae
    ν hν a ha ha1 u T hT hIt hHt hD0 hDξae hW1 hW hb0 hg hJ hs1 hi
      hu hu0 hum1 hu1 h0sq hmixed

