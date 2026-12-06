import Navier.Analysis.ContinuousLeiLinSpace
import Navier.Analysis.ContinuousLeiLinTimeDuhamel
import Navier.Analysis.ContinuousLeiLinDissipation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Navier.Analysis.ContinuousLeiLinSelfMapMid1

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
/-- The spacetime `X¹` budget of the quadratic Duhamel term: the
OUTPUT-time integral of the coordinate `X¹` mass is bounded by `ν⁻¹` times
the source-time integral of the coordinate `X⁻¹` mass — the exact continuous
analogue of the lattice budget `(ν⁻¹) * (3 * (2 * ‖a‖))` half, with no
spectral gap.  The `AEMeasurable` bundles are carried explicitly, matching the
convention of `normXm1_continuousDuhamel_self_le_coordinateXm1X1`. -/
theorem integral_normX1_continuousDuhamel_self_le_source_ae
    (u : ℝ → ES → ComplexSpace) (ν T : ℝ) (i : Fin 3) (hν : 0 < ν)
    (hD0 : Integrable (fun t : ℝ =>
        normX1 (fun ξ : ES => continuousDuhamel ν u u t ξ i))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hDξ : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
        Integrable (fun ξ : ES =>
          ‖ξ‖ * ‖continuousDuhamel ν u u t ξ i‖))
    (hW1 : ∀ t ∈ Icc (0 : ℝ) T, AEMeasurable
        (fun p : ES × ℝ => kernelFun u i ν p.1 t p.2)
        (volume.prod (volume.restrict (Icc (0 : ℝ) T))))
    (hW : AEMeasurable
        (fun z : ℝ × (ES × ℝ) => kernelFun u i ν z.2.1 z.1 z.2.2)
        ((volume.restrict (Icc (0 : ℝ) T)).prod
          (volume.prod (volume.restrict (Icc (0 : ℝ) T)))))
    (hb0 : ∀ s ∈ Icc (0 : ℝ) T, Integrable (fun ξ : ES =>
        ‖ξ‖⁻¹ * ‖continuousNavierSource u u s ξ i‖))
    (hg : Integrable (fun s : ℝ =>
        normXm1 (fun ξ : ES => continuousNavierSource u u s ξ i))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hJ : AEMeasurable (fun p : ES × ℝ =>
        ENNReal.ofReal (‖p.1‖⁻¹ * ‖continuousNavierSource u u p.2 p.1 i‖))
        (volume.prod (volume.restrict (Icc (0 : ℝ) T)))) :
    ∫ t in Icc (0 : ℝ) T, normX1 (fun ξ : ES => continuousDuhamel ν u u t ξ i) ≤
      ν⁻¹ * ∫ s in Icc (0 : ℝ) T,
        normXm1 (fun ξ : ES => continuousNavierSource u u s ξ i) := by
  set μ := volume.restrict (Icc (0 : ℝ) T) with hμdef
  have hmT : MeasurableSet (Icc (0 : ℝ) T) := isClosed_Icc.measurableSet
  have hw0 (ξ : ES) : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  have hw1 (ξ : ES) : 0 ≤ ‖ξ‖⁻¹ := inv_nonneg.mpr (norm_nonneg ξ)
  -- bracket: the output-time integral of the causal kernel costs ν⁻¹ ‖ξ‖⁻¹
  have hbr (ξ : ES) (s : ℝ) :
      ∫⁻ t, kernelFun u i ν ξ t s ∂μ ≤
        ENNReal.ofReal ‖continuousNavierSource u u s ξ i‖ *
          ENNReal.ofReal (ν⁻¹ * ‖ξ‖⁻¹) := by
    have hc : AEMeasurable (fun t : ℝ => if s ≤ t then
        ENNReal.ofReal (‖ξ‖ * Real.exp (-(ν * ‖ξ‖ ^ 2 * (t - s)))) else 0) μ :=
      (Measurable.ite (isClosed_Ici.measurableSet)
        ((ENNReal.continuous_ofReal.comp
            (continuous_const.mul (Real.continuous_exp.comp
              (Continuous.neg (continuous_const.mul
                (continuous_id.sub continuous_const)))))).measurable)
        measurable_const).aemeasurable
    have hite : (fun t : ℝ => if s ≤ t then
        ENNReal.ofReal (‖ξ‖ * Real.exp (-(ν * ‖ξ‖ ^ 2 * (t - s)))) else 0) =
        (Ici s).indicator (fun t : ℝ =>
          ENNReal.ofReal (‖ξ‖ * Real.exp (-(ν * ‖ξ‖ ^ 2 * (t - s))))) := by
      funext t
      by_cases h : s ≤ t <;> simp [h, Set.mem_Ici]
    set g : ℝ -> ℝ := fun t => ‖ξ‖ * Real.exp (-(ν * ‖ξ‖ ^ 2 * (t - s))) with hgdef
    have hg : Continuous (fun t : ℝ => ‖ξ‖ *
        Real.exp (-(ν * ‖ξ‖ ^ 2 * (t - s)))) :=
      continuous_const.mul (Real.continuous_exp.comp
        (Continuous.neg (continuous_const.mul
          (continuous_id.sub continuous_const))))
    have hig : Integrable g (volume.restrict (Icc s T)) :=
      hg.continuousOn.integrableOn_Icc
    have hL : ∫⁻ t, (fun t : ℝ => if s ≤ t then
          ENNReal.ofReal (‖ξ‖ * Real.exp (-(ν * ‖ξ‖ ^ 2 * (t - s)))) else 0) t ∂μ
        = ∫⁻ t in Ici s, ENNReal.ofReal (‖ξ‖ *
            Real.exp (-(ν * ‖ξ‖ ^ 2 * (t - s)))) ∂μ := by
      rw [hite, MeasureTheory.lintegral_indicator isClosed_Ici.measurableSet]
    have hE : ∫⁻ t in Ici s, ENNReal.ofReal (‖ξ‖ *
          Real.exp (-(ν * ‖ξ‖ ^ 2 * (t - s)))) ∂μ
        = ∫⁻ t, (fun x : ℝ => ENNReal.ofReal (‖ξ‖ *
            Real.exp (-(ν * ‖ξ‖ ^ 2 * (x - s))))) t
            ∂(volume.restrict (Ici s ∩ Icc (0 : ℝ) T)) := by
      rw [hμdef, Measure.restrict_restrict isClosed_Ici.measurableSet]
    have hcalc : ∫⁻ t, (fun t : ℝ => if s ≤ t then
          ENNReal.ofReal (‖ξ‖ * Real.exp (-(ν * ‖ξ‖ ^ 2 * (t - s)))) else 0) t ∂μ ≤
        ENNReal.ofReal (∫ t in Icc s T, ‖ξ‖ *
          Real.exp (-(ν * ‖ξ‖ ^ 2 * (t - s)))) := by
      refine ((le_of_eq hL).trans (le_of_eq hE)).trans
        ((MeasureTheory.lintegral_mono'
            (Measure.restrict_mono_set volume
              (show Ici s ∩ Icc (0 : ℝ) T ⊆ Icc s T
                from fun x hx => ⟨hx.1, hx.2.2⟩)) le_rfl).trans
          ((MeasureTheory.ofReal_integral_eq_lintegral_ofReal hig
              (ae_of_all _ fun t =>
                mul_nonneg (hw0 ξ) (exp_pos_heat _).le)).symm.le.trans
            (le_of_eq rfl)))
    simp only [kernelFun]
    rw [MeasureTheory.lintegral_const_mul''
      (ENNReal.ofReal ‖continuousNavierSource u u s ξ i‖) hc]
    exact mul_le_mul_of_nonneg_left
      (le_trans hcalc
        (ENNReal.ofReal_le_ofReal (kernel_budget ξ s T ν hν))) (by positivity)
  -- pointwise (t): the Duhamel X¹ mass passes through the kernel
  have h1t (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T)
      (hDξt : Integrable (fun ξ : ES =>
        ‖ξ‖ * ‖continuousDuhamel ν u u t ξ i‖)) :
      ENNReal.ofReal (normX1 (fun ξ : ES => continuousDuhamel ν u u t ξ i)) ≤
        ∫⁻ p : ES × ℝ, kernelFun u i ν p.1 t p.2 ∂(volume.prod μ) := by
    have hbx : ENNReal.ofReal (normX1 (fun ξ : ES => continuousDuhamel ν u u t ξ i)) =
        ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ * ‖continuousDuhamel ν u u t ξ i‖) :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hDξt
        (ae_of_all volume fun ξ => mul_nonneg (hw0 ξ) (norm_nonneg _))
    have hp (ξ : ES) : ENNReal.ofReal (‖ξ‖ * ‖continuousDuhamel ν u u t ξ i‖) ≤
        ∫⁻ s, kernelFun u i ν ξ t s ∂μ := by
      set f' : ℝ -> ℂ := fun s => heatMode ν (t - s)
          (fun ζ : ES => continuousNavierSource u u s ζ i) ξ with hf'def
      have hD' : continuousDuhamel ν u u t ξ i = ∫ s in Icc (0 : ℝ) t, f' s := rfl
      have h1 : ‖ξ‖ * ‖continuousDuhamel ν u u t ξ i‖ ≤
          ∫ s in Icc (0 : ℝ) t, ‖ξ‖ * ‖f' s‖ := by
        rw [hD']
        refine le_trans (mul_le_mul_of_nonneg_left
            (norm_integral_le_integral_norm f') (norm_nonneg ξ)) ?_
        exact (MeasureTheory.integral_smul ‖ξ‖ (fun s : ℝ => ‖f' s‖)).symm.le
      have h2 : ENNReal.ofReal (∫ s in Icc (0 : ℝ) t, ‖ξ‖ * ‖f' s‖) ≤
          ∫⁻ s, ENNReal.ofReal (‖ξ‖ * ‖f' s‖) ∂(volume.restrict (Icc (0 : ℝ) t)) :=
        ofReal_integral_le_lintegral_ofReal (volume.restrict (Icc (0 : ℝ) t))
          (fun s : ℝ => ‖ξ‖ * ‖f' s‖)
          (ae_of_all _ fun s => mul_nonneg (hw0 ξ) (norm_nonneg _))
      have h3 : (∫⁻ s, ENNReal.ofReal (‖ξ‖ * ‖f' s‖)
            ∂(volume.restrict (Icc (0 : ℝ) t))) =
          ∫⁻ s, kernelFun u i ν ξ t s ∂(volume.restrict (Icc (0 : ℝ) t)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem (isClosed_Icc.measurableSet)] with s hs
        rw [Set.mem_Icc] at hs
        rw [hf'def, norm_heatMode, kernelFun, if_pos hs.2,
          ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact congrArg ENNReal.ofReal (by ring)
      calc ENNReal.ofReal (‖ξ‖ * ‖continuousDuhamel ν u u t ξ i‖)
          ≤ ENNReal.ofReal (∫ s in Icc (0 : ℝ) t, ‖ξ‖ * ‖f' s‖) :=
            ENNReal.ofReal_le_ofReal h1
        _ ≤ ∫⁻ s, ENNReal.ofReal (‖ξ‖ * ‖f' s‖)
              ∂(volume.restrict (Icc (0 : ℝ) t)) := h2
        _ = ∫⁻ s, kernelFun u i ν ξ t s
              ∂(volume.restrict (Icc (0 : ℝ) t)) := h3
        _ ≤ ∫⁻ s, kernelFun u i ν ξ t s ∂μ :=
            MeasureTheory.lintegral_mono' (Measure.restrict_mono
              (Icc_subset_Icc le_rfl ht.2) (le_refl _)) le_rfl
    rw [hbx]
    refine (lintegral_mono_ae (ae_of_all volume hp)).trans ?_
    rw [← MeasureTheory.lintegral_lintegral
      (f := fun ξ : ES => fun s : ℝ => kernelFun u i ν ξ t s) (hf := hW1 t ht)]
  have hkey :
      ∫⁻ t, ENNReal.ofReal (normX1 (fun ξ : ES => continuousDuhamel ν u u t ξ i)) ∂μ ≤
        ENNReal.ofReal (ν⁻¹ * ∫ s in Icc (0 : ℝ) T,
          normXm1 (fun ξ : ES => continuousNavierSource u u s ξ i)) := by
    calc ∫⁻ t, ENNReal.ofReal (normX1 (fun ξ : ES => continuousDuhamel ν u u t ξ i)) ∂μ
        ≤ ∫⁻ t, ∫⁻ p : ES × ℝ, kernelFun u i ν p.1 t p.2 ∂(volume.prod μ) ∂μ :=
            (lintegral_mono_ae (by
              filter_upwards [ae_restrict_mem hmT, hDξ] with t ht hDξt
              exact h1t t ht hDξt))
      _ = ∫⁻ z : ℝ × (ES × ℝ),
            kernelFun u i ν z.2.1 z.1 z.2.2 ∂(μ.prod (volume.prod μ)) := by
            rw [← MeasureTheory.lintegral_lintegral
              (f := fun t : ℝ => fun p : ES × ℝ => kernelFun u i ν p.1 t p.2)
              (hf := hW)]
      _ = ∫⁻ p : ES × ℝ, ∫⁻ t : ℝ, kernelFun u i ν p.1 t p.2 ∂μ ∂(volume.prod μ) := by
            refine MeasureTheory.lintegral_prod_symm
              (f := fun z : ℝ × (ES × ℝ) => kernelFun u i ν z.2.1 z.1 z.2.2)
              (hf := hW)
      _ ≤ ∫⁻ p : ES × ℝ, ENNReal.ofReal ‖continuousNavierSource u u p.2 p.1 i‖ *
            ENNReal.ofReal (ν⁻¹ * ‖p.1‖⁻¹) ∂(volume.prod μ) :=
            lintegral_mono_ae (ae_of_all (volume.prod μ) fun p => hbr p.1 p.2)
      _ = ENNReal.ofReal ν⁻¹ *
            ∫⁻ p : ES × ℝ,
              ENNReal.ofReal (‖p.1‖⁻¹ * ‖continuousNavierSource u u p.2 p.1 i‖)
                ∂(volume.prod μ) := by
            refine Eq.trans (lintegral_congr (fun p => ?_))
              (MeasureTheory.lintegral_const_mul'' (ENNReal.ofReal ν⁻¹) hJ)
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hν.le),
              ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _))]
            ring
      _ = ENNReal.ofReal ν⁻¹ *
            ∫⁻ s, ENNReal.ofReal
              (normXm1 (fun ξ : ES => continuousNavierSource u u s ξ i)) ∂μ := by
            rw [MeasureTheory.lintegral_prod_symm
              (f := fun p : ES × ℝ =>
                ENNReal.ofReal (‖p.1‖⁻¹ * ‖continuousNavierSource u u p.2 p.1 i‖))
              (hf := hJ)]
            refine congrArg (ENNReal.ofReal ν⁻¹ * ·) (lintegral_congr_ae ?_)
            filter_upwards [ae_restrict_mem hmT] with s hs
            exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hb0 s hs)
                (ae_of_all volume fun ξ =>
                  mul_nonneg (hw1 ξ) (norm_nonneg _))).symm.trans
              (congrArg ENNReal.ofReal rfl)
      _ = ENNReal.ofReal ν⁻¹ * ENNReal.ofReal
            (∫ s in Icc (0 : ℝ) T,
              normXm1 (fun ξ : ES => continuousNavierSource u u s ξ i)) := by
          refine congrArg (ENNReal.ofReal ν⁻¹ * ·) ?_
          exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg
            (ae_of_all μ fun _ =>
              integral_nonneg fun ξ => mul_nonneg (hw1 ξ) (norm_nonneg _))).symm
      _ = ENNReal.ofReal (ν⁻¹ * ∫ s in Icc (0 : ℝ) T,
            normXm1 (fun ξ : ES => continuousNavierSource u u s ξ i)) :=
          (ENNReal.ofReal_mul (inv_nonneg.mpr hν.le)).symm
  have hne : 0 ≤
      ν⁻¹ * ∫ s in Icc (0 : ℝ) T, normXm1 (fun ξ : ES => continuousNavierSource u u s ξ i) :=
    mul_nonneg (inv_nonneg.mpr hν.le) (integral_nonneg fun s =>
      integral_nonneg fun ξ => mul_nonneg (hw1 ξ) (norm_nonneg _))
  refine (ENNReal.ofReal_le_ofReal_iff hne).mp ?_
  exact ((MeasureTheory.ofReal_integral_eq_lintegral_ofReal hD0
    (ae_of_all μ fun _ => integral_nonneg fun ξ =>
      mul_nonneg (hw0 ξ) (norm_nonneg _)))).le.trans hkey

/-- The all-time section-integrability form of
`integral_normX1_continuousDuhamel_self_le_source_ae`.  This preserves the
original API while the estimate itself only uses section integrability for
almost every output time. -/
theorem integral_normX1_continuousDuhamel_self_le_source
    (u : ℝ → ES → ComplexSpace) (ν T : ℝ) (i : Fin 3) (hν : 0 < ν)
    (hD0 : Integrable (fun t : ℝ =>
        normX1 (fun ξ : ES => continuousDuhamel ν u u t ξ i))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hDξ : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun ξ : ES =>
        ‖ξ‖ * ‖continuousDuhamel ν u u t ξ i‖))
    (hW1 : ∀ t ∈ Icc (0 : ℝ) T, AEMeasurable
        (fun p : ES × ℝ => kernelFun u i ν p.1 t p.2)
        (volume.prod (volume.restrict (Icc (0 : ℝ) T))))
    (hW : AEMeasurable
        (fun z : ℝ × (ES × ℝ) => kernelFun u i ν z.2.1 z.1 z.2.2)
        ((volume.restrict (Icc (0 : ℝ) T)).prod
          (volume.prod (volume.restrict (Icc (0 : ℝ) T)))))
    (hb0 : ∀ s ∈ Icc (0 : ℝ) T, Integrable (fun ξ : ES =>
        ‖ξ‖⁻¹ * ‖continuousNavierSource u u s ξ i‖))
    (hg : Integrable (fun s : ℝ =>
        normXm1 (fun ξ : ES => continuousNavierSource u u s ξ i))
        (volume.restrict (Icc (0 : ℝ) T)))
    (hJ : AEMeasurable (fun p : ES × ℝ =>
        ENNReal.ofReal (‖p.1‖⁻¹ * ‖continuousNavierSource u u p.2 p.1 i‖))
        (volume.prod (volume.restrict (Icc (0 : ℝ) T)))) :
    ∫ t in Icc (0 : ℝ) T, normX1 (fun ξ : ES => continuousDuhamel ν u u t ξ i) ≤
      ν⁻¹ * ∫ s in Icc (0 : ℝ) T,
        normXm1 (fun ξ : ES => continuousNavierSource u u s ξ i) := by
  have hmT : MeasurableSet (Icc (0 : ℝ) T) := isClosed_Icc.measurableSet
  have hDξae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
      Integrable (fun ξ : ES =>
        ‖ξ‖ * ‖continuousDuhamel ν u u t ξ i‖) := by
    filter_upwards [ae_restrict_mem hmT] with t ht
    exact hDξ t ht
  exact integral_normX1_continuousDuhamel_self_le_source_ae
    u ν T i hν hD0 hDξae hW1 hW hb0 hg hJ

/-- A single complex coordinate is bounded by the Hermitian Euclidean norm. -/
theorem norm_coord_le_complexEuclideanNorm (z : ComplexSpace) (i : Fin 3) :
    ‖z i‖ ≤ complexEuclideanNorm z := by
  calc ‖z i‖ = ‖complexEuclideanPoint z i‖ :=
      congrArg (fun w : ℂ => ‖w‖) (complexEuclideanPoint_apply z i).symm
    _ ≤ ‖complexEuclideanPoint z‖ := PiLp.norm_apply_le (complexEuclideanPoint z) i

