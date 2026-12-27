import Navier.Analysis.ContinuousLeiLinSpace
import Navier.Analysis.ContinuousLeiLinTimeDuhamel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Navier.Analysis.ContinuousLeiLinSelfMapBase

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
/-- The mild self-map `X⁻¹` budget: at every forward time the coordinate
`X⁻¹` mass of `continuousMildImage` is bounded by the datum mass plus `3`
times the time-integrated interpolated mass product — the continuous analogue
of `norm_criticalMildImage_gap_le`. -/
theorem continuousMildImage_coordinateXm1Mass_le
    (ν : ℝ) (hν : 0 < ν) (a : ES -> ComplexSpace)
    (ha : ∀ i : Fin 3, Integrable (fun ξ : ES => ‖ξ‖⁻¹ * ‖a ξ i‖))
    (u : ℝ → ES → ComplexSpace) (t : ℝ) (ht : 0 ≤ t)
    (hd : ∀ i : Fin 3, Integrable (fun ξ : ES =>
        ‖ξ‖⁻¹ * ‖continuousDuhamel ν u u t ξ i‖))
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
    coordinateXm1Mass (continuousMildImage ν hν a u t) ≤
      coordinateXm1Mass a +
        3 * ∫ s in Icc (0 : ℝ) t,
          coordinateXm1Mass (u s) * coordinateX1Mass (u s) := by
  calc coordinateXm1Mass (continuousMildImage ν hν a u t)
      = coordinateXm1Mass (fun ξ : ES =>
          heatVec ν t a ξ + continuousDuhamel ν u u t ξ) := rfl
    _ ≤ coordinateXm1Mass (heatVec ν t a) +
          coordinateXm1Mass (continuousDuhamel ν u u t) :=
        coordinateXm1Mass_add_le (heatVec ν t a) (continuousDuhamel ν u u t)
          (fun i => heatVecXm1Integrable a ha ν t hν ht i) hd
    _ ≤ coordinateXm1Mass a +
          3 * ∫ s in Icc (0 : ℝ) t,
            coordinateXm1Mass (u s) * coordinateX1Mass (u s) :=
        add_le_add (coordinateXm1Mass_heatVec_le a ha ν t hν ht)
          (coordinateXm1Mass_continuousDuhamel_self_le_integral_product
            u ν t hν hb hf hg hb0 hs1 hi hu hu0 hum1 hu1 h0sq hmixed)

/-!
## Spacetime `X¹` budget for the Duhamel term

The continuous substitute for the lattice gap is the output-time heat budget
`integral_normX1_heatMode_le`: integrating the `X¹` mass of the heat mode over
the OUTPUT time costs exactly `ν⁻¹` in the input `X⁻¹` mass.  The Duhamel
term integrates the heat mode in its SOURCE time, so the output-time budget is
transported by a Tonelli swap over the spacetime square: the joint kernel
`kernelFun` below carries the source `X⁻¹`-weight as a `t`-constant factor and
kills the `s > t` half-space by an `ite`, making the swap integrability-free.
-/

/-- The `ofReal`-bridge of a real integral to its `lintegral`, valid without
any integrability hypothesis: the non-integrable case collapses both sides. -/
theorem ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α -> ℝ) (hf : 0 ≤ᵐ[μ] f) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hfi : Integrable f μ
  · exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfi hf).le
  · rw [integral_undef hfi, ENNReal.ofReal_zero]
    positivity

/-- The output-time bracket of the heat kernel: integrating `‖ξ‖ * exp`
over the output horizon `[s, T]` costs `ν⁻¹ ‖ξ‖⁻¹`, uniformly in `s`, `T`. -/
theorem kernel_budget (ξ : ES) (s T ν : ℝ) (hν : 0 < ν) :
    (∫ t in Icc s T, ‖ξ‖ * Real.exp (-(ν * ‖ξ‖ ^ 2 * (t - s)))) ≤ ν⁻¹ * ‖ξ‖⁻¹ := by
  by_cases hr : ‖ξ‖ = 0
  · rw [hr]
    simp
  · have hw : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hr)
    have hc : 0 < ν * ‖ξ‖ ^ 2 := mul_pos hν (pow_pos hw 2)
    by_cases hst : s ≤ T
    · have hts : 0 ≤ T - s := by linarith
      have hstep : (∫ t in Icc s T, ‖ξ‖ * Real.exp (-(ν * ‖ξ‖ ^ 2 * (t - s)))) =
          ‖ξ‖ * ∫ x in Icc (0 : ℝ) (T - s), Real.exp (-(ν * ‖ξ‖ ^ 2 * x)) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst,
          intervalIntegral.integral_comp_sub_right
            (fun x : ℝ => ‖ξ‖ * Real.exp (-(ν * ‖ξ‖ ^ 2 * x))) s,
          sub_self,
          show (fun x : ℝ => ‖ξ‖ * Real.exp (-(ν * ‖ξ‖ ^ 2 * x))) =
              (fun x : ℝ => ‖ξ‖ • Real.exp (-(ν * ‖ξ‖ ^ 2 * x))) by
            ext x; rw [smul_eq_mul],
          intervalIntegral.integral_smul ‖ξ‖, smul_eq_mul,
          intervalIntegral.integral_of_le hts, ← integral_Icc_eq_integral_Ioc]
      rw [hstep, integral_exp_neg_Icc (ν * ‖ξ‖ ^ 2) (T - s) hc hts]
      have hz := heat_budget_pointwise ν ‖ξ‖ 1 (T - s) hν hts hw zero_le_one
      rw [mul_one, mul_one] at hz
      exact hz
    · have hset : Icc s T = ∅ := Icc_eq_empty hst
      have hz : (∫ t in Icc s T, ‖ξ‖ * Real.exp (-(ν * ‖ξ‖ ^ 2 * (t - s)))) = 0 := by
        rw [hset]
        simp
      rw [hz]
      positivity

/-- The coordinate `X¹` weight of the free heat term is integrable whenever
the datum's is: the heat multiplier is bounded by `1` for `t >= 0`. -/
theorem heatVecX1Integrable (a : ES -> ComplexSpace)
    (ha : ∀ i : Fin 3, Integrable (fun ξ : ES => ‖ξ‖ * ‖a ξ i‖))
    (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) (i : Fin 3) :
    Integrable (fun ξ : ES => ‖ξ‖ * ‖heatVec ν t a ξ i‖) := by
  have hw (ξ : ES) : 0 ≤ ‖ξ‖ := norm_nonneg ξ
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
  have hpe (ξ : ES) : ‖ξ‖ * ‖heatVec ν t a ξ i‖ =
      Real.exp (-(ν * ‖ξ‖ ^ 2 * t)) * (‖ξ‖ * ‖a ξ i‖) := by
    show ‖ξ‖ * ‖heatMode ν t (fun ζ : ES => a ζ i) ξ‖ = _
    have h1 : ‖heatMode ν t (fun ζ : ES => a ζ i) ξ‖ =
        Real.exp (-(ν * ‖ξ‖ ^ 2 * t)) * ‖a ξ i‖ := by
      rw [heatMode]
      show ‖((Real.exp (-(ν * ‖ξ‖ ^ 2 * t)) : ℝ) : ℂ) * (fun ζ : ES => a ζ i) ξ‖ = _
      rw [Complex.norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hexp_pos ξ).le]
    rw [h1]
    ring
  have hR : Integrable (fun ξ : ES =>
      Real.exp (-(ν * ‖ξ‖ ^ 2 * t)) * (‖ξ‖ * ‖a ξ i‖)) := by
    refine ⟨hexp_aesm.mul (ha i).aestronglyMeasurable,
      HasFiniteIntegral.mono (ha i).hasFiniteIntegral
        (Eventually.of_forall fun ξ => ?_)⟩
    have hn : 0 ≤ ‖ξ‖ * ‖a ξ i‖ := mul_nonneg (hw ξ) (norm_nonneg _)
    have hn2 : 0 ≤ Real.exp (-(ν * ‖ξ‖ ^ 2 * t)) := (hexp_pos ξ).le
    rw [Real.norm_of_nonneg (mul_nonneg hn2 hn), Real.norm_of_nonneg hn]
    nlinarith [hexp_le ξ]
  exact hR.congr (Eventually.of_forall fun ξ => (hpe ξ).symm)

/-- The Tonelli kernel of the Duhamel `X¹` budget: the source `X⁻¹` weight
as a `t`-constant factor, the heat weight killed off the causal half-space. -/
def kernelFun (u : ℝ -> ES -> ComplexSpace) (i : Fin 3) (ν : ℝ)
    (ξ : ES) (t s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖continuousNavierSource u u s ξ i‖ *
    (if s ≤ t then
      ENNReal.ofReal (‖ξ‖ * Real.exp (-(ν * ‖ξ‖ ^ 2 * (t - s)))) else 0)

