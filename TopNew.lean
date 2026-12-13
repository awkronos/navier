import Navier.Analysis.ContinuousLeiLinSpace
import Navier.Analysis.ContinuousLeiLinTimeDuhamel
import Navier.Analysis.ContinuousLeiLinDissipation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Navier.Analysis.ContinuousLeiLinSelfMapTop2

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
variable (ν : ℝ) (hν : 0 < ν) (a : ES -> ComplexSpace)

variable (u v : ℝ -> ES -> ComplexSpace) (R t : ℝ) (hR : 0 <= R)

variable (hpol : ∀ i : Fin 3, ∀ ξ : ES, ∀ s ∈ Icc (0 : ℝ) t,
        continuousNavierSource u u s ξ i - continuousNavierSource v v s ξ i =
          continuousNavierSource (u - v) u s ξ i +
            continuousNavierSource v (u - v) s ξ i)

variable (huv : ∀ i : Fin 3, ∀ ξ : ES, Integrable (fun s : ℝ =>
        heatMode ν (t - s) (fun ζ : ES => continuousNavierSource u u s ζ i) ξ)
        (volume.restrict (Icc (0 : ℝ) t)))

variable (hvv : ∀ i : Fin 3, ∀ ξ : ES, Integrable (fun s : ℝ =>
        heatMode ν (t - s) (fun ζ : ES => continuousNavierSource v v s ζ i) ξ)
        (volume.restrict (Icc (0 : ℝ) t)))

variable (hwu : ∀ i : Fin 3, ∀ ξ : ES, Integrable (fun s : ℝ =>
        heatMode ν (t - s) (fun ζ : ES =>
          continuousNavierSource (u - v) u s ζ i) ξ)
        (volume.restrict (Icc (0 : ℝ) t)))

variable (hvw : ∀ i : Fin 3, ∀ ξ : ES, Integrable (fun s : ℝ =>
        heatMode ν (t - s) (fun ζ : ES =>
          continuousNavierSource v (u - v) s ζ i) ξ)
        (volume.restrict (Icc (0 : ℝ) t)))

variable (hDwu : ∀ i : Fin 3, Integrable (fun ξ : ES =>
        ‖ξ‖⁻¹ * ‖continuousDuhamel ν (u - v) u t ξ i‖))

variable (hDvw : ∀ i : Fin 3, Integrable (fun ξ : ES =>
        ‖ξ‖⁻¹ * ‖continuousDuhamel ν v (u - v) t ξ i‖))

variable (hmw : ∀ r j, AEStronglyMeasurable (fun η : ES => (u - v) r η j))

variable (hmw0 : ∀ r j, Integrable (fun η : ES => ‖(u - v) r η j‖))

variable (hmu : ∀ r j, AEStronglyMeasurable (fun η : ES => u r η j))

variable (hmu0 : ∀ r j, Integrable (fun η : ES => ‖u r η j‖))

variable (hmv : ∀ r j, AEStronglyMeasurable (fun η : ES => v r η j))

variable (hmv0 : ∀ r j, Integrable (fun η : ES => ‖v r η j‖))

variable (hw2 : Integrable (fun s : ℝ => coordinateX0Mass ((u - v) s) ^ 2)
        (volume.restrict (Icc (0 : ℝ) t)))

variable (hu2 : Integrable (fun s : ℝ => coordinateX0Mass (u s) ^ 2)
        (volume.restrict (Icc (0 : ℝ) t)))

variable (hv2 : Integrable (fun s : ℝ => coordinateX0Mass (v s) ^ 2)
        (volume.restrict (Icc (0 : ℝ) t)))

variable (hbWU : ∀ i : Fin 3, Integrable (fun p : ES × ℝ =>
        (‖p.1‖⁻¹ : ℝ) • heatMode ν (t - p.2)
          (fun ζ : ES => continuousNavierSource (u - v) u p.2 ζ i) p.1)
        (volume.prod (volume.restrict (Icc (0 : ℝ) t))))

variable (hfWU : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (heatMode ν (t - s)
          (fun ζ : ES => continuousNavierSource (u - v) u s ζ i)))
        (volume.restrict (Icc (0 : ℝ) t)))

variable (hgWU : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (fun ζ : ES => continuousNavierSource (u - v) u s ζ i))
        (volume.restrict (Icc (0 : ℝ) t)))

variable (hb0WU : ∀ s ∈ Icc (0 : ℝ) t, ∀ i : Fin 3,
        Integrable (fun ξ : ES =>
          ‖ξ‖⁻¹ * ‖continuousNavierSource (u - v) u s ξ i‖))

variable (hs1WU : ∀ s ∈ Icc (0 : ℝ) t, Integrable (fun ξ : ES => ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource (u - v) u s ξ)))

variable (hiWU : Integrable (fun s : ℝ => ∫ ξ : ES, ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource (u - v) u s ξ))
        (volume.restrict (Icc (0 : ℝ) t)))

variable (hprodWU : IntegrableOn (fun r =>
        coordinateX0Mass ((u - v) r) * coordinateX0Mass (u r)) (Icc (0 : ℝ) t))

variable (hbVW : ∀ i : Fin 3, Integrable (fun p : ES × ℝ =>
        (‖p.1‖⁻¹ : ℝ) • heatMode ν (t - p.2)
          (fun ζ : ES => continuousNavierSource v (u - v) p.2 ζ i) p.1)
        (volume.prod (volume.restrict (Icc (0 : ℝ) t))))

variable (hfVW : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (heatMode ν (t - s)
          (fun ζ : ES => continuousNavierSource v (u - v) s ζ i)))
        (volume.restrict (Icc (0 : ℝ) t)))

variable (hgVW : ∀ i : Fin 3, Integrable (fun s : ℝ =>
        normXm1 (fun ζ : ES => continuousNavierSource v (u - v) s ζ i))
        (volume.restrict (Icc (0 : ℝ) t)))

variable (hb0VW : ∀ s ∈ Icc (0 : ℝ) t, ∀ i : Fin 3,
        Integrable (fun ξ : ES =>
          ‖ξ‖⁻¹ * ‖continuousNavierSource v (u - v) s ξ i‖))

variable (hs1VW : ∀ s ∈ Icc (0 : ℝ) t, Integrable (fun ξ : ES => ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource v (u - v) s ξ)))

variable (hiVW : Integrable (fun s : ℝ => ∫ ξ : ES, ‖ξ‖⁻¹ *
        complexEuclideanNorm (continuousNavierSource v (u - v) s ξ))
        (volume.restrict (Icc (0 : ℝ) t)))

variable (hprodVW : IntegrableOn (fun r =>
        coordinateX0Mass (v r) * coordinateX0Mass ((u - v) r)) (Icc (0 : ℝ) t))

variable (wXm1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖(u - v) r η j‖))

variable (wX1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖(u - v) r η j‖))

variable (hmixedW : Integrable (fun s : ℝ =>
        coordinateXm1Mass ((u - v) s) * coordinateX1Mass ((u - v) s))
        (volume.restrict (Icc (0 : ℝ) t)))

variable (uXm1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖u r η j‖))

variable (uX1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖u r η j‖))

variable (hmixedU : Integrable (fun s : ℝ =>
        coordinateXm1Mass (u s) * coordinateX1Mass (u s))
        (volume.restrict (Icc (0 : ℝ) t)))

variable (vXm1 : ∀ r j, Integrable (fun η : ES => ‖η‖⁻¹ * ‖v r η j‖))

variable (vX1 : ∀ r j, Integrable (fun η : ES => ‖η‖ * ‖v r η j‖))

variable (hmixedV : Integrable (fun s : ℝ =>
        coordinateXm1Mass (v s) * coordinateX1Mass (v s))
        (volume.restrict (Icc (0 : ℝ) t)))

variable (huXm1 : ∀ s ∈ Icc (0 : ℝ) t, coordinateXm1Mass (u s) <= 2 * R)

variable (huX1int : Integrable (fun s : ℝ => coordinateX1Mass (u s))
        (volume.restrict (Icc (0 : ℝ) t)))

variable (huX1 : ∫ s in Icc (0 : ℝ) t, coordinateX1Mass (u s) <= 2 * ν⁻¹ * R)

variable (hvXm1 : ∀ s ∈ Icc (0 : ℝ) t, coordinateXm1Mass (v s) <= 2 * R)

variable (hvX1int : Integrable (fun s : ℝ => coordinateX1Mass (v s))
        (volume.restrict (Icc (0 : ℝ) t)))

variable (hvX1 : ∫ s in Icc (0 : ℝ) t, coordinateX1Mass (v s) <= 2 * ν⁻¹ * R)
/-- Proof-extraction helpers for
`continuousMildImage_sub_coordinateXm1Mass_le_ball_modulus`: each `have`-block of
the main proof is factored into its own declaration so the final theorem
elaborates only the short delegation `exact` (the 47-binder statement alone
elaborates under the fixed budget; the ball-modulus applications are the
expensive part and live here, one per declaration). The types are inferred
from the applications themselves, so no statement text is restated. -/
private def hDwuP_aux := ball_modulus_duhamel_w ν t hν u v hbWU hfWU hgWU hb0WU hs1WU hiWU hmw hmu hmw0 hmu0 hprodWU hw2 hu2
private def hDvwP_aux := ball_modulus_duhamel_v ν t hν u v hbVW hfVW hgVW hb0VW hs1VW hiVW hmv hmw hmv0 hmw0 hprodVW hv2 hw2
private def hsqrt_aux := ball_modulus_sqrt_bounds ν hν u v R t hR wXm1 wX1 hmixedW uXm1 uX1 hmixedU vXm1 vX1 hmixedV huXm1 huX1int huX1 hvXm1 hvX1int hvX1 (Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateXm1Mass ((u - v) s) * coordinateX1Mass ((u - v) s))) (2 * R * Real.sqrt ν⁻¹) rfl rfl
private def hbb_aux := ball_modulus_b_bounds ν t u v (Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateXm1Mass ((u - v) s) * coordinateX1Mass ((u - v) s))) (2 * R * Real.sqrt ν⁻¹) (hsqrt_aux ν hν u v R t hR wXm1 wX1 hmixedW uXm1 uX1 hmixedU vXm1 vX1 hmixedV huXm1 huX1int huX1 hvXm1 hvX1int hvX1).1 (hsqrt_aux ν hν u v R t hR wXm1 wX1 hmixedW uXm1 uX1 hmixedU vXm1 vX1 hmixedV huXm1 huX1int huX1 hvXm1 hvX1int hvX1).2.1 (hsqrt_aux ν hν u v R t hR wXm1 wX1 hmixedW uXm1 uX1 hmixedU vXm1 vX1 hmixedV huXm1 huX1int huX1 hvXm1 hvX1int hvX1).2.2 (hDwuP_aux ν hν u v t hmw hmw0 hmu hmu0 hw2 hu2 hbWU hfWU hgWU hb0WU hs1WU hiWU hprodWU) (hDvwP_aux ν hν u v t hmw hmw0 hmv hmv0 hw2 hv2 hbVW hfVW hgVW hb0VW hs1VW hiVW hprodVW)
private def hsum_aux := ball_modulus_sum ν R t u v (Real.sqrt (∫ s in Icc (0 : ℝ) t, coordinateXm1Mass ((u - v) s) * coordinateX1Mass ((u - v) s))) (2 * R * Real.sqrt ν⁻¹) rfl rfl

include ν hν a u v R t hR hpol huv hvv hwu hvw hDwu hDvw hmw hmw0 hmu hmu0 hmv hmv0 hw2 hu2 hv2 hbWU hfWU hgWU hb0WU hs1WU hiWU hprodWU hbVW hfVW hgVW hb0VW hs1VW hiVW hprodVW wXm1 wX1 hmixedW uXm1 uX1 hmixedU vXm1 vX1 hmixedV huXm1 huX1int huX1 hvXm1 hvX1int hvX1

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

theorem continuousMildImage_sub_coordinateXm1Mass_le_ball_modulus :
    coordinateXm1Mass (fun ξ : ES =>
        continuousMildImage ν hν a u t ξ - continuousMildImage ν hν a v t ξ) <=
      12 * Real.sqrt ν⁻¹ * R *
        Real.sqrt (∫ s in Icc (0 : ℝ) t,
          coordinateXm1Mass ((u - v) s) * coordinateX1Mass ((u - v) s)) := by
  exact (continuousMildImage_sub_coordinateXm1Mass_le ν hν a u v t hpol huv hvv hwu hvw hDwu hDvw).trans ((add_le_add (hbb_aux ν hν u v R t hR hmw hmw0 hmu hmu0 hmv hmv0 hw2 hu2 hv2 hbWU hfWU hgWU hb0WU hs1WU hiWU hprodWU hbVW hfVW hgVW hb0VW hs1VW hiVW hprodVW wXm1 wX1 hmixedW uXm1 uX1 hmixedU vXm1 vX1 hmixedV huXm1 huX1int huX1 hvXm1 hvX1int hvX1).1 (hbb_aux ν hν u v R t hR hmw hmw0 hmu hmu0 hmv hmv0 hw2 hu2 hv2 hbWU hfWU hgWU hb0WU hs1WU hiWU hprodWU hbVW hfVW hgVW hb0VW hs1VW hiVW hprodVW wXm1 wX1 hmixedW uXm1 uX1 hmixedU vXm1 vX1 hmixedV huXm1 huX1int huX1 hvXm1 hvX1int hvX1).2).trans (hsum_aux ν u v R t).le)
