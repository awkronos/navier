import Navier.Analysis.ContinuousLeiLinSpace
import Navier.Analysis.ContinuousLeiLinTimeDuhamel
import Navier.Analysis.ContinuousLeiLinDissipation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Navier.Analysis.ContinuousLeiLinSelfMap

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
-- Axiom audit for the public API of this module.
#print axioms normXm1_add_le
#print axioms normX1_add_le
#print axioms coordinateXm1Mass_add_le
#print axioms coordinateX1Mass_add_le
#print axioms continuousMildImage_coord_apply
#print axioms coordinateXm1Mass_continuousDuhamel_self_le_integral_product
#print axioms continuousMildImage_coordinateXm1Mass_le
#print axioms integral_normX1_continuousDuhamel_self_le_source_ae
#print axioms integral_normX1_continuousDuhamel_self_le_source
#print axioms integral_coordinateX1Mass_continuousDuhamel_self_le_integral_product_ae
#print axioms integral_coordinateX1Mass_continuousDuhamel_self_le_integral_product
#print axioms integral_coordinateX1Mass_continuousMildImage_le_ae
#print axioms integral_coordinateX1Mass_continuousMildImage_le
#print axioms continuousMildImage_self_map_ball
#print axioms continuousMildImage_self_map_ball_twoR
#print axioms continuousNavierSource_self_sub_self
#print axioms continuousDuhamel_self_sub_self
#print axioms coordinateXm1Mass_continuousDuhamel_le_integral_X0_product
#print axioms continuousMildImage_sub_coordinateXm1Mass_le
#print axioms coordinateXm1Mass_continuousDuhamel_le_sqrt_product_X0_sq
#print axioms sqrt_X0_sq_le_sqrt_Xm1_mul_X1
#print axioms continuousMildImage_sub_coordinateXm1Mass_le_ball_modulus
