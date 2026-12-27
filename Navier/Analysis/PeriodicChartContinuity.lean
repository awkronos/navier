import Navier.Construction.PeriodicIntegration
import Mathlib.Tactic.Ring

/-!
# Charted scalar current continuity on Navier's periodic carrier

A flux is an input to a continuity law, not a consequence of observing a velocity
or of borrowing Lie terminology.  This file proves the exact defect caused by
spatially weighting a conserved/source-driven density on the existing unit torus.
-/

open Set
open scoped BigOperators

noncomputable section
namespace Navier.Analysis.PeriodicChartContinuity

open Navier.Construction.ProblemStatement
open Navier.Construction.PeriodicIntegration

def fluxDivergence (J : Fin 3 → Space → ℝ) (x : Space) : ℝ :=
  ∑ i, spatialPartial i (J i) x

def chartFlux (w : Space → ℝ) (J : Fin 3 → Space → ℝ) (x : Space) : ℝ :=
  ∑ i, J i x * spatialPartial i w x

theorem continuous_fluxDivergence {J : Fin 3 → Space → ℝ}
    (hJ : ∀ i, ContDiff ℝ 1 (J i)) : Continuous (fluxDivergence J) :=
  continuous_finsetSum _ (fun i _ => continuous_partial (hJ i) i)

theorem continuous_chartFlux {w : Space → ℝ} {J : Fin 3 → Space → ℝ}
    (hw : ContDiff ℝ 1 w) (hJ : ∀ i, ContDiff ℝ 1 (J i)) :
    Continuous (chartFlux w J) :=
  continuous_finsetSum _ (fun i _ => (hJ i).continuous.mul (continuous_partial hw i))

/-- Flux leaving each periodic face is re-entry through the opposite face. -/
theorem cubeIntegral_fluxDivergence_eq_zero {J : Fin 3 → Space → ℝ}
    (hJ : ∀ i, ContDiff ℝ 1 (J i)) (hpJ : ∀ i, UnitPeriods (J i)) :
    cubeIntegral (fluxDivergence J) = 0 := by
  unfold fluxDivergence
  rw [cubeIntegral_sum Finset.univ _ (fun i _ => continuous_partial (hJ i) i)]
  simp only [cubeIntegral_partial_eq_zero (hJ _) (hpJ _), Finset.sum_const_zero]

/-- Exact adjoint: carrying a spatial chart through divergence leaves only
the pairing of the flux with the chart's gradient. -/
theorem weighted_flux_divergence_exact {w : Space → ℝ} {J : Fin 3 → Space → ℝ}
    (hw : ContDiff ℝ 1 w) (hpw : UnitPeriods w)
    (hJ : ∀ i, ContDiff ℝ 1 (J i)) (hpJ : ∀ i, UnitPeriods (J i)) :
    cubeIntegral (fun x => w x * fluxDivergence J x) = -cubeIntegral (chartFlux w J) := by
  unfold fluxDivergence chartFlux
  simp_rw [Finset.mul_sum]
  rw [cubeIntegral_sum Finset.univ (fun i x => w x * spatialPartial i (J i) x)
      (fun i _ => hw.continuous.mul (continuous_partial (hJ i) i)),
    cubeIntegral_sum Finset.univ (fun i x => J i x * spatialPartial i w x)
      (fun i _ => (hJ i).continuous.mul (continuous_partial hw i))]
  simp only [cubeIntegral_mul_partial hw (hJ _) hpw (hpJ _), Finset.sum_neg_distrib]

/-- Actual time derivative of the charted mass.  Smoothness and continuity are
explicit; at a time slice, continuity is `rhoDot + div J = source`. -/
theorem charted_charge_rate {I : Set ℝ} {rho rhoDot : ℝ × Space → ℝ}
    (hI : IsOpen I) (hr : ContinuousOn rho (I ×ˢ univ))
    (hrd : ContinuousOn rhoDot (I ×ˢ univ))
    (hd : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => rho (s, x)) (rhoDot (t, x)) t)
    {t : ℝ} (ht : t ∈ I) {w source : Space → ℝ} {J : Fin 3 → Space → ℝ}
    (hw : ContDiff ℝ 1 w) (hpw : UnitPeriods w)
    (hJ : ∀ i, ContDiff ℝ 1 (J i)) (hpJ : ∀ i, UnitPeriods (J i))
    (hs : Continuous source)
    (continuity : ∀ x, rhoDot (t, x) + fluxDivergence J x = source x) :
    HasDerivAt (fun s => cubeIntegral (fun x => w x * rho (s, x)))
      (cubeIntegral (fun x => w x * source x) + cubeIntegral (chartFlux w J)) t := by
  have hwProd : ContinuousOn (fun y : ℝ × Space => w y.2) (I ×ˢ univ) :=
    (hw.continuous.comp continuous_snd).continuousOn
  have hrate : HasDerivAt (fun s => cubeIntegral (fun x => w x * rho (s, x)))
      (cubeIntegral (fun x => w x * rhoDot (t, x))) t :=
    hasDerivAt_cubeIntegral_of_hasDerivAt hI
    (hwProd.mul hr) (hwProd.mul hrd) (fun s hsi x => (hd s hsi x).const_mul (w x)) ht
  have hEq : (fun x => w x * rhoDot (t, x)) =
      (fun x => w x * source x - w x * fluxDivergence J x) := by
    funext x
    rw [← continuity x]
    ring
  have hS : Continuous (fun x => w x * source x) := hw.continuous.mul hs
  have hF : Continuous (fun x => w x * fluxDivergence J x) :=
    hw.continuous.mul (continuous_fluxDivergence hJ)
  rw [hEq, cubeIntegral_sub hS hF,
    weighted_flux_divergence_exact hw hpw hJ hpJ, sub_neg_eq_add] at hrate
  exact hrate

/-- Full unweighted charge has no advective loss on the torus. -/
theorem total_charge_rate {I : Set ℝ} {rho rhoDot : ℝ × Space → ℝ}
    (hI : IsOpen I) (hr : ContinuousOn rho (I ×ˢ univ))
    (hrd : ContinuousOn rhoDot (I ×ˢ univ))
    (hd : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => rho (s, x)) (rhoDot (t, x)) t)
    {t : ℝ} (ht : t ∈ I) {source : Space → ℝ} {J : Fin 3 → Space → ℝ}
    (hJ : ∀ i, ContDiff ℝ 1 (J i)) (hpJ : ∀ i, UnitPeriods (J i))
    (hs : Continuous source)
    (continuity : ∀ x, rhoDot (t, x) + fluxDivergence J x = source x) :
    HasDerivAt (fun s => cubeIntegral (fun x => rho (s, x))) (cubeIntegral source) t := by
  have hrate := hasDerivAt_cubeIntegral_of_hasDerivAt hI hr hrd hd ht
  have hEq : (fun x => rhoDot (t, x)) = (fun x => source x - fluxDivergence J x) :=
    funext (fun x => eq_sub_of_add_eq (continuity x))
  rw [hEq, cubeIntegral_sub hs (continuous_fluxDivergence hJ),
    cubeIntegral_fluxDivergence_eq_zero hJ hpJ, sub_zero] at hrate
  exact hrate

/-- Sharp pointwise budget: if every chart derivative is at most d in
absolute value, leakage is at most d times the coordinate L1 flux. -/
theorem abs_chartFlux_le {w : Space → ℝ} {J : Fin 3 → Space → ℝ} {x : Space}
    {d : ℝ} (hsize : ∀ i, |spatialPartial i w x| ≤ d) :
    |chartFlux w J x| ≤ d * ∑ i, |J i x| := by
  unfold chartFlux
  calc
    |∑ i, J i x * spatialPartial i w x| ≤
      ∑ i, |J i x * spatialPartial i w x| :=
        Finset.abs_sum_le_sum_abs (fun i => J i x * spatialPartial i w x) _
    _ ≤ ∑ i, |J i x| * d :=
      Finset.sum_le_sum (fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsize i) (abs_nonneg _))
    _ = d * ∑ i, |J i x| := by rw [← Finset.sum_mul, mul_comm]

/-- The same bound integrated over the actual periodic cube. -/
theorem abs_cubeIntegral_chartFlux_le {w : Space → ℝ} {J : Fin 3 → Space → ℝ}
    (hw : ContDiff ℝ 1 w) (hJ : ∀ i, ContDiff ℝ 1 (J i))
    {d : ℝ} (hsize : ∀ x i, |spatialPartial i w x| ≤ d) :
    |cubeIntegral (chartFlux w J)| ≤ cubeIntegral (fun x => d * ∑ i, |J i x|) := by
  have hf := continuous_chartFlux hw hJ
  have hg : Continuous (fun x => d * ∑ i, |J i x|) :=
    have hsum : Continuous (fun x => ∑ i, |J i x|) :=
      continuous_finsetSum (f := fun i x => |J i x|) _ (fun i _ => (hJ i).continuous.abs)
    continuous_const.mul hsum
  have hup := cubeIntegral_mono hf hg (fun x => (abs_le.mp (abs_chartFlux_le (hsize x))).2)
  have hneg : Continuous (fun x => -(d * ∑ i, |J i x|)) := hg.neg
  have hlo := cubeIntegral_mono hneg hf (fun x => (abs_le.mp (abs_chartFlux_le (hsize x))).1)
  rw [cubeIntegral_neg] at hlo
  exact abs_le.mpr ⟨hlo, hup⟩

/-- The advective part of the current is rho times the actual Navier
velocity.  Its divergence also has a compressibility term before div u = 0. -/
theorem advective_flux_divergence {rho : Space → ℝ} {u : VelocityField} {t : ℝ}
    (hr : ContDiff ℝ 1 rho) (hu : ContDiff ℝ 1 (fun x : Space => u (t, x)))
    (x : Space) :
    fluxDivergence (fun i y => rho y * u (t, y) i) x =
      rho x * spatialDivergence u t x +
        ∑ i, u (t, x) i * spatialPartial i rho x := by
  have hc (i : Fin 3) : ContDiff ℝ 1 (fun y => u (t, y) i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hu
  have hdu (i : Fin 3) :
      spatialPartial i (fun y => u (t, y) i) x =
        (spatialDerivative u t x (coordinateVector i)) i := by
    have h := ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x
      ((hu.differentiable (by norm_num) x).hasFDerivAt)).fderiv
    unfold spatialPartial spatialDerivative
    change fderiv ℝ ((EuclideanSpace.proj i : Space →L[ℝ] ℝ) ∘ (fun y => u (t, y)))
      x (coordinateVector i) = (fderiv ℝ (fun y => u (t, y)) x (coordinateVector i)) i
    rw [h]
    rfl
  unfold fluxDivergence spatialDivergence
  simp_rw [partial_mul hr (hc _) _ _, hdu, Finset.sum_add_distrib, Finset.mul_sum]

/-- Incompressibility eliminates that term, not the current itself. -/
theorem incompressible_advective_flux {rho : Space → ℝ} {u : VelocityField} {t : ℝ}
    (hr : ContDiff ℝ 1 rho) (hu : ContDiff ℝ 1 (fun x : Space => u (t, x)))
    (x : Space) (hdiv : spatialDivergence u t x = 0) :
    fluxDivergence (fun i y => rho y * u (t, y) i) x =
        ∑ i, u (t, x) i * spatialPartial i rho x := by
  rw [advective_flux_divergence hr hu x, hdiv, mul_zero, zero_add]

end Navier.Analysis.PeriodicChartContinuity

#print axioms Navier.Analysis.PeriodicChartContinuity.continuous_fluxDivergence
#print axioms Navier.Analysis.PeriodicChartContinuity.continuous_chartFlux
#print axioms Navier.Analysis.PeriodicChartContinuity.cubeIntegral_fluxDivergence_eq_zero
#print axioms Navier.Analysis.PeriodicChartContinuity.weighted_flux_divergence_exact
#print axioms Navier.Analysis.PeriodicChartContinuity.charted_charge_rate
#print axioms Navier.Analysis.PeriodicChartContinuity.total_charge_rate
#print axioms Navier.Analysis.PeriodicChartContinuity.abs_chartFlux_le

#print axioms Navier.Analysis.PeriodicChartContinuity.abs_cubeIntegral_chartFlux_le
#print axioms Navier.Analysis.PeriodicChartContinuity.advective_flux_divergence
#print axioms Navier.Analysis.PeriodicChartContinuity.incompressible_advective_flux
