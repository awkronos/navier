import Navier.Analysis.PhysicalPeriodicHighEnergyContinuity
import Navier.Analysis.CriticalMildLocalUniformBootstrap

/-!
# Fully internal positive-time high-energy bootstrap

The local half-generator bound used by the physical high-energy comparison is
already a consequence of the literal mild equation.  This module performs
that substitution.  The resulting estimate has no assumed tail, moment,
mode-sum derivative, or continuity premise.

The chart bound `R` still enters the explicit compact-window budget.  A bound
for `R` depending only on the initial datum and viscosity, uniformly over all
horizons, remains exactly the large-data global-control step.
-/

set_option autoImplicit false

noncomputable section

namespace Navier.Analysis.PhysicalPeriodicHighEnergyBootstrap

open Set Navier
open Navier.Analysis.ComplexLerayNorm
open Navier.Analysis.CriticalMildSeries
open Navier.Analysis.CriticalMildWeightedBanach
open Navier.Analysis.CriticalMildDuhamelBochner
open Navier.Analysis.CriticalMildSelfMap
open Navier.Analysis.CriticalMildLocalUniformBootstrap
open Navier.Analysis.PhysicalPeriodicHighTailFlux
open Navier.Analysis.PhysicalPeriodicHighEnergyContinuity
open Navier.Analysis.PhysicalPeriodicHighEnergyWindow

/-- The literal mild equation supplies the half-generator and continuity
premises for the exact square-root energy comparison. -/
theorem exists_mild_sqrt_highEnergy_explicitBootstrap
    (mu : ℝ) (hmu : 0 < mu) (a0 : WeightedLatticeBanach)
    (ha0 : LatticeDivergenceFree a0)
    (A : ℝ → WeightedLatticeBanach) (hAc : Continuous A)
    (hdiv : ∀ s, LatticeDivergenceFree (A s))
    {R delta T N : ℝ}
    (hR : 0 ≤ R) (hdelta : 0 < delta)
    (hdeltaT : delta ≤ T) (hN : 0 < N)
    (hbound : ∀ s ∈ Ioc (0 : ℝ) T, ‖A s‖ ≤ R)
    (hmild : ∀ s (hs : s ∈ Icc (0 : ℝ) T),
      A s = criticalMildImage mu hmu a0 A hdiv s hs.1) :
    ∃ b0 : ℝ,
      0 < b0 ∧ b0 < delta ∧ delta - b0 ≤ 1 ∧
      Real.sqrt (delta - b0) < b0 ∧
      let H := compactHalfGeneratorBudget mu a0 R delta b0 T
      ∀ t ∈ Icc delta T,
        Real.sqrt (rawHighSpectralEnergy N (A t)) ≤
          Real.exp (-(mu * N ^ 2) * (t - delta)) *
              Real.sqrt (rawHighSpectralEnergy N (A delta)) +
            (4 * R * H / (mu * N ^ 3)) *
              (1 - Real.exp (-(mu * N ^ 2) * (t - delta))) := by
  obtain ⟨b0, hb0, hb0delta, hunit, hinterior, _hbudget, huniform⟩ :=
    exists_uniform_halfGenerator_on_compactPositiveInterval
      mu hmu a0 ha0 A hAc hdiv hR hdelta hdeltaT hbound hmild
  refine ⟨b0, hb0, hb0delta, hunit, hinterior, ?_⟩
  exact mild_sqrt_highEnergy_le_damped_window
    mu hmu a0 ha0 A hAc hdiv hR hdelta hdeltaT hN hbound hmild
      (fun s hs => (huniform s hs).1)
      (fun s hs => (huniform s hs).2.2.2.2.2)
      (continuousOn_rawHighSpectralEnergy_comp N A hAc (Icc delta T))

/-- Fully internal high-frequency energy decay on a compact positive-time
window. The source comparison takes the minimum of the original cutoff
bound and the stronger bound from the retained high-output coefficient. -/
theorem exists_mild_highEnergy_decay_add_explicitBootstrap_min
    (mu : ℝ) (hmu : 0 < mu) (a0 : WeightedLatticeBanach)
    (ha0 : LatticeDivergenceFree a0)
    (A : ℝ → WeightedLatticeBanach) (hAc : Continuous A)
    (hdiv : ∀ s, LatticeDivergenceFree (A s))
    {R delta T N : ℝ}
    (hR : 0 ≤ R) (hdelta : 0 < delta)
    (hdeltaT : delta ≤ T) (hN : 0 < N)
    (hbound : ∀ s ∈ Ioc (0 : ℝ) T, ‖A s‖ ≤ R)
    (hmild : ∀ s (hs : s ∈ Icc (0 : ℝ) T),
      A s = criticalMildImage mu hmu a0 A hdiv s hs.1) :
    ∃ b0 : ℝ,
      0 < b0 ∧ b0 < delta ∧ delta - b0 ≤ 1 ∧
      Real.sqrt (delta - b0) < b0 ∧
      let H := compactHalfGeneratorBudget mu a0 R delta b0 T
      ∀ t ∈ Icc delta T,
        rawHighSpectralEnergy N (A t) ≤
          Real.exp (-(2 * mu * N ^ 2) * (t - delta)) *
              rawHighSpectralEnergy N (A delta) +
            min (4 * R ^ 2 * H / (mu * N ^ 3))
              (4 * R * H ^ 2 / (mu * N ^ 4 * (1 + N))) := by
  obtain ⟨b0, hb0, hb0delta, hunit, hinterior, hbudget, huniform⟩ :=
    exists_uniform_halfGenerator_on_compactPositiveInterval
      mu hmu a0 ha0 A hAc hdiv hR hdelta hdeltaT hbound hmild
  refine ⟨b0, hb0, hb0delta, hunit, hinterior, ?_⟩
  let H := compactHalfGeneratorBudget mu a0 R delta b0 T
  let c := 2 * mu * N ^ 2
  let B₁ := (8 / N) * R ^ 2 * H
  let B₂ := (8 / (N ^ 2 * (1 + N))) * R * H ^ 2
  have hH : 0 ≤ H := hbudget
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  change ∀ t ∈ Icc delta T,
    rawHighSpectralEnergy N (A t) ≤
      Real.exp (-c * (t - delta)) * rawHighSpectralEnergy N (A delta) +
        min (4 * R ^ 2 * H / (mu * N ^ 3)) (4 * R * H ^ 2 / (mu * N ^ 4 * (1 + N)))
  intro t ht
  have h := mild_highEnergy_le_damped_window_min
    mu hmu a0 ha0 A hAc hdiv hR hdelta hdeltaT hN hbound hmild
      (fun s hs => (huniform s hs).1)
      (fun s hs => (huniform s hs).2.2.2.2.2)
      (continuousOn_rawHighSpectralEnergy_comp N A hAc (Icc delta T)) t ht
  have hfactor : 1 - Real.exp (-c * (t - delta)) ≤ 1 :=
    sub_le_self 1 (Real.exp_pos _).le
  have hdrop := mul_le_of_le_one_right (div_nonneg (le_min hB₁ hB₂) hc) hfactor
  have h₁ : B₁ / c = 4 * R ^ 2 * H / (mu * N ^ 3) := by
    dsimp [B₁, c]
    field_simp [hN.ne', hmu.ne']
    <;> ring
  have h₂ : B₂ / c = 4 * R * H ^ 2 / (mu * N ^ 4 * (1 + N)) := by
    dsimp [B₂, c]
    have hsum : (1 + N) ≠ 0 := by linarith
    field_simp [hN.ne', hmu.ne', hsum]
    <;> ring
  have hs : min B₁ B₂ / c ≤
      min (4 * R ^ 2 * H / (mu * N ^ 3)) (4 * R * H ^ 2 / (mu * N ^ 4 * (1 + N))) :=
    le_min ((div_le_div_of_nonneg_right (min_le_left B₁ B₂) hc).trans_eq h₁)
      ((div_le_div_of_nonneg_right (min_le_right B₁ B₂) hc).trans_eq h₂)
  exact h.trans (add_le_add_right (hdrop.trans hs) _)

/-- Fully internal high-frequency energy decay on a compact positive-time
window.  The half-generator constant is the repository's explicit bootstrap
budget, derived from the actual mild path. -/
theorem exists_mild_highEnergy_decay_add_explicitBootstrap
    (mu : ℝ) (hmu : 0 < mu) (a0 : WeightedLatticeBanach)
    (ha0 : LatticeDivergenceFree a0)
    (A : ℝ → WeightedLatticeBanach) (hAc : Continuous A)
    (hdiv : ∀ s, LatticeDivergenceFree (A s))
    {R delta T N : ℝ}
    (hR : 0 ≤ R) (hdelta : 0 < delta)
    (hdeltaT : delta ≤ T) (hN : 0 < N)
    (hbound : ∀ s ∈ Ioc (0 : ℝ) T, ‖A s‖ ≤ R)
    (hmild : ∀ s (hs : s ∈ Icc (0 : ℝ) T),
      A s = criticalMildImage mu hmu a0 A hdiv s hs.1) :
    ∃ b0 : ℝ,
      0 < b0 ∧ b0 < delta ∧ delta - b0 ≤ 1 ∧
      Real.sqrt (delta - b0) < b0 ∧
      ∀ t ∈ Icc delta T,
        rawHighSpectralEnergy N (A t) ≤
          Real.exp (-(2 * mu * N ^ 2) * (t - delta)) *
              rawHighSpectralEnergy N (A delta) +
            4 * R ^ 2 *
                compactHalfGeneratorBudget mu a0 R delta b0 T /
              (mu * N ^ 3) := by
  obtain ⟨b0, hb0, hb0delta, hunit, hinterior, hdecay⟩ :=
    exists_mild_highEnergy_decay_add_explicitBootstrap_min
      mu hmu a0 ha0 A hAc hdiv hR hdelta hdeltaT hN hbound hmild
  refine ⟨b0, hb0, hb0delta, hunit, hinterior, ?_⟩
  intro t ht
  exact (hdecay t ht).trans (add_le_add_right (min_le_left _ _) _)

end Navier.Analysis.PhysicalPeriodicHighEnergyBootstrap
