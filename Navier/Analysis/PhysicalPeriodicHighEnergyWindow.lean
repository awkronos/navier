import Navier.Analysis.PhysicalPeriodicEnergyBalance
import Navier.Analysis.PhysicalPeriodicTailMomentControl

/-!
# Quantitative high-frequency energy on a positive-time mild window

This module consumes the actual countable Fourier energy derivative and the
physical high-tail flux estimate.  On any positive-time window where the
completed-carrier norm and half-generator moment have common bounds, high
energy decays toward an explicit cutoff-dependent equilibrium.

The result is a genuine trajectory estimate, rather than a static frequency
split.  Its constants still depend on the chosen finite window through the
available carrier and moment bounds.  Making those constants depend only on
the datum and viscosity, uniformly over all future windows, is the remaining
global periodic control problem.
-/

set_option autoImplicit false

noncomputable section

namespace Navier.Analysis.PhysicalPeriodicHighEnergyWindow

open Set Navier
open Navier.Analysis.ComplexLerayNorm
open Navier.Analysis.CriticalMildSeries
open Navier.Analysis.CriticalMildWeightedBanach
open Navier.Analysis.CriticalMildDuhamelBochner
open Navier.Analysis.CriticalMildSelfMap
open Navier.Analysis.CriticalMildHeatFlowLinear
open Navier.Analysis.CriticalMildWeightedSpace
open Navier.Analysis.LeiLinCoerciveTerminal
open Navier.Analysis.PeriodicGlobalCriticalControl
open Navier.Analysis.PhysicalPeriodicEnergyEvolution
open Navier.Analysis.PhysicalPeriodicHighTailFlux
open Navier.Analysis.PhysicalPeriodicEnergyBalance
open Navier.Analysis.PhysicalPeriodicTailMomentControl

/-- Damped affine comparison on an arbitrary compact interval. -/
theorem damped_affine_apriori_Icc
    {Y Y' : ℝ → ℝ} {c B a b : ℝ}
    (hab : a ≤ b) (hc : 0 < c)
    (hYc : ContinuousOn Y (Icc a b))
    (hYderiv : ∀ t ∈ Ioo a b, HasDerivAt Y (Y' t) t)
    (hbound : ∀ t ∈ Ioo a b, Y' t ≤ -c * Y t + B) :
    ∀ t ∈ Icc a b,
      Y t ≤ Real.exp (-c * (t - a)) * Y a +
        (B / c) * (1 - Real.exp (-c * (t - a))) := by
  let q : ℝ := B / c
  let W : ℝ → ℝ := fun t => (Y t - q) * Real.exp (c * t)
  have hWc : ContinuousOn W (Icc a b) := by
    exact hYc.sub continuousOn_const |>.mul
      ((continuousOn_const.mul continuousOn_id).rexp)
  have hWd : ∀ t ∈ Ioo a b,
      HasDerivAt W ((Y' t + c * (Y t - q)) * Real.exp (c * t)) t := by
    intro t ht
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (c * r))
        (c * Real.exp (c * t)) t := by
      simpa only [id_eq, mul_one, mul_comm] using
        ((hasDerivAt_id t).const_mul c).exp
    have hprod := ((hYderiv t ht).sub_const q).mul hexp
    change HasDerivAt (fun r => (Y r - q) * Real.exp (c * r))
      ((Y' t + c * (Y t - q)) * Real.exp (c * t)) t
    exact hprod.congr_deriv (by ring)
  have hWanti : AntitoneOn W (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hWc
    · rw [interior_Icc]
      intro t ht
      exact (hWd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hWd t ht).deriv]
      have hrate : Y' t + c * (Y t - q) ≤ 0 := by
        dsimp [q]
        have hcq : c * (B / c) = B := by field_simp
        rw [mul_sub, hcq]
        linarith [hbound t ht]
      exact mul_nonpos_of_nonpos_of_nonneg hrate (Real.exp_pos _).le
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hWt : W t ≤ W a := hWanti ha ht ht.1
  have hexp : 0 < Real.exp (c * t) := Real.exp_pos _
  have hcore : Y t - q ≤ (Y a - q) * Real.exp (-c * (t - a)) := by
    have hWt' : (Y t - q) * Real.exp (c * t) ≤
        (Y a - q) * Real.exp (c * a) := by simpa [W] using hWt
    have hdiv : Y t - q ≤
        ((Y a - q) * Real.exp (c * a)) / Real.exp (c * t) :=
      (le_div_iff₀ hexp).2 hWt'
    calc
      Y t - q ≤ ((Y a - q) * Real.exp (c * a)) /
          Real.exp (c * t) := hdiv
      _ = (Y a - q) * Real.exp (-c * (t - a)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
        congr 2
        ring
  dsimp [q] at hcore ⊢
  linarith

/-- The energy in the high-output region bounds each decoded output coefficient. -/
private theorem outputCoefficient_le_sqrt_highEnergy
    (N : ℝ) (u : WeightedLatticeBanach) (k : LatticeMode)
    (hk : N ≤ latticeModeSize k) :
    complexEuclideanNorm (weightedLatticeCoefficient u k) ≤
      Real.sqrt (rawHighSpectralEnergy N u) := by
  have hkE := (summable_rawHighSpectralEnergy N u).le_tsum k (fun j _ => by
    split_ifs <;> simp [rawSpectralEnergyDensity, sq_nonneg])
  simp only [hk, ↓reduceIte, rawSpectralEnergyDensity] at hkE
  have hs := Real.sqrt_le_sqrt hkE
  change weightedAmplitude u k ≤ _
  simpa only [rawHighSpectralEnergy, rawSpectralEnergyDensity, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (weightedAmplitude_nonneg u k)] using hs

/-- Keep the high-mode energy in the nonlinear source to obtain a square-root
feedback law. The second factor is the high-input pair mass. -/
private theorem abs_rawHighFrequencyEnergyFlux_le_sqrt_highEnergy
    (N : ℝ) (u : WeightedLatticeBanach) (hdiv : LatticeDivergenceFree u) :
    |rawHighFrequencyEnergyFlux N u| ≤
      Real.sqrt (rawHighSpectralEnergy N u) *
        (2 * ‖u‖ * carrierHighTail (N / 2) u) := by
  let C : ℝ := Real.sqrt (rawHighSpectralEnergy N u)
  have hpoint : ∀ ij : LatticeMode × LatticeMode,
      ‖projectedHighTriadEnergy N u ij‖ ≤ C * highOutputPairMass N u u ij := by
    intro ij
    rw [Real.norm_eq_abs]
    unfold projectedHighTriadEnergy highOutputPairMass
    split_ifs with hk
    · exact (abs_projectedPhysicalTriadEnergy_le_outputCoefficient u hdiv ij.1 ij.2).trans
        (mul_le_mul_of_nonneg_right (outputCoefficient_le_sqrt_highEnergy N u _ hk)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    · simp
  have hflux := summable_projectedHighTriadEnergy N u hdiv
  have hmajor := (summable_highOutputPairMass N u u).mul_left C
  have hpairs := tsum_highOutputPairMass_le_highInputTails N u u
  unfold rawHighFrequencyEnergyFlux
  calc
    |∑' ij, projectedHighTriadEnergy N u ij| =
        ‖∑' ij, projectedHighTriadEnergy N u ij‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' ij, ‖projectedHighTriadEnergy N u ij‖ := norm_tsum_le_tsum_norm hflux.norm
    _ ≤ ∑' ij, C * highOutputPairMass N u u ij :=
      hflux.norm.tsum_le_tsum hpoint hmajor
    _ = C * (∑' ij, highOutputPairMass N u u ij) := tsum_mul_left
    _ ≤ C * (carrierHighTail (N / 2) u * ‖u‖ +
        ‖u‖ * carrierHighTail (N / 2) u) :=
      mul_le_mul_of_nonneg_left hpairs (Real.sqrt_nonneg _)
    _ = C * (2 * ‖u‖ * carrierHighTail (N / 2) u) := by ring

/-- A square-root source gives a damped affine comparison for the square
root of the energy, including times when the energy vanishes. -/
private theorem sqrt_damped_source_apriori_Icc
    {Y Y' : ℝ → ℝ} {c q a b : ℝ}
    (hab : a ≤ b) (hc : 0 < c) (hq : 0 ≤ q)
    (hYc : ContinuousOn Y (Icc a b))
    (hY0 : ∀ s ∈ Icc a b, 0 ≤ Y s)
    (hYd : ∀ s ∈ Ioo a b, HasDerivAt Y (Y' s) s)
    (hYrate : ∀ s ∈ Ioo a b, Y' s ≤ -2 * c * Y s + 2 * c * q * Real.sqrt (Y s)) :
    ∀ t ∈ Icc a b,
      Real.sqrt (Y t) ≤ Real.exp (-c * (t - a)) * Real.sqrt (Y a) +
        q * (1 - Real.exp (-c * (t - a))) := by
  intro t ht
  let d : ℝ := Real.exp (-c * (t - a))
  let B : ℝ := d * Real.sqrt (Y a) + q * (1 - d)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hroom : ∀ e : ℝ, 0 < e → Real.sqrt (Y t) ≤ B + e := by
    intro e he
    let S : ℝ → ℝ := fun s => Real.sqrt (Y s + e ^ 2)
    have hpos : ∀ s ∈ Icc a b, 0 < Y s + e ^ 2 := by
      intro s hs
      have he2 : 0 < e ^ 2 := by positivity
      linarith [hY0 s hs]
    have hSc : ContinuousOn S (Icc a b) := (hYc.add continuousOn_const).sqrt
    have hSd : ∀ s ∈ Ioo a b, HasDerivAt S (Y' s / (2 * S s)) s := by
      intro s hs
      exact ((hYd s hs).add_const (e ^ 2)).sqrt (hpos s ⟨hs.1.le, hs.2.le⟩).ne'
    have hSrate : ∀ s ∈ Ioo a b, Y' s / (2 * S s) ≤ -c * S s + c * (q + e) := by
      intro s hs
      have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
      have hSpos : 0 < S s := Real.sqrt_pos.mpr (hpos s hs')
      have hSsq : (S s) ^ 2 = Y s + e ^ 2 := Real.sq_sqrt (hpos s hs').le
      have hYS : Real.sqrt (Y s) ≤ S s :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg e))
      have heS : e ≤ S s := by
        have h := Real.sqrt_le_sqrt (le_add_of_nonneg_left (hY0 s hs') :
          e ^ 2 ≤ Y s + e ^ 2)
        simpa only [Real.sqrt_sq he.le, S] using h
      have hqle := mul_le_mul_of_nonneg_left hYS (show 0 ≤ 2 * c * q by positivity)
      have hele := mul_le_mul_of_nonneg_left heS (show 0 ≤ 2 * c * e by positivity)
      apply (div_le_iff₀ (show 0 < 2 * S s by positivity)).2
      nlinarith only [hYrate s hs, hqle, hele,
        congrArg (fun x : ℝ => 2 * c * x) hSsq]
    have h := damped_affine_apriori_Icc hab hc hSc hSd hSrate t ht
    have hquot : c * (q + e) / c = q + e := by field_simp
    rw [hquot] at h
    have hSa : S a ≤ Real.sqrt (Y a) + e := by
      have hs : (S a) ^ 2 = Y a + e ^ 2 := Real.sq_sqrt (hpos a ha).le
      have hy : (Real.sqrt (Y a)) ^ 2 = Y a := Real.sq_sqrt (hY0 a ha)
      apply (sq_le_sq₀ (show 0 ≤ S a from Real.sqrt_nonneg _) (by positivity)).1
      nlinarith only [hs, hy, mul_nonneg (Real.sqrt_nonneg (Y a)) he.le]
    calc
      Real.sqrt (Y t) ≤ S t :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg e))
      _ ≤ d * S a + (q + e) * (1 - d) := h
      _ ≤ d * (Real.sqrt (Y a) + e) + (q + e) * (1 - d) :=
        add_le_add (mul_le_mul_of_nonneg_left hSa (Real.exp_pos _).le) le_rfl
      _ = B + e := by dsimp [B]; ring
  change Real.sqrt (Y t) ≤ B
  by_contra! hbad
  have h := hroom ((Real.sqrt (Y t) - B) / 2) (by linarith)
  linarith

/-- Exact square-root high-energy comparison on a compact positive-time
mild window. The high-input source is affine in the energy amplitude and
the rate is `μ N²`. Squaring gives its `N⁻⁶` energy equilibrium. -/
theorem mild_sqrt_highEnergy_le_damped_window
    (mu : ℝ) (hmu : 0 < mu) (a0 : WeightedLatticeBanach)
    (ha0 : LatticeDivergenceFree a0)
    (A : ℝ → WeightedLatticeBanach) (hAc : Continuous A)
    (hdiv : ∀ s, LatticeDivergenceFree (A s))
    {R H delta T N : ℝ}
    (hR : 0 ≤ R) (hdelta : 0 < delta)
    (hdeltaT : delta ≤ T) (hN : 0 < N)
    (hbound : ∀ s ∈ Ioc (0 : ℝ) T, ‖A s‖ ≤ R)
    (hmild : ∀ s (hs : s ∈ Icc (0 : ℝ) T),
      A s = criticalMildImage mu hmu a0 A hdiv s hs.1)
    (hhalf : ∀ s ∈ Icc delta T, Summable fun k : LatticeMode =>
      ‖complexFrequency (latticeFrequency k)‖ * ‖A s k‖)
    (hmoment : ∀ s ∈ Icc delta T,
      heatHalfGeneratorMoment (A s) ≤ H)
    (henergyContinuous : ContinuousOn
      (fun s => rawHighSpectralEnergy N (A s)) (Icc delta T)) :
    ∀ t ∈ Icc delta T,
      Real.sqrt (rawHighSpectralEnergy N (A t)) ≤
        Real.exp (-(mu * N ^ 2) * (t - delta)) *
            Real.sqrt (rawHighSpectralEnergy N (A delta)) +
          (4 * R * H / (mu * N ^ 3)) *
            (1 - Real.exp (-(mu * N ^ 2) * (t - delta))) := by
  let Y : ℝ → ℝ := fun s => rawHighSpectralEnergy N (A s)
  let Y' : ℝ → ℝ := fun s =>
    2 * rawHighFrequencyEnergyFlux N (A s) -
      2 * mu * rawHighSpectralDissipation N (A s)
  let c : ℝ := mu * N ^ 2
  let q : ℝ := 4 * R * H / (mu * N ^ 3)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcq : c * q = 4 * R * H / N := by
    dsimp [c, q]
    field_simp [hmu.ne', hN.ne']
  have hderiv : ∀ s ∈ Ioo delta T, HasDerivAt Y (Y' s) s := by
    intro s hs
    exact hasDerivAt_mild_highEnergy_flux_dissipation
      mu hmu a0 ha0 A hAc hdiv hR hN.le ⟨hdelta.trans hs.1, hs.2⟩ hbound hmild
  have hnonneg : ∀ s ∈ Icc delta T, 0 ≤ Y s := by
    intro s _
    unfold Y rawHighSpectralEnergy
    exact tsum_nonneg fun k => by split_ifs <;> simp [rawSpectralEnergyDensity, sq_nonneg]
  have hH : 0 ≤ H :=
    (heatHalfGeneratorMoment_nonneg (A delta)).trans (hmoment delta ⟨le_rfl, hdeltaT⟩)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hdiff : ∀ s ∈ Ioo delta T, Y' s ≤ -2 * c * Y s + 2 * c * q * Real.sqrt (Y s) := by
    intro s hs
    have hsclosed : s ∈ Icc delta T := ⟨hs.1.le, hs.2.le⟩
    have hs0T : s ∈ Ioc (0 : ℝ) T := ⟨hdelta.trans hs.1, hs.2.le⟩
    have htail0 : 0 ≤ carrierHighTail (N / 2) (A s) := by
      unfold carrierHighTail
      exact tsum_nonneg fun k => by split_ifs <;> positivity
    have htail : carrierHighTail (N / 2) (A s) ≤ (2 / N) * H :=
      (carrierHighTail_half_le_two_div_mul_halfGeneratorMoment N hN (A s)
        (hhalf s hsclosed)).trans
          (mul_le_mul_of_nonneg_left (hmoment s hsclosed) (by positivity))
    have hsource : 2 * ‖A s‖ * carrierHighTail (N / 2) (A s) ≤ c * q := by
      rw [hcq]
      calc
        _ ≤ (2 * R) * ((2 / N) * H) :=
          mul_le_mul (by linarith [hbound s hs0T]) htail htail0 (by positivity)
        _ = _ := by ring
    have hflux :
        rawHighFrequencyEnergyFlux N (A s) ≤ Real.sqrt (Y s) * (c * q) :=
      (le_abs_self _).trans
        ((abs_rawHighFrequencyEnergyFlux_le_sqrt_highEnergy N (A s) (hdiv s)).trans
          (mul_le_mul_of_nonneg_left hsource (Real.sqrt_nonneg _)))
    have hvisc : c * Y s ≤ mu * rawHighSpectralDissipation N (A s) := by
      simpa only [c, Y, mul_assoc] using
        (mul_le_mul_of_nonneg_left (cutoff_sq_mul_highEnergy_le_highDissipation
          N hN.le (A s)) hmu.le)
    dsimp [Y']
    linarith
  exact sqrt_damped_source_apriori_Icc hdeltaT hc hq henergyContinuous hnonneg hderiv hdiff

/-- A convenient energy comparison obtained by the convexity of the
square from the exact square-root trajectory bound. -/
theorem mild_highEnergy_le_damped_window_young
    (mu : ℝ) (hmu : 0 < mu) (a0 : WeightedLatticeBanach)
    (ha0 : LatticeDivergenceFree a0)
    (A : ℝ → WeightedLatticeBanach) (hAc : Continuous A)
    (hdiv : ∀ s, LatticeDivergenceFree (A s))
    {R H delta T N : ℝ}
    (hR : 0 ≤ R) (hdelta : 0 < delta)
    (hdeltaT : delta ≤ T) (hN : 0 < N)
    (hbound : ∀ s ∈ Ioc (0 : ℝ) T, ‖A s‖ ≤ R)
    (hmild : ∀ s (hs : s ∈ Icc (0 : ℝ) T),
      A s = criticalMildImage mu hmu a0 A hdiv s hs.1)
    (hhalf : ∀ s ∈ Icc delta T, Summable fun k : LatticeMode =>
      ‖complexFrequency (latticeFrequency k)‖ * ‖A s k‖)
    (hmoment : ∀ s ∈ Icc delta T,
      heatHalfGeneratorMoment (A s) ≤ H)
    (henergyContinuous : ContinuousOn
      (fun s => rawHighSpectralEnergy N (A s)) (Icc delta T)) :
    ∀ t ∈ Icc delta T,
      rawHighSpectralEnergy N (A t) ≤
        Real.exp (-(mu * N ^ 2) * (t - delta)) * rawHighSpectralEnergy N (A delta) +
          (4 * R * H / (mu * N ^ 3)) ^ 2 *
            (1 - Real.exp (-(mu * N ^ 2) * (t - delta))) := by
  intro t ht
  have h := mild_sqrt_highEnergy_le_damped_window mu hmu a0 ha0 A hAc hdiv
    hR hdelta hdeltaT hN hbound hmild hhalf hmoment henergyContinuous t ht
  let d : ℝ := Real.exp (-(mu * N ^ 2) * (t - delta))
  let q : ℝ := 4 * R * H / (mu * N ^ 3)
  let z : ℝ := Real.sqrt (rawHighSpectralEnergy N (A delta))
  change Real.sqrt (rawHighSpectralEnergy N (A t)) ≤ d * z + q * (1 - d) at h
  have hd0 : 0 ≤ d := (Real.exp_pos _).le
  have hd1 : d ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0 ≤ mu * N ^ 2)) (sub_nonneg.mpr ht.1))
  have hE (s : ℝ) : 0 ≤ rawHighSpectralEnergy N (A s) := by
    unfold rawHighSpectralEnergy
    exact tsum_nonneg fun k => by split_ifs <;> simp [rawSpectralEnergyDensity, sq_nonneg]
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans h)).2 h
  rw [Real.sq_sqrt (hE t)] at hsq
  have hz : z ^ 2 = rawHighSpectralEnergy N (A delta) := Real.sq_sqrt (hE delta)
  have hnonneg := mul_nonneg (mul_nonneg hd0 (sub_nonneg.mpr hd1)) (sq_nonneg (z - q))
  have hgap : d * z ^ 2 + q ^ 2 * (1 - d) - (d * z + q * (1 - d)) ^ 2 =
      (d * (1 - d)) * (z - q) ^ 2 := by ring
  have hconv : (d * z + q * (1 - d)) ^ 2 ≤ d * z ^ 2 + q ^ 2 * (1 - d) := by
    linarith only [hgap, hnonneg]
  rw [hz] at hconv
  exact hsq.trans hconv

/-- Actual high-frequency energy comparison on a positive-time mild window.
The exact finite-window forcing factor uses the better of the two checked
source bounds. The second gives cutoff order `N⁻⁵` at fixed `R` and `H`. -/
theorem mild_highEnergy_le_damped_window_min
    (mu : ℝ) (hmu : 0 < mu) (a0 : WeightedLatticeBanach)
    (ha0 : LatticeDivergenceFree a0)
    (A : ℝ → WeightedLatticeBanach) (hAc : Continuous A)
    (hdiv : ∀ s, LatticeDivergenceFree (A s))
    {R H delta T N : ℝ}
    (hR : 0 ≤ R) (hdelta : 0 < delta)
    (hdeltaT : delta ≤ T) (hN : 0 < N)
    (hbound : ∀ s ∈ Ioc (0 : ℝ) T, ‖A s‖ ≤ R)
    (hmild : ∀ s (hs : s ∈ Icc (0 : ℝ) T),
      A s = criticalMildImage mu hmu a0 A hdiv s hs.1)
    (hhalf : ∀ s ∈ Icc delta T, Summable fun k : LatticeMode =>
      ‖complexFrequency (latticeFrequency k)‖ * ‖A s k‖)
    (hmoment : ∀ s ∈ Icc delta T,
      heatHalfGeneratorMoment (A s) ≤ H)
    (henergyContinuous : ContinuousOn
      (fun s => rawHighSpectralEnergy N (A s)) (Icc delta T)) :
    ∀ t ∈ Icc delta T,
      rawHighSpectralEnergy N (A t) ≤
        Real.exp (-(2 * mu * N ^ 2) * (t - delta)) *
            rawHighSpectralEnergy N (A delta) +
          ((min ((8 / N) * R ^ 2 * H)
            ((8 / (N ^ 2 * (1 + N))) * R * H ^ 2)) / (2 * mu * N ^ 2)) *
            (1 - Real.exp (-(2 * mu * N ^ 2) * (t - delta))) := by
  let Y : ℝ → ℝ := fun s => rawHighSpectralEnergy N (A s)
  let Y' : ℝ → ℝ := fun s =>
    2 * rawHighFrequencyEnergyFlux N (A s) -
      2 * mu * rawHighSpectralDissipation N (A s)
  let c : ℝ := 2 * mu * N ^ 2
  let B₁ : ℝ := (8 / N) * R ^ 2 * H
  let B₂ : ℝ := (8 / (N ^ 2 * (1 + N))) * R * H ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hderiv : ∀ s ∈ Ioo delta T, HasDerivAt Y (Y' s) s := by
    intro s hs
    have hs0T : s ∈ Ioo (0 : ℝ) T := ⟨hdelta.trans hs.1, hs.2⟩
    exact hasDerivAt_mild_highEnergy_flux_dissipation
      mu hmu a0 ha0 A hAc hdiv hR hN.le hs0T hbound hmild
  have hdiff : ∀ s ∈ Ioo delta T, Y' s ≤ -c * Y s + min B₁ B₂ := by
    intro s hs
    have hsclosed : s ∈ Icc delta T := ⟨hs.1.le, hs.2.le⟩
    have hgen := highEnergyGenerator_le_damping_add_halfGeneratorMoment
      mu N hmu.le hN (A s) (hdiv s) (hhalf s hsclosed)
    have hgen' := highEnergyGenerator_le_damping_add_inputOutputMoments
      mu N hmu.le hN (A s) (hdiv s) (hhalf s hsclosed)
    have hs0T : s ∈ Ioc (0 : ℝ) T := ⟨hdelta.trans hs.1, hs.2.le⟩
    have hnorm := hbound s hs0T
    have hnormsq : ‖A s‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (A s)]
    have hmoment0 := heatHalfGeneratorMoment_nonneg (A s)
    have hsource : (8 / N) * ‖A s‖ ^ 2 *
        heatHalfGeneratorMoment (A s) ≤ (8 / N) * R ^ 2 * H := by
      have hfactor : 0 ≤ 8 / N := by positivity
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hnormsq hfactor)
        (hmoment s hsclosed) hmoment0
        (mul_nonneg hfactor (sq_nonneg R))
    have hmomentSq := pow_le_pow_left₀ hmoment0 (hmoment s hsclosed) 2
    have hsource' : (8 / (N ^ 2 * (1 + N))) * ‖A s‖ *
        heatHalfGeneratorMoment (A s) ^ 2 ≤ B₂ := by
      have hfactor : 0 ≤ 8 / (N ^ 2 * (1 + N)) := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hnorm hfactor) hmomentSq
        (sq_nonneg _) (mul_nonneg hfactor hR)
    have h₁ : Y' s ≤ -c * Y s + B₁ :=
      hgen.trans (add_le_add_right hsource _)
    have h₂ : Y' s ≤ -c * Y s + B₂ :=
      hgen'.trans (add_le_add_right hsource' _)
    have hmin : Y' s + c * Y s ≤ min B₁ B₂ := le_min (by linarith) (by linarith)
    linarith
  exact damped_affine_apriori_Icc hdeltaT hc henergyContinuous hderiv hdiff

/-- Actual high-frequency energy comparison on a positive-time mild window.
The source constant uses only the common carrier bound `R` and common
half-generator bound `H` on that window. -/
theorem mild_highEnergy_le_damped_window
    (mu : ℝ) (hmu : 0 < mu) (a0 : WeightedLatticeBanach)
    (ha0 : LatticeDivergenceFree a0)
    (A : ℝ → WeightedLatticeBanach) (hAc : Continuous A)
    (hdiv : ∀ s, LatticeDivergenceFree (A s))
    {R H delta T N : ℝ}
    (hR : 0 ≤ R) (hdelta : 0 < delta)
    (hdeltaT : delta ≤ T) (hN : 0 < N)
    (hbound : ∀ s ∈ Ioc (0 : ℝ) T, ‖A s‖ ≤ R)
    (hmild : ∀ s (hs : s ∈ Icc (0 : ℝ) T),
      A s = criticalMildImage mu hmu a0 A hdiv s hs.1)
    (hhalf : ∀ s ∈ Icc delta T, Summable fun k : LatticeMode =>
      ‖complexFrequency (latticeFrequency k)‖ * ‖A s k‖)
    (hmoment : ∀ s ∈ Icc delta T,
      heatHalfGeneratorMoment (A s) ≤ H)
    (henergyContinuous : ContinuousOn
      (fun s => rawHighSpectralEnergy N (A s)) (Icc delta T)) :
    ∀ t ∈ Icc delta T,
      rawHighSpectralEnergy N (A t) ≤
        Real.exp (-(2 * mu * N ^ 2) * (t - delta)) *
            rawHighSpectralEnergy N (A delta) +
          (((8 / N) * R ^ 2 * H) / (2 * mu * N ^ 2)) *
            (1 - Real.exp (-(2 * mu * N ^ 2) * (t - delta))) := by
  intro t ht
  have hstrong := mild_highEnergy_le_damped_window_min mu hmu a0 ha0 A hAc hdiv
    hR hdelta hdeltaT hN hbound hmild hhalf hmoment henergyContinuous t ht
  have hc : 0 ≤ 2 * mu * N ^ 2 := by positivity
  have hexp : Real.exp (-(2 * mu * N ^ 2) * (t - delta)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sub_nonneg.mpr ht.1))
  have hsource := div_le_div_of_nonneg_right
    (min_le_left ((8 / N) * R ^ 2 * H) ((8 / (N ^ 2 * (1 + N))) * R * H ^ 2)) hc
  exact hstrong.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right hsource (sub_nonneg.mpr hexp)) _)

/-- The same trajectory estimate with the forcing convolution bounded by its
equilibrium value.  The residual scale is `4 R² H / (mu N³)`. -/
theorem mild_highEnergy_le_decay_add_equilibrium
    (mu : ℝ) (hmu : 0 < mu) (a0 : WeightedLatticeBanach)
    (ha0 : LatticeDivergenceFree a0)
    (A : ℝ → WeightedLatticeBanach) (hAc : Continuous A)
    (hdiv : ∀ s, LatticeDivergenceFree (A s))
    {R H delta T N : ℝ}
    (hR : 0 ≤ R) (hH : 0 ≤ H) (hdelta : 0 < delta)
    (hdeltaT : delta ≤ T) (hN : 0 < N)
    (hbound : ∀ s ∈ Ioc (0 : ℝ) T, ‖A s‖ ≤ R)
    (hmild : ∀ s (hs : s ∈ Icc (0 : ℝ) T),
      A s = criticalMildImage mu hmu a0 A hdiv s hs.1)
    (hhalf : ∀ s ∈ Icc delta T, Summable fun k : LatticeMode =>
      ‖complexFrequency (latticeFrequency k)‖ * ‖A s k‖)
    (hmoment : ∀ s ∈ Icc delta T,
      heatHalfGeneratorMoment (A s) ≤ H)
    (henergyContinuous : ContinuousOn
      (fun s => rawHighSpectralEnergy N (A s)) (Icc delta T)) :
    ∀ t ∈ Icc delta T,
      rawHighSpectralEnergy N (A t) ≤
        Real.exp (-(2 * mu * N ^ 2) * (t - delta)) *
            rawHighSpectralEnergy N (A delta) +
          4 * R ^ 2 * H / (mu * N ^ 3) := by
  intro t ht
  have h := mild_highEnergy_le_damped_window
    mu hmu a0 ha0 A hAc hdiv hR hdelta hdeltaT hN
      hbound hmild hhalf hmoment henergyContinuous t ht
  have hB : 0 ≤ ((8 / N) * R ^ 2 * H) / (2 * mu * N ^ 2) := by positivity
  have hsource :
      (((8 / N) * R ^ 2 * H) / (2 * mu * N ^ 2)) *
          (1 - Real.exp (-(2 * mu * N ^ 2) * (t - delta))) ≤
        ((8 / N) * R ^ 2 * H) / (2 * mu * N ^ 2) := by
    have hexp := Real.exp_pos (-(2 * mu * N ^ 2) * (t - delta))
    nlinarith
  have heq : ((8 / N) * R ^ 2 * H) / (2 * mu * N ^ 2) =
      4 * R ^ 2 * H / (mu * N ^ 3) := by field_simp; ring
  rw [heq] at h
  rw [heq] at hsource
  exact h.trans (add_le_add_right hsource _)

end Navier.Analysis.PhysicalPeriodicHighEnergyWindow
