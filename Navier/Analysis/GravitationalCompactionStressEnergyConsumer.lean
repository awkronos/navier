import Navier.Analysis.GravitationalCompactionStressEnergy

/-!
# Downstream Consumer: Unified Gravitational Compaction Pin

This module is the named downstream consumer of
`Navier.Analysis.GravitationalCompactionStressEnergy`. It exercises all three
pillars jointly:

1. **Fluid Mass-Flow Continuity & Navier–Stokes Stress-Energy / Raychaudhuri Shear Bridge**:
   compressible continuity `ρ̇ + ρ θ = 0`, Eulerian-to-Lagrangian mass-flux
   identity, two-sided exponential compaction envelope with constant-expansion
   attainment, Navier–Stokes momentum-flux tensor
   `T_{ij} = p δ_{ij} - 2 ν S_{ij} + ρ u_i u_j`, Cauchy work contraction,
   exact viscous-to-Raychaudhuri dissipation split
   `2 ν ‖S‖_F² = 2 ν (2 σ²) + (2/3) ν θ²`, and extremal witnesses.
2. **Jeans Gravitational Compaction Threshold & Two-Sided Stability Pin**:
   sharp acoustic / marginal / compaction trichotomy around
   `k_J² = 4 π G ρ / c_s²`, two-sided dispersion and growth-rate pins,
   dynamic ODE mode realizations (`δ'' + ω² δ = 0`), and explicit extremal
   witnesses across all three regimes.
3. **Fluid-to-Horizon Compactness Ladder, Buchdahl `8/9`, Raychaudhuri Caustic & Incompressible Obstruction**:
   exact entropy ratio `S_Bek / S_BH(R) = C(M, R) = 2 G M / (R c²)`,
   three-tier geometric ladder, Buchdahl `8/9` isotropic fluid ceiling with
   uniform-star sharpness witness and `1/9` horizon entropy gap, Raychaudhuri
   caustic upper bound `τ_* ≤ (d - 1) / |θ₀|` with exact blow-up witness,
   and `Navier.Incompressible` + control-volume compaction obstruction.

All public theorems are audited with raw `#print axioms`, verified strictly
within `{propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false

noncomputable section

open Matrix Set Filter
open scoped BigOperators Matrix

namespace Navier.Analysis.GravitationalCompactionStressEnergyConsumer

open Navier
open Navier.Analysis.VorticityStretchingDeWitt
open Navier.Analysis.EnergyViscousDissipation
open Navier.Analysis.GravitationalCompactionStressEnergy

/-- Certified joint Navier–Stokes stress-energy, viscous-to-Raychaudhuri shear,
and incompressible obstruction pipeline for any smooth velocity evolution `u`,
viscosity `ν > 0`, pressure `p`, density `ρ > 0`, and shear rate `γ`. -/
theorem certified_continuity_stressEnergy_raychaudhuri_pipeline
    (u : VelocityEvolution) (hinc : Incompressible u)
    (t : ℝ) (ht : 0 ≤ t) (x : Space)
    (p ν ρ θ γ : ℝ) (hν : 0 < ν) (hρ : 0 < ρ) :
    -- (1) Navier incompressible obstruction: tr(∇u) = 0, continuity forces rhoDot = 0,
    --     viscous dissipation = 2 ν (2 σ²) ≥ 0, and tr T = 3 p + ρ ‖u‖₂²
    (Matrix.trace (velocityGrad (u t) x) = 0 ∧
      (∀ rhoDot, SatisfiesContinuity rhoDot ρ (divergence u t x) → rhoDot = 0) ∧
      0 ≤ viscousDissipation ν (strainAt (u t) x) ∧
      viscousDissipation ν (strainAt (u t) x) =
        2 * ν * (2 * shearScalarSq (velocityGrad (u t) x)) ∧
      Matrix.trace (stressEnergyTensor p ν ρ (strainAt (u t) x) (u t x)) =
        3 * p + ρ * euclidSq (u t x)) ∧
    -- (2) General velocity-gradient stress-energy symmetry, mechanical power & Raychaudhuri split
    ((stressEnergyTensor p ν ρ (strainAt (u t) x) (u t x))ᵀ =
        stressEnergyTensor p ν ρ (strainAt (u t) x) (u t x) ∧
      frobInner (cauchyStressTensor p ν (strainAt (u t) x)) (velocityGrad (u t) x) =
        viscousDissipation ν (strainAt (u t) x) ∧
      2 * ν * derivativeEnergyDensity (u t) x =
        2 * ν * (2 * shearScalarSq (velocityGrad (u t) x)) +
        ν * euclidSq (Vorticity.staticCurl (u t) x)) ∧
    -- (3) Compressible compaction trichotomy & extremal isotropic / pure-shear witnesses
    ((∀ rhoDot, SatisfiesContinuity rhoDot ρ θ → (0 < rhoDot ↔ θ < 0)) ∧
      viscousDissipation ν (strain (isotropicCompactionMat θ)) = (2 / 3 : ℝ) * ν * θ ^ 2 ∧
      viscousDissipation ν (strain (pureShearMat γ)) = 4 * ν * γ ^ 2) := by
  have hobs := incompressible_navier_obstruction u hinc t ht x
  have hsym := stressEnergyTensor_transpose p ν ρ (strainAt (u t) x) (u t x)
    (strain_transpose (velocityGrad (u t) x))
  have hcauchy := frobInner_cauchyStress_grad p ν (velocityGrad (u t) x)
  have hbridge := navier_pointwise_dissipation_raychaudhuri_bridge ν (u t) x
  have hwit := viscous_raychaudhuri_extremal_witnesses ν θ γ 0
  have htr0 : Matrix.trace (velocityGrad (u t) x) = 0 := hobs.1
  have hdiv0 : staticDivergence (u t) x = 0 := by
    rw [← trace_velocityGrad]
    exact htr0
  refine ⟨⟨hobs.1, fun rhoDot h => hobs.2.2.1 rhoDot ρ h,
      viscousDissipation_nonneg hν.le _, hobs.2.2.2.1 ν, hobs.2.2.2.2 p ν ρ⟩,
    ⟨hsym, ?_, ?_⟩,
    ⟨fun rhoDot h => (continuity_sign_trichotomy hρ h).1, hwit.1.2.2.1, hwit.2.1.2.2⟩⟩
  · unfold strainAt
    rw [hcauchy, htr0]
    ring
  · rw [hbridge, hdiv0]
    ring

/-- Certified downstream consumer of the Jeans gravitational compaction threshold:
combines the sharp trichotomy, two-sided dispersion and unstable growth-rate pins,
dual critical-density criterion, and explicit extremal witnesses across all three
regimes (`k = 0`, `k = k_J / 2`, `k = k_J`, `k = 2 k_J`). -/
theorem certified_jeans_compaction_pin_consumer
    {G ρ c_s : ℝ} (hG : 0 < G) (hρ : 0 < ρ) (hc : 0 < c_s) (k : ℝ) :
    let kJ := jeansWavenumber G ρ c_s
    ((0 < jeansDispersionSq c_s G ρ k ↔ jeansWavenumberSq G ρ c_s < k ^ 2) ∧
      (jeansDispersionSq c_s G ρ k = 0 ↔ k ^ 2 = jeansWavenumberSq G ρ c_s) ∧
      (jeansDispersionSq c_s G ρ k < 0 ↔ k ^ 2 < jeansWavenumberSq G ρ c_s) ∧
      (0 < jeansGrowthRateSq c_s G ρ k ↔ k ^ 2 < jeansWavenumberSq G ρ c_s) ∧
      (jeansDispersionSq c_s G ρ k < 0 ↔ jeansCriticalDensity c_s G k < ρ)) ∧
    (-(4 * Real.pi * G * ρ) ≤ jeansDispersionSq c_s G ρ k ∧
      jeansDispersionSq c_s G ρ k ≤ c_s ^ 2 * k ^ 2) ∧
    (jeansDispersionSq c_s G ρ 0 = -(4 * Real.pi * G * ρ) ∧
      jeansGrowthRateSq c_s G ρ 0 = 4 * Real.pi * G * ρ ∧
      jeansGrowthRateSq c_s G ρ (kJ / 2) = 3 * Real.pi * G * ρ ∧
      jeansDispersionSq c_s G ρ kJ = 0 ∧
      jeansDispersionSq c_s G ρ (2 * kJ) = 12 * Real.pi * G * ρ) := by
  have htri := jeans_stability_trichotomy hc.ne' G ρ k
  have hdens := jeans_critical_density_iff hG c_s ρ k
  have hpin := jeansDispersionSq_two_sided_pin hG.le hρ.le c_s k
  have hwit := jeans_extremal_witnesses hG hρ hc
  exact ⟨⟨htri.1, htri.2.1, htri.2.2.1, htri.2.2.2, hdens⟩,
    ⟨hpin.1, hpin.2.1⟩,
    ⟨hwit.1.1, hwit.1.2.1, hwit.2.1.1, hwit.2.2.1.1, hwit.2.2.2.1⟩⟩

/-- Certified downstream consumer of the fluid-to-horizon compactness ladder,
Buchdahl `8/9` isotropic fluid ceiling, and Raychaudhuri caustic time upper bound:
for any static isotropic fluid star obeying Buchdahl's monotonicity hypothesis
with positive central lapse `ζ(0) > 0`, establishes:
1. `S_Bek(R, M) / S_BH(R) = C(M, R) = 2 G M / (R c²)` and `S_BH(M) = C · S_Bek = C² · S_BH(R)`;
2. Strict Buchdahl ceiling `C(M, R) < 8/9`, redshift ceiling `(√(1 - C))⁻¹ < 3`,
   and strict horizon entropy gap `(1/9) S_BH(R) ≤ S_BH(R) - S_Bek(R, M)`;
3. Sharpness at the uniform-density interior Schwarzschild star `uniformStarLapse (8/9) R 0 = 0`;
4. Raychaudhuri caustic time upper bound `τ_* < (d - 1) / |θ₀|` for any smooth
   focusing congruence on `[0, τ_*]`, with exact blow-up attainment at `(d - 1) / |θ₀|`. -/
theorem certified_fluid_to_horizon_buchdahl_raychaudhuri_consumer
    {k_B hbar G c R M : ℝ}
    (hkB : 0 < k_B) (hhbar : 0 < hbar) (hG : 0 < G) (hc : 0 < c) (hR : 0 < R) (hM : 0 < M)
    (hC1 : compactness G M R c < 1)
    {ζ ζ' : ℝ → ℝ}
    (hζ_deriv : ∀ r ∈ Icc (0 : ℝ) R, HasDerivAt ζ (ζ' r) r)
    (hζ_cont : ContinuousOn ζ' (Icc (0 : ℝ) R))
    (hζ_surf : ζ R = Real.sqrt (1 - compactness G M R c))
    (hζ_mono : ∀ r ∈ Icc (0 : ℝ) R,
      (compactness G M R c / (2 * R ^ 2)) * r /
        Real.sqrt (1 - compactness G M R c * (r / R) ^ 2) ≤ ζ' r)
    (hζ0_pos : 0 < ζ 0)
    {d : ℕ} (hd : 2 ≤ d) {θ θ' : ℝ → ℝ} {τs : ℝ} (hτ : 0 ≤ τs) (hθ0 : θ 0 < 0)
    (hθ_deriv : ∀ τ ∈ Icc (0 : ℝ) τs, HasDerivAt θ (θ' τ) τ)
    (hθ_focus : ∀ τ ∈ Icc (0 : ℝ) τs, θ' τ ≤ -((θ τ) ^ 2) / ((d : ℝ) - 1)) :
    (bekensteinEntropy k_B hbar c R M / bekensteinHawkingSphereEntropy k_B hbar G c R =
        compactness G M R c ∧
      bekensteinHawkingMassEntropy k_B hbar G c M =
        compactness G M R c * bekensteinEntropy k_B hbar c R M) ∧
    (compactness G M R c < 8 / 9 ∧
      (Real.sqrt (1 - compactness G M R c))⁻¹ < 3 ∧
      (1 / 9 : ℝ) * bekensteinHawkingSphereEntropy k_B hbar G c R ≤
        bekensteinHawkingSphereEntropy k_B hbar G c R - bekensteinEntropy k_B hbar c R M ∧
      uniformStarLapse (8 / 9) R 0 = 0) ∧
    (τs < ((d : ℝ) - 1) / |θ 0| ∧
      τs ≤ ((d : ℝ) - 1) / |θ 0| ∧
      Tendsto (raychaudhuriExtremal d (θ 0))
        (nhdsWithin (((d : ℝ) - 1) / |θ 0|) (Iio (((d : ℝ) - 1) / |θ 0|))) atBot) := by
  have hC0 : 0 ≤ compactness G M R c := by
    unfold compactness
    positivity
  have hratio := bekenstein_div_bhSphere_eq_compactness
    hkB.ne' hhbar.ne' hG.ne' hc.ne' hR.ne' M
  have hlad := entropy_compactness_geometric_ladder hhbar.ne' hG.ne' hc.ne' hR.ne' k_B M
  have hbuch := buchdahl_isotropic_fluid_ceiling hR hC0 hC1 hζ_deriv hζ_cont hζ_surf hζ_mono
  have hClt : compactness G M R c < buchdahlCeiling := hbuch.2.1 hζ0_pos
  have hred := buchdahl_surface_redshift_pin hC0 hClt
  have hgap := buchdahl_horizon_entropy_gap hkB hhbar hG hc hR hClt.le
  have hsharp := buchdahl_uniform_star_sharp_witness hR hC0 hC1
  have hray := raychaudhuri_caustic_time_bound hd hτ hθ0 hθ_deriv hθ_focus
  have hray_sharp := raychaudhuri_caustic_bound_sharp_witness hd hθ0
  exact ⟨⟨hratio, hlad.2.1⟩,
    ⟨hClt, hred.2.1, hgap.2, hsharp.2.2.2.2⟩,
    ⟨hray.2.2.1, hray.2.2.2.1, hray_sharp.2.2⟩⟩

end Navier.Analysis.GravitationalCompactionStressEnergyConsumer

/-! ## Raw Axiom Audit (`⊆ {propext, Classical.choice, Quot.sound}`) -/

#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.continuity_rhoDot_eq
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.continuity_sign_trichotomy
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.eulerian_mass_flux_divergence
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.material_continuity_iff_eulerian
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.lagrangianDensity_hasDerivAt
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.lagrangian_density_two_sided_envelope
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.lagrangian_density_envelope_attained
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.stressEnergyTensor_apply
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.stressEnergyTensor_eq_neg_cauchy_add_advective
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.stressEnergyTensor_transpose
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.trace_stressEnergyTensor
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.frobInner_viscousStress_strain
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.viscousDissipation_nonneg
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.viscousDissipation_eq_zero_iff
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.frobInner_cauchyStress_grad
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.frobInner_stressEnergy_strain
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.trace_tracelessShear
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.frobInner_tracelessShear_isotropic
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.frobSq_strain_eq_shear_add_expansion
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.two_shearScalarSq_nonneg
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.viscousDissipation_eq_raychaudhuri_split
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.raychaudhuri_focusing_sum_eq_viscousDissipation_div
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.raychaudhuri_kinematic_trace_identity
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.raychaudhuri_kinematic_via_viscousDissipation
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.viscousDissipation_two_sided_pin
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.viscousDissipation_pin_equality_iff
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.derivativeEnergyDensity_eq_frobSq_velocityGrad
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.navier_pointwise_dissipation_raychaudhuri_bridge
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.viscous_raychaudhuri_extremal_witnesses
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.jeansDispersionSq_factor
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.jeansGrowthRateSq_factor
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.jeans_stability_trichotomy
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.jeans_critical_density_iff
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.jeansDispersionSq_two_sided_pin
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.jeansGrowthRateSq_two_sided_pin
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.jeansUnstableMode_solves_ode
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.jeansAcousticMode_solves_ode_and_conserves_energy
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.jeansMarginalMode_solves_ode
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.jeans_extremal_witnesses
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.bekenstein_div_bhSphere_eq_compactness
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.entropy_compactness_geometric_ladder
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.horizon_entropy_ladder_pin
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.buchdahlCentralLapseBound_iff
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.buchdahl_surface_redshift_pin
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.uniformStarLapse_hasDerivAt
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.buchdahl_isotropic_fluid_ceiling
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.buchdahl_uniform_star_sharp_witness
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.buchdahl_horizon_entropy_gap
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.raychaudhuri_caustic_time_bound
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.raychaudhuri_viscous_3plus1_caustic_bound
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.raychaudhuri_caustic_bound_sharp_witness
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.incompressible_density_preservation_pointwise
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.local_compaction_requires_compressibility
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.incompressible_lagrangian_density_const
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.incompressible_parcel_volume_const
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.incompressible_navier_obstruction
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.control_volume_compaction_obstruction
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.control_volume_incompressible_closed_mass_const
#print axioms Navier.Analysis.GravitationalCompactionStressEnergy.incompressible_irrotational_raychaudhuri_rigidity
#print axioms Navier.Analysis.GravitationalCompactionStressEnergyConsumer.certified_continuity_stressEnergy_raychaudhuri_pipeline
#print axioms Navier.Analysis.GravitationalCompactionStressEnergyConsumer.certified_jeans_compaction_pin_consumer
#print axioms Navier.Analysis.GravitationalCompactionStressEnergyConsumer.certified_fluid_to_horizon_buchdahl_raychaudhuri_consumer
