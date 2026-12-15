import Navier.Analysis.ViscosityEndpoints

/-! Alternative D is the complement of solvability for all admissible
periodic forces, not the complement of unforced alternative B. The viscosity
normalization is part of the native interface; no existence theorem is assumed. -/

namespace Navier.Analysis.PeriodicForcedAlternatives

open Navier
open Navier.Analysis.ViscosityEndpoints
open Navier.Analysis.ViscosityTransport
open Navier.Analysis.ViscosityAdmissibility
open Navier.Analysis.ViscosityForceDecay

def ForcedPeriodicGlobalRegularity : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : VelocityField, PeriodicInitialDatum u₀ →
    ∀ f : ForceField, PeriodicForcedDataRapidDecay f →
      ∃ (u : VelocityEvolution) (p : PressureEvolution),
        IsPeriodicClassicalSolution ν f u₀ u p

theorem forcedPeriodic_iff_not_breakdown :
    ForcedPeriodicGlobalRegularity ↔ ¬ ProblemStatements.PeriodicBreakdown := by
  constructor
  · intro h hbad
    obtain ⟨u₀, hu₀, f, hf, hno⟩ := hbad 1 zero_lt_one
    exact hno (h 1 zero_lt_one u₀ hu₀ f hf)
  · intro h nu hnu u₀ hu₀ f hf
    by_contra hno
    apply h
    apply periodicBreakdown_iff_atViscosityOne.mpr
    refine ⟨viscosityScaledDatum nu⁻¹ u₀,
      periodicInitialDatum_viscosityScaled nu⁻¹ u₀ hu₀,
      viscosityScaledForce nu⁻¹ f,
      periodicForcedDataRapidDecay_viscosityScaled nu⁻¹ (inv_pos.mpr hnu) f hf, ?_⟩
    rintro ⟨u,p,hsol⟩
    have hup := isPeriodicClassicalSolution_one_to_viscosity
      nu hnu (viscosityScaledForce nu⁻¹ f) (viscosityScaledDatum nu⁻¹ u₀) u p hsol
    rw [show viscosityScaledForce nu (viscosityScaledForce nu⁻¹ f) = f by
          simpa using viscosityScaledForce_inv nu⁻¹ (inv_ne_zero hnu.ne') f,
        show viscosityScaledDatum nu (viscosityScaledDatum nu⁻¹ u₀) = u₀ by
          simpa using viscosityScaledDatum_inv nu⁻¹ (inv_ne_zero hnu.ne') u₀] at hup
    exact hno ⟨_,_,hup⟩

theorem forced_periodic_alternatives_exhaustive :
    ForcedPeriodicGlobalRegularity ∨ ProblemStatements.PeriodicBreakdown := by
  classical
  by_cases h : ProblemStatements.PeriodicBreakdown
  · exact Or.inr h
  · exact Or.inl (forcedPeriodic_iff_not_breakdown.mpr h)

end Navier.Analysis.PeriodicForcedAlternatives

#print axioms Navier.Analysis.PeriodicForcedAlternatives.forcedPeriodic_iff_not_breakdown
#print axioms Navier.Analysis.PeriodicForcedAlternatives.forced_periodic_alternatives_exhaustive
