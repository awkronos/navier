import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel

/-! A moving state frame transports terms, not only spectra. This module
checks the chain rule and residual identity at a differentiable time.
Navier boundary, pressure, and incompressibility compatibility are physics
inputs proved separately for concrete transports (such as a Galilean boost). -/

namespace Navier.Analysis.MarkedEvolutionTransport

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The chart derivative plus the discrepancy of the transported vector
field. No linearity of either dynamical vector field is required. -/
def drift (T dT : E →L[ℝ] F) (A : E → E) (B : F → F) (x : E) : F :=
  dT x + T (A x) - B (T x)

/-- Chain-rule transport: add the motion of the frame, the marked force
mismatch, and the transported original residual. -/
theorem residual_transport (u : ℝ → E) (T : ℝ → E →L[ℝ] F) (dT : E →L[ℝ] F)
    (A : E → E) (B : F → F) (f r : E) (f' : F) (t : ℝ)
    (hu : HasDerivAt u (A (u t) + f + r) t) (hT : HasDerivAt T dT t) :
    HasDerivAt (fun s => T s (u s))
      (B (T t (u t)) + f' + (drift (T t) dT A B (u t) + (T t f - f') + T t r)) t := by
  convert hT.clm_apply hu using 1
  simp only [drift, map_add]
  abel

/-- The exact equality used by the receiving solver: zero frame-corrected
drift and a matched force leave only the transported residual. -/
theorem residual_transport_exact (u : ℝ → E) (T : ℝ → E →L[ℝ] F)
    (dT : E →L[ℝ] F) (A : E → E) (B : F → F) (f r : E) (t : ℝ)
    (hu : HasDerivAt u (A (u t) + f + r) t) (hT : HasDerivAt T dT t)
    (hmark : drift (T t) dT A B (u t) = 0) :
    HasDerivAt (fun s => T s (u s)) (B (T t (u t)) + T t f + T t r) t := by
  simpa only [hmark, sub_self, add_zero, zero_add] using
    residual_transport u T dT A B f r (T t f) t hu hT

/-- Composition preserves the same ledger: the first discrepancy is
transported through S, and the next is evaluated on the actual T x. -/
theorem drift_comp (T dT : E →L[ℝ] F) (S dS : F →L[ℝ] G)
    (A : E → E) (B : F → F) (C : G → G) (x : E) :
    drift (S.comp T) (dS.comp T + S.comp dT) A C x =
      S (drift T dT A B x) + drift S dS B C (T x) := by
  simp only [drift, ContinuousLinearMap.comp_apply, add_apply, map_add, map_sub]
  abel

/-- The transported residual budget that can seed the signed-error envelope.
It uses actual forcing and frame defects, not equality of spectra. -/
theorem residual_budget (T dT : E →L[ℝ] F) (A : E → E) (B : F → F)
    (x f r : E) (f' : F) :
    ‖drift T dT A B x + (T f - f') + T r‖ ≤
      ‖drift T dT A B x‖ + ‖T f - f'‖ + ‖T‖ * ‖r‖ := by
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (T.le_opNorm r))

#print axioms residual_transport
#print axioms residual_transport_exact
#print axioms drift_comp
#print axioms residual_budget

end Navier.Analysis.MarkedEvolutionTransport
