import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! Time-dependent scalar chart of a fixed physical energy balance. The extra
term is chart drift, not forcing. This does not change the underlying PDE or
identify a moving spatial chart on the periodic torus. The native physical
input is `PeriodicNativeEnergyBalance.unitCellKineticEnergy_hasDerivAt`,
which provides the derivative premise with the actual energy and dissipation. -/

namespace Navier.Analysis.ChartEnergyPullback

/-- In scalar chart q=a² E, transport both the dissipation and the moving metric. -/
theorem energy_chart_derivative {a E : ℝ → ℝ} {t da ν D : ℝ}
    (ha : HasDerivAt a da t) (hE : HasDerivAt E (-ν * D) t) :
    HasDerivAt (fun s => a s ^ 2 * E s)
      (2 * a t * da * E t - a t ^ 2 * ν * D) t := by
  convert (ha.pow 2).mul hE using 1
  push_cast
  simp only [Pi.pow_apply]
  ring

/-- The covariant subtraction in scaled coordinates recovers scaled physical
dissipation exactly, with no extra force. -/
theorem drift_subtraction {a E da ν D : ℝ} (ha : a ≠ 0) :
    (2*a*da*E-a^2*ν*D) - (2*da/a)*(a^2*E) = -a^2*ν*D := by
  field_simp
  ring

/-- The constant intrinsic energy E=1 and vanishing dissipative rate can look
strictly increasing in a smooth time-dependent chart (a=1+t at t=0). -/
theorem constant_physical_energy_increasing_chart :
    HasDerivAt (fun t : ℝ => (1+t)^2 * (1 : ℝ)) 2 0 := by
  have ha : HasDerivAt (fun t : ℝ => 1+t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add 1
  have hc : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (-0 * 0) 0 := by simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  simpa using energy_chart_derivative (ν := 0) (D := 0) ha hc

end Navier.Analysis.ChartEnergyPullback

#print axioms Navier.Analysis.ChartEnergyPullback.energy_chart_derivative
#print axioms Navier.Analysis.ChartEnergyPullback.drift_subtraction
#print axioms Navier.Analysis.ChartEnergyPullback.constant_physical_energy_increasing_chart
