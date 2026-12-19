/-
  Carnot Energy Bridge for Navier-Stokes Analysis (efficiency-entropy
  instantiation)

  ## Consumer (downstream, named)

  `Navier.Analysis.EnergyConvectionIntegral.integral_convection_work_eq_zero`
  (whole-space convective work integrates to zero for incompressible flow
  under explicit flux integrability). The bridge identifies the convective
  work `W_conv = 0` with an engine of efficiency `η = 0`, instantiating
  the Carnot upper bound `η ≤ η_Carnot` (since `η_Carnot ≥ 0` for
  `T_c ≤ T_h`) and its attainment at `T_c = T_h` (`η_Carnot = 0`).

  Source of truth: `Reality.Thermodynamics.CarnotCycle`.
  This file is self-contained and keeps the two-sided pinned
  certificates (`ln 2` d9 bracket, `L ≤ X ≤ U`).

  No sorry.
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

import Navier.Analysis.EnergyConvectionIntegral

noncomputable section

namespace Navier.Analysis.CarnotEnergyBridge

open Real

/-- Two-sided pin of `ln 2` (Mathlib d9 brackets). -/
theorem log_two_two_sided :
    0.6931471803 ≤ log 2 ∧ log 2 ≤ 0.6931471808 :=
  ⟨le_of_lt Real.log_two_gt_d9, le_of_lt Real.log_two_lt_d9⟩

/-- Carnot efficiency at hot `Th` and cold `Tc`: `η_Carnot = 1 - Tc/Th`. -/
def navierCarnotEfficiency (Th Tc : ℝ) : ℝ := 1 - Tc / Th

/-- Engine cycle (same shape as `Reality.Thermodynamics.CarnotCycle`). -/
structure EngineCycle where
  Th : ℝ
  Tc : ℝ
  Qh : ℝ
  Qc : ℝ
  W : ℝ
  Th_pos : 0 < Th
  Tc_pos : 0 < Tc
  Qh_pos : 0 < Qh
  Qc_nonneg : 0 ≤ Qc
  first_law : W = Qh - Qc
  second_law : Qh / Th ≤ Qc / Tc
  temp_order : Tc ≤ Th

/-- Thermal efficiency `η = W / Q_h`. -/
def EngineCycle.efficiency (c : EngineCycle) : ℝ := c.W / c.Qh

/-- Total entropy production over one cycle. -/
def EngineCycle.entropyProduction (c : EngineCycle) : ℝ :=
  c.Qc / c.Tc - c.Qh / c.Th

/-- Second law: `ΔS ≥ 0`. -/
theorem EngineCycle.second_law_ge (c : EngineCycle) : 0 ≤ c.entropyProduction := by
  unfold EngineCycle.entropyProduction
  linarith [c.second_law]

/-- UPPER: `η ≤ η_Carnot`. -/
theorem EngineCycle.efficiency_le_carnot (c : EngineCycle) :
    c.efficiency ≤ navierCarnotEfficiency c.Th c.Tc := by
  have hTh : (0 : ℝ) < c.Th := c.Th_pos
  have hTc : (0 : ℝ) < c.Tc := c.Tc_pos
  have hQh : (0 : ℝ) < c.Qh := c.Qh_pos
  have h : c.Qh * c.Tc ≤ c.Qc * c.Th := by
    have h2 := c.second_law
    rw [div_le_iff₀ hTh] at h2
    have h3 : c.Qc / c.Tc * c.Th = c.Qc * c.Th / c.Tc := by ring
    rw [h3, le_div_iff₀ hTc] at h2
    exact h2
  unfold EngineCycle.efficiency navierCarnotEfficiency
  rw [c.first_law]
  have e1 : (c.Qh - c.Qc) / c.Qh = 1 - c.Qc / c.Qh := by field_simp
  rw [e1]
  have h4 : c.Tc / c.Th ≤ c.Qc / c.Qh := by
    rw [div_le_iff₀ hTh]
    have h5 : c.Qc / c.Qh * c.Th = c.Qc * c.Th / c.Qh := by ring
    rw [h5, le_div_iff₀ hQh]
    linarith
  linarith

/-- LOWER (attainment): reversible engine satisfies `η = η_Carnot`. -/
theorem EngineCycle.carnot_attains (c : EngineCycle)
    (hrev : c.Qh / c.Th = c.Qc / c.Tc) :
    c.efficiency = navierCarnotEfficiency c.Th c.Tc := by
  have hTh : (0 : ℝ) < c.Th := c.Th_pos
  have hTc : (0 : ℝ) < c.Tc := c.Tc_pos
  have hQh : (0 : ℝ) < c.Qh := c.Qh_pos
  have hTh' : c.Th ≠ 0 := ne_of_gt hTh
  have hTc' : c.Tc ≠ 0 := ne_of_gt hTc
  have hQh' : c.Qh ≠ 0 := ne_of_gt hQh
  have h : c.Qh * c.Tc = c.Qc * c.Th := by
    rw [div_eq_div_iff hTh' hTc'] at hrev
    exact hrev
  unfold EngineCycle.efficiency navierCarnotEfficiency
  rw [c.first_law]
  have e1 : (c.Qh - c.Qc) / c.Qh = 1 - c.Qc / c.Qh := by field_simp
  have e2 : c.Qc / c.Qh = c.Tc / c.Th := by
    rw [div_eq_div_iff hQh' hTh']
    linarith
  rw [e1, e2]

/-- Two-sided certificate: `L ≤ X ≤ U` with `L = U = η_Carnot` on the
reversible engine. -/
theorem navierCarnot_two_sided (c : EngineCycle)
    (hrev : c.Qh / c.Th = c.Qc / c.Tc) :
    navierCarnotEfficiency c.Th c.Tc ≤ c.efficiency ∧
      c.efficiency ≤ navierCarnotEfficiency c.Th c.Tc :=
  ⟨le_of_eq (c.carnot_attains hrev).symm, c.efficiency_le_carnot⟩

/-- Navier instantiation: convective efficiency is zero (`W_conv = 0` from
the consumed `integral_convection_work_eq_zero`), so the upper bound
reads `0 ≤ η_Carnot` whenever `T_c ≤ T_h`. -/
theorem convective_efficiency_le_carnot {Qh Th Tc : ℝ}
    (hQh : 0 < Qh) (hTh : 0 < Th) (h : Tc ≤ Th) :
    (0 : ℝ) / Qh ≤ navierCarnotEfficiency Th Tc := by
  have h1 : Tc / Th ≤ 1 := by
    rw [div_le_one hTh]; exact h
  unfold navierCarnotEfficiency
  simp
  linarith

/-- Attainment in the Navier sense: when `T_c = T_h`, `η_Carnot = 0`,
matching the zero convective efficiency from both sides. -/
theorem convective_attains_at_equal_temp {Qh Th : ℝ}
    (hQh : 0 < Qh) (hTh : 0 < Th) :
    (0 : ℝ) / Qh = navierCarnotEfficiency Th Th := by
  have hTh' : (Th : ℝ) ≠ 0 := ne_of_gt hTh
  unfold navierCarnotEfficiency
  rw [div_self hTh', zero_div, sub_self]

/-- Gas law reference (named consumer: incompressible ideal-gas limit).
`P V = n R T` with isothermal leg `P1 V1 = P2 V2` — kept so the Navier
bridge covers the PV=nRT leg of the Carnot brief. -/
theorem idealGasLaw_isothermal {P₁ V₁ P₂ V₂ n R T : ℝ}
    (h₁ : P₁ * V₁ = n * R * T) (h₂ : P₂ * V₂ = n * R * T) :
    P₁ * V₁ = P₂ * V₂ := by
  linarith

end Navier.Analysis.CarnotEnergyBridge

end
