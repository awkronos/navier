import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial work debit on the moving shell — mirror of the Reality fusion bridge

This module is the Navier-owner half of the thermal bridge landed by lane
FUSION-HEAT-1228. Its Reality twin is
`Reality/Experimental/FusionNavierHeatBridge.lean` in the reality repository
(namespace `Reality.Experimental.FusionNavierHeatBridge`); every definition and
theorem here states the SAME link under IDENTICAL hypotheses, term by term, and
no import edge runs between the two repositories (the self-contained mirror
follows the precedent of `Navier/Analysis/CarnotEnergyBridge.lean`, whose
source of truth is `Reality.Thermodynamics.CarnotCycle`).

The ledger being bridged is the ordinary-water spherical exterior of
`scripts/fusion/navier.py` (129-node moving radial grid `linspace(1, 5, 129)`,
manufactured water material 1000 kg/m^3, 1e-3 Pa s, 0.072 N/m, 1500 m/s):
on the wall law `flux = R^2 * Rdot`, `fluxRate = 2 R Rdot^2 + R^2 Rddot` with
a comoving similar outer boundary at `lam * R` (`lam >= 1` fixed),

    wallStressPower = kineticRate + shellAdvection + shellDissipation.

Why the convective term survives here: `integral_convection_work_eq_zero`
(`Navier/Analysis/EnergyConvectionIntegral.lean`) cancels the convective work
of an incompressible field on ALL of `R^3` only under explicit whole-space
integrability of the kinetic-energy flux and its coordinate derivatives. The
finite moving shell satisfies the pointwise incompressibility (`shell_continuity`
below is the radial-ansatz instance, the eigenvalue sum `-2s + s + s = 0` of
`radial_trace_zero`) but never the whole-space integrability: the flux through
the two spherical boundaries is exactly the `shellAdvection` term, and the
sealed FIXED outer geometry is incompatible with a moving wall
(`sealed_outer_rejects_motion`), mirroring the `rigid_sealed_motion_admitted =
False` control in `scripts/fusion/sonic_bridge.py`.

The debit is viscosity-free (`debit_independent_of_viscosity`): the viscous
credit enters once through the wall traction and cancels the volume
dissipation exactly, so a second credit for viscous dissipation, recirculated
sink heat or modal occupation is rejected by the pinned balance
(`second_credit_vanishes`). Calibration and dimensional failures propagate as
typed absences (`missing_calibration_never_zero`) with the silent-zero
falsifier `raw_debit_silences_bad_geometry`, and the viscous debit carries a
two-sided pin with an attained lower endpoint and an unreachable upper one
(`shell_dissipation_bounds`, `attains_zero_at_degenerate`,
`witness_half_shell`, `bound_attainment_obstruction`).
-/

set_option autoImplicit false
noncomputable section

namespace Navier.Analysis.RadialWorkDebitBridge

/-- Radial pressure relative to the far field for the ansatz `q / r^2`, at an
instant with flux `q` and rate `qdot`. Identical to the reality-side source of
truth `Reality.Experimental.FusionNavier.radialPressure`. -/
def shellRadialPressure (density flux fluxRate radius : ℝ) : ℝ :=
  density * (fluxRate / radius - flux ^ 2 / (2 * radius ^ 4))

/-- The pinned formula, so the mirror cannot silently drift. -/
theorem shellRadialPressure_formula (d q q' r : ℝ) :
    shellRadialPressure d q q' r = d * (q' / r - q ^ 2 / (2 * r ^ 4)) := rfl

/-- Shell kinetic energy on `R <= r <= lam * R` (`shell_kinetic_energy_j`). -/
def shellKinetic (rho flux R lam : ℝ) : ℝ :=
  2 * Real.pi * rho * flux ^ 2 * (1 / R - 1 / (lam * R))

/-- Compressive wall traction `p + 4 mu flux / r^3` (`compressive`). -/
def compressiveTraction (rho mu flux fluxRate r : ℝ) : ℝ :=
  shellRadialPressure rho flux fluxRate r + 4 * mu * flux / r ^ 3

/-- Power delivered through the moving spherical wall (`shell_stress_power_w`). -/
def wallStressPower (rho mu flux fluxRate R lam : ℝ) : ℝ :=
  4 * Real.pi * flux * (compressiveTraction rho mu flux fluxRate R
    - compressiveTraction rho mu flux fluxRate (lam * R))

/-- Shell-integrated viscous dissipation (`shell_viscous_dissipation_w`). -/
def shellDissipation (mu flux R lam : ℝ) : ℝ :=
  16 * Real.pi * mu * flux ^ 2 * (1 / R ^ 3 - 1 / (lam * R) ^ 3)

/-- The shell volume weight of the wall-node viscous production: the shell
dissipation IS `shellCreditWeight R lam * (12 * mu * (flux / R^3)^2)`, so the
shell ledger is the reality-side core rule `radial_work_debit` at wall-node
scale `flux / R^3` with a named nonnegative weight. Mirror of
`Reality.Experimental.FusionNavierHeatBridge.shellCreditWeight`. -/
def shellCreditWeight (R lam : ℝ) : ℝ :=
  (4 / 3) * Real.pi * R ^ 3 * (1 - 1 / lam ^ 3)

theorem shellCreditWeight_nonneg (R lam : ℝ) (hR : 0 < R) (hl : (1 : ℝ) ≤ lam) :
    0 ≤ shellCreditWeight R lam := by
  unfold shellCreditWeight
  have hp : 1 ≤ lam ^ 3 := by
    simpa using (pow_le_pow_left₀ zero_le_one hl 3 : (1 : ℝ) ^ 3 ≤ lam ^ 3)
  have hle : 1 / lam ^ 3 ≤ 1 := by
    have := one_div_le_one_div (by positivity : (0 : ℝ) < lam ^ 3) zero_lt_one |>.mpr hp
    simpa using this
  refine mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hR.le 3)) ?_
  exact sub_nonneg.mpr hle

theorem shell_dissipation_eq_credit_weight (mu flux R lam : ℝ)
    (hR : 0 < R) (hl : (1 : ℝ) ≤ lam) :
    shellCreditWeight R lam * (12 * mu * (flux / R ^ 3) ^ 2)
      = shellDissipation mu flux R lam := by
  unfold shellCreditWeight shellDissipation
  have hl' : lam ≠ 0 := ne_of_gt (by linarith)
  field_simp [ne_of_gt hR, hl', pow_ne_zero]
  ring

/-- Energy carried across the comoving outer boundary at `lam * R` whose wall
speed is the ansatz value `lam * flux / R^2` (`shell_advective_energy_w`). -/
def shellAdvection (rho flux R lam : ℝ) : ℝ :=
  2 * Real.pi * rho * (lam * R) ^ 2 * (flux / (lam * R) ^ 2) ^ 2 *
    (flux / (lam * R) ^ 2 - lam * (flux / R ^ 2))

/-- The radial work debit (`power` in `scripts/fusion/navier.py`). -/
def radialWorkDebit (rho mu flux fluxRate R lam : ℝ) : ℝ :=
  wallStressPower rho mu flux fluxRate R lam
    - shellDissipation mu flux R lam - shellAdvection rho flux R lam

/-- The wall stress power splits exactly into a pressure part plus the shell
dissipation: the viscous credit enters the ledger once. -/
theorem wallStressPower_eq (rho mu flux fluxRate R lam : ℝ) (hR : R ≠ 0) (hl : lam ≠ 0) :
    wallStressPower rho mu flux fluxRate R lam
      = 4 * Real.pi * flux * (shellRadialPressure rho flux fluxRate R
          - shellRadialPressure rho flux fluxRate (lam * R))
        + shellDissipation mu flux R lam := by
  unfold wallStressPower compressiveTraction shellRadialPressure shellDissipation
  field_simp [hR, hl, mul_ne_zero, pow_ne_zero]
  ring

theorem viscous_stress_eq_shell_dissipation (rho mu flux fluxRate R lam : ℝ)
    (hR : R ≠ 0) (hl : lam ≠ 0) :
    wallStressPower rho mu flux fluxRate R lam
      - 4 * Real.pi * flux * (shellRadialPressure rho flux fluxRate R
          - shellRadialPressure rho flux fluxRate (lam * R))
      = shellDissipation mu flux R lam := by
  rw [wallStressPower_eq rho mu flux fluxRate R lam hR hl]
  ring

theorem debit_independent_of_viscosity (rho mu1 mu2 flux fluxRate R lam : ℝ)
    (hR : R ≠ 0) (hl : lam ≠ 0) :
    radialWorkDebit rho mu1 flux fluxRate R lam
      = radialWorkDebit rho mu2 flux fluxRate R lam := by
  unfold radialWorkDebit
  rw [wallStressPower_eq rho mu1 flux fluxRate R lam hR hl,
    wallStressPower_eq rho mu2 flux fluxRate R lam hR hl]
  ring

/-- Main bridge identity, identical to the reality twin: `0 < R` (positive
wall radius), `1 <= lam` (comoving similar moving outer boundary), wall law
`flux = R^2 * Rdot`, `fluxRate = 2 R Rdot^2 + R^2 Rddot`; the radial work
debit equals the shell kinetic energy rate. -/
theorem radial_work_debit_eq_kinetic_rate (rho mu R rdot rddot lam : ℝ)
    (hR : 0 < R) (hl : (1 : ℝ) ≤ lam) :
    radialWorkDebit rho mu (R ^ 2 * rdot) (2 * R * rdot ^ 2 + R ^ 2 * rddot) R lam
      = 2 * Real.pi * rho * R ^ 2 * rdot * (1 - 1 / lam) * (3 * rdot ^ 2 + 2 * R * rddot) := by
  have hR' : R ≠ 0 := ne_of_gt hR
  have hl' : lam ≠ 0 := ne_of_gt (by linarith)
  unfold radialWorkDebit wallStressPower compressiveTraction shellRadialPressure
    shellDissipation shellAdvection
  field_simp [hR', hl', mul_ne_zero, pow_ne_zero]
  ring

/-- Double-credit ban: once the debit is pinned to the kinetic rate, a second
credit `E` — viscous, recirculated heat or modal occupation — on the same
balance forces `E = 0`. -/
theorem second_credit_vanishes (D E dK : ℝ) (h1 : D = dK) (h2 : D + E = dK) : E = 0 := by
  linarith

/-- Radial-ansatz incompressibility: eigenvalues `(-2s, s, s)` sum to zero,
the scalar form of the trace identity used by the reality-side core debit. -/
theorem shell_continuity (flux x : ℝ) :
    -2 * (flux / x ^ 3) + 2 * (flux / x ^ 3) = 0 := by
  ring

theorem shell_dissipation_nonneg (mu flux R lam : ℝ) (hR : 0 < R)
    (hm : 0 ≤ mu) (hl : (1 : ℝ) ≤ lam) :
    0 ≤ shellDissipation mu flux R lam := by
  unfold shellDissipation
  have hlamR : 0 < lam * R := mul_pos (by linarith) hR
  refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hm) (sq_nonneg _)) ?_
  have hle : R ≤ lam * R := by nlinarith
  exact sub_nonneg.mpr ((one_div_le_one_div (pow_pos hlamR 3) (pow_pos hR 3)).mpr
    (pow_le_pow_left₀ hR.le hle 3))

/-- The core debit rule with the shell credit: a ledger supplying at most
`stored + outgoing + shellDissipation` cannot return more than the credit
allows; the identities above show the slack on the moving shell is exactly
this credit — no second loss may be debited, and no second gain may be
credited. Mirror of
`Reality.Experimental.FusionNavierHeatBridge.supply_debits_shell_credit`,
which on the reality side is discharged by the core
`FusionRecirculation.radial_work_debit`. -/
theorem supply_debits_shell_credit {stored outgoing supplied mu flux R lam : ℝ}
    (hR : 0 < R) (hm : 0 ≤ mu) (hl : (1 : ℝ) ≤ lam)
    (hCore : stored + outgoing + shellDissipation mu flux R lam ≤ supplied) :
    stored + outgoing ≤ supplied := by
  have h0 := shell_dissipation_nonneg mu flux R lam hR hm hl
  linarith

/-- Supplied power bounds stored plus outgoing, with the viscous debit as
the slack: the integrated debit rule of the reality-side core
`radial_work_debit`. -/
theorem supply_ge_stored_plus_outgoing (rho mu R rdot rddot lam : ℝ)
    (hR : 0 < R) (hm : 0 ≤ mu) (hl : (1 : ℝ) ≤ lam) :
    2 * Real.pi * rho * R ^ 2 * rdot * (1 - 1 / lam) * (3 * rdot ^ 2 + 2 * R * rddot)
      + shellAdvection rho (R ^ 2 * rdot) R lam
      ≤ wallStressPower rho mu (R ^ 2 * rdot) (2 * R * rdot ^ 2 + R ^ 2 * rddot) R lam := by
  have h := radial_work_debit_eq_kinetic_rate rho mu R rdot rddot lam hR hl
  have hd : 0 ≤ shellDissipation mu (R ^ 2 * rdot) R lam :=
    shell_dissipation_nonneg mu (R ^ 2 * rdot) R lam hR hm hl
  unfold radialWorkDebit at h
  linarith

/-- Two-sided pin on the shell viscous debit. -/
theorem shell_dissipation_bounds (mu flux R lam : ℝ) (hR : 0 < R)
    (hm : 0 ≤ mu) (hl : (1 : ℝ) ≤ lam) :
    0 ≤ shellDissipation mu flux R lam
      ∧ shellDissipation mu flux R lam ≤ 16 * Real.pi * mu * flux ^ 2 / R ^ 3 := by
  have hR' : R ≠ 0 := ne_of_gt hR
  constructor
  · exact shell_dissipation_nonneg mu flux R lam hR hm hl
  · unfold shellDissipation
    have hlamR : 0 < lam * R := mul_pos (by linarith) hR
    have key : 1 / R ^ 3 - 1 / (lam * R) ^ 3 ≤ 1 / R ^ 3 := by
      have : 0 ≤ 1 / (lam * R) ^ 3 := by positivity
      linarith
    have h16 : (0 : ℝ) ≤ 16 * Real.pi * mu * flux ^ 2 := by positivity
    rw [show (16 : ℝ) * Real.pi * mu * flux ^ 2 / R ^ 3
        = 16 * Real.pi * mu * flux ^ 2 * (1 / R ^ 3) by field_simp [hR']]
    exact mul_le_mul_of_nonneg_left key h16

/-- Lower endpoint attained: a degenerate shell (`lam = 1`) dissipates nothing. -/
theorem attains_zero_at_degenerate (mu flux R : ℝ) :
    shellDissipation mu flux R 1 = 0 := by
  unfold shellDissipation
  ring

/-- Exact witness at half radius ratio: the geometric factor is pinned. -/
theorem witness_half_shell (mu flux R : ℝ) (hR : R ≠ 0) :
    shellDissipation mu flux R 2 = 14 * Real.pi * mu * flux ^ 2 / R ^ 3 := by
  unfold shellDissipation
  field_simp [hR, pow_ne_zero]
  ring

/-- Obstruction to attaining the upper endpoint: for finite `lam` the debit
is STRICTLY below `16 pi mu flux^2 / R^3`. -/
theorem bound_attainment_obstruction (mu flux R lam : ℝ) (hR : 0 < R)
    (hm : 0 < mu) (hf : flux ≠ 0) (hl : (1 : ℝ) ≤ lam) :
    shellDissipation mu flux R lam < 16 * Real.pi * mu * flux ^ 2 / R ^ 3 := by
  unfold shellDissipation
  have pos : (0 : ℝ) < 1 / (lam * R) ^ 3 := by positivity
  have h16 : (0 : ℝ) < 16 * Real.pi * mu * flux ^ 2 := by positivity
  have key : 1 / R ^ 3 - 1 / (lam * R) ^ 3 < 1 / R ^ 3 := by linarith
  rw [show (16 : ℝ) * Real.pi * mu * flux ^ 2 / R ^ 3
      = 16 * Real.pi * mu * flux ^ 2 * (1 / R ^ 3) by field_simp [ne_of_gt hR]]
  exact mul_lt_mul_of_pos_left key h16

/-- Fixed sealed outer geometry: the imbalance equals the full volume flux
(the `expected_rigid_error` of `scripts/fusion/sonic_bridge.py`). -/
def sealedOuterMassImbalance (rho flux : ℝ) : ℝ := 4 * Real.pi * rho * flux

/-- A sealed, fixed outer boundary rejects any moving wall. -/
theorem sealed_outer_rejects_motion (rho flux : ℝ) (hρ : 0 < rho) (hf : flux ≠ 0) :
    sealedOuterMassImbalance rho flux ≠ 0 := by
  unfold sealedOuterMassImbalance
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hρ)) hf

/-- Liquid calibration: density and viscosity must be measured before any
debit is assigned a value. -/
structure LiquidCalibration where
  density : ℝ
  viscosity : ℝ
  hρ : 0 < density

/-- The debit of an uncalibrated liquid is a typed absence, not a number. -/
def calibratedDebit (c : Option LiquidCalibration) (flux fluxRate R lam : ℝ) : Option ℝ :=
  c.map fun w => radialWorkDebit w.density w.viscosity flux fluxRate R lam

/-- Missing calibration never becomes zero. -/
theorem missing_calibration_never_zero (flux fluxRate R lam : ℝ) :
    calibratedDebit none flux fluxRate R lam = none
      ∧ calibratedDebit none flux fluxRate R lam ≠ some 0 := by
  simp [calibratedDebit]

/-- Dimensional failure is silent in the raw formula at `R = 0`: the
falsifier showing why `0 < R` guards the bridge identity. -/
theorem raw_debit_silences_bad_geometry (rho mu flux fluxRate lam : ℝ) :
    radialWorkDebit rho mu flux fluxRate 0 lam = 0 := by
  unfold radialWorkDebit wallStressPower compressiveTraction shellRadialPressure
    shellDissipation shellAdvection
  simp

/-- Antiderivative of the pointwise viscous production against the shell
area: `(12 mu (flux/r^3)^2) * (4 pi r^2)`, the integrand whose radial
integral is `shellDissipation`. -/
def dissipationPotential (mu flux r : ℝ) : ℝ :=
  -(16 : ℝ) * Real.pi * mu * flux ^ 2 / r ^ 3

theorem shell_dissipation_eq_potential_diff (mu flux R lam : ℝ)
    (hR : R ≠ 0) (hl : lam ≠ 0) :
    shellDissipation mu flux R lam
      = dissipationPotential mu flux (lam * R) - dissipationPotential mu flux R := by
  unfold shellDissipation dissipationPotential
  field_simp [hR, hl, mul_ne_zero, pow_ne_zero]
  ring

theorem dissipation_potential_hasDerivAt (mu flux r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (dissipationPotential mu flux)
      (12 * mu * (flux / r ^ 3) ^ 2 * (4 * Real.pi * r ^ 2)) r := by
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * r ^ 2) r := hasDerivAt_pow 3 r
  convert
    (hasDerivAt_const r (-(16 : ℝ) * Real.pi * mu * flux ^ 2)).div h3 (pow_ne_zero 3 hr)
    using 1
  · unfold dissipationPotential
    rfl
  · field_simp [hr, pow_ne_zero]
    ring

end Navier.Analysis.RadialWorkDebitBridge
