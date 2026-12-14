import Navier.Analysis.WienerHigherEnergy
import Navier.Analysis.WienerH3DampedProducer
import Navier.Analysis.WienerRestartLeaf
import Navier.Analysis.WienerGradLog
import Navier.Analysis.EnvelopePropagation
import Navier.Analysis.HorizonFreeBudgetRestart
import Navier.Analysis.EnvelopeFourierUniqueness
import Navier.Analysis.AprioriCriticalControlQuantifiers
import Navier.Analysis.SobolevInterpolation

/-!
# The `E`-form `H³` rate board: discharging the Y-form board's differentiability gap

`WienerH3DampedProducer.H3DampedRateBoard` asks for a `HasDerivWithinAt` of
`t ↦ profH3 (a t)` on `[0,T)`, i.e. differentiability of the *square root* of the
weighted energy at every point, including energy zeros.  That is not available:
`WienerHigherEnergy.hasDerivAt_EWk` differentiates the energy `EWk 3 w` itself on
`(0,T)`, and a `√`-differentiability failure at an energy zero is real
(`E3 ~ (s-t₀)^{3/2}` has no finite derivative for `√E3` at `t₀`).  This module
re-states the board in the `E`-form, working with `Z = log(1 + EWk 3 w)` directly:

* §1 — bridges (proved): `profH3 (w t) ^ 2 = EWk 3 w t` and
  `profL2 (w t) ^ 2 = EWk 0 w t`, so the Y-form datum bounds `Y₀`/`E₀` are the same
  bounds on the energies, and the `h3F` finish consumes them unchanged.
* §2 — dissipation (proved): `(EWk 3)^(4/3) ≤ EWk 4 · (EWk 0)^(1/3)` from
  `SobolevInterpolation.lintegral_interpolation` at `s = 3`, with the real/rpow
  conversions done through `ENNReal`.
* §3 — the threshold slot in `E`-form (proved): `Z' ≤ (C/2)·y·(c + Z)` above
  `Λ = log(1 + (C/κ)³)`, where `κ = ν·E₀^(−2/3)`. Viscosity absorbs the
  vorticity-division logarithmic losses directly.
* §4 — `H3DampedRateBoardE` (named residual) and the producer: the derivative
  identity for `EWk 3 w` is the content of `hasDerivAt_EWk` +
  `integral_weighted_dW` given the mild fixed point, so the board keeps it as a
  clause; the endpoint `t = 0` is handled by a `δ`-shift and an `ε`-limit, since
  `HasDerivAt` is only available on the open interval.
* §5 — the crown: `BoardE + APrioriIn R bkmVorticityControl → WholeSpaceGlobalRegularity`.

**Next obligations (exact).**  (i) The trilinear bound
`2·Re TW3 ≤ C·y·(1 + log(1+√E3/y) + log(1+E0/y))·E3` on Wiener pieces: by ledger
F-025 this must come from the physical-side `‖∇u‖∞` (div-free commutator /
Kato–Ponce), *not* from the Wiener L1 mass.  (ii) Exhibiting `BoardE`: the
`HasDerivAt` clause needs the mild fixed point `hfix` on the piece (supplied by
`WienerPiece`), along with a single `Good` family `w` glued across pieces
(global Rep family). The first Fourier moment gives `vortLevel` continuity.  (iii)
`APrioriIn RegularOnCompacts bkmVorticityControl` (the BKM a priori, Clay-hard).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ENNReal NNReal FourierTransform ContDiff ComplexConjugate BigOperators

namespace Navier.Analysis.WienerH3PieceBalance

open Navier Navier.Breakdown
open Navier.Analysis.ContinuousLeiLinSpace
open Navier.Analysis.WienerSobolevL1
open Navier.Analysis.WienerRestartLeaf
open Navier.Analysis.WienerGradLog
open Navier.Analysis.WienerHigherEnergy
open Navier.Analysis.WienerEnergy
open Navier.Analysis.WienerPointwiseODE
open Navier.Analysis.WienerH3DampedProducer
open Navier.Analysis.HorizonFreeBudgetRestart
open Navier.Analysis.EnvelopeFourierUniqueness
open Navier.Analysis.AprioriCriticalControlQuantifiers
open Navier.Analysis.EnvelopePropagation (threshold_gronwall_uniform_of_continuousRate)
open Navier.Analysis.ClassDecomposition
open Navier.Analysis.CriticalControlDecomposition

/-! ## 1. The `prof`-to-`EWk` bridges -/

/-- The `Ḣ³` profile energy is the third weighted energy of the constant family. -/
theorem profH3_sq_eq_EWk3 (w : ℝ → ES → ComplexSpace) (t : ℝ) :
    profH3 (w t) ^ 2 = EWk 3 w t := by
  rw [← integral_profH3Density (w t)]
  unfold EWk
  exact integral_congr_ae (Eventually.of_forall fun ξ => by
    norm_num [eWk, eW, profH3Density, profL2Density])

/-- The `L²` profile energy is the zeroth weighted energy of the constant family. -/
theorem profL2_sq_eq_EWk0 (w : ℝ → ES → ComplexSpace) (t : ℝ) :
    profL2 (w t) ^ 2 = EWk 0 w t := by
  rw [← integral_profL2Density (w t)]
  unfold EWk
  exact integral_congr_ae (Eventually.of_forall fun ξ => by
    simp [eWk, eW, profL2Density])

/-- The real Wiener representative carries the physical energy, with the
normalization factor of `physU`. -/
theorem profL2_sq_eq_kineticEnergy {u : VelocityEvolution} {t : ℝ}
    {a : ES → ComplexSpace} (hr : Rep (u t) a) :
    profL2 a ^ 2 = (2 * Real.pi) ^ 2 * kineticEnergy u t := by
  let c : ℝ := 1 / (2 * Real.pi)
  obtain ⟨A, -, hb⟩ := hr.bdd
  have hfin (i : Fin 3) : (∫⁻ ξ, ‖a ξ i‖ₑ ^ 2) ≠ ⊤ :=
    WienerLocalClassical.lintegral_sq_ne_top (hr.datum.integrable i)
      (hb.mono fun ξ h => h i)
  have hsq (i : Fin 3) : Integrable (fun ξ => ‖a ξ i‖ ^ 2) :=
    WienerLocalClassical.integrable_norm_sq_of_lintegral'
      (hr.datum.integrable i).aestronglyMeasurable (hfin i)
  have hPl (i : Fin 3) :
      ∫⁻ y, ‖𝓕⁻ (fun ξ => a ξ i) y‖ₑ ^ 2 = ∫⁻ ξ, ‖a ξ i‖ₑ ^ 2 :=
    FourierL2Agree.lintegral_sq_fourierInv_eq (hr.datum.integrable i)
      ((memLp_two_iff_integrable_sq_norm
        (hr.datum.integrable i).aestronglyMeasurable).mpr (hsq i))
  have hinv (i : Fin 3) : Integrable (fun y => ‖𝓕⁻ (fun ξ => a ξ i) y‖ ^ 2) :=
    WienerLocalClassical.integrable_norm_sq_of_lintegral'
      (WienerSmoothPath.continuous_fourierInv (hr.datum.integrable i)).aestronglyMeasurable
      ((hPl i).trans_ne (hfin i))
  have hP (i : Fin 3) : ∫ y, ‖𝓕⁻ (fun ξ => a ξ i) y‖ ^ 2 = ∫ ξ, ‖a ξ i‖ ^ 2 :=
    WienerPiece.integral_sq_eq_of_lintegral (hinv i) (hsq i) (hPl i)
  have hreal (i : Fin 3) (y : ES) : (𝓕⁻ (fun ξ => a ξ i) y).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [WienerReality.conj_fourierInv]
    refine WienerSmoothPath.fourierInv_congr ?_ y
    filter_upwards [hr.datum.sym i] with ξ hξ
    simp [WienerReality.reflC, hξ]
  have hpoint (x : Space) : ∑ i : Fin 3, (u t x i) ^ 2 =
      c ^ 2 * ∑ i : Fin 3, ‖𝓕⁻ (fun ξ => a ξ i)
        (ContinuousLeiLinPhysicalVelocity.euclidPoint x)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hr.eq x]
    exact WienerLocalClassical.physU_sq_eq (fun _ => a) 0 x i (hreal i _)
  have hsum : ∑ i : Fin 3, (∫ ξ, ‖a ξ i‖ ^ 2) = profL2 a ^ 2 := by
    rw [← integral_profL2Density, ← integral_finsetSum _ (fun i _ => hsq i)]
    rfl
  have hK : kineticEnergy u t = c ^ 2 * profL2 a ^ 2 := by
    unfold kineticEnergy
    simp_rw [hpoint]
    rw [WienerLocalClassical.integral_space_euclid
      (fun y => c ^ 2 * ∑ i : Fin 3, ‖𝓕⁻ (fun ξ => a ξ i) y‖ ^ 2),
      MeasureTheory.integral_const_mul,
      integral_finsetSum _ (fun i _ => hinv i)]
    simp_rw [hP, hsum]
  have hc : (2 * Real.pi) ^ 2 * c ^ 2 = 1 := by
    dsimp [c]
    field_simp [Real.pi_ne_zero]
  rw [hK, ← mul_assoc, hc, one_mul]

/-- The weighted energy density is pointwise nonnegative. -/
theorem eWk_nonneg (w : ℝ → ES → ComplexSpace) (k : ℕ) (t : ℝ) (ξ : ES) :
    0 ≤ eWk k w t ξ := by
  unfold eWk eW
  exact mul_nonneg (pow_nonneg (norm_nonneg _) _)
    (Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) 2)

/-- The weighted energies are nonnegative. -/
theorem EWk_nonneg (w : ℝ → ES → ComplexSpace) (k : ℕ) (t : ℝ) :
    0 ≤ EWk k w t := by
  unfold EWk
  exact MeasureTheory.integral_nonneg fun ξ => eWk_nonneg w k t ξ

/-! ## 2. The dissipation lower bound (`s = 3`) -/

/-- The real power of a nonnegative ofReal weight. -/
theorem ofReal_rpow_ofReal (r p : ℝ) (hr : 0 ≤ r) (hp : 0 ≤ p) :
    (ENNReal.ofReal r) ^ p = ENNReal.ofReal (r ^ p) := by
  rw [← ENNReal.ofReal_rpow_of_nonneg hr hp]

/-- **The dissipation lower bound.**  From `SobolevInterpolation.lintegral_interpolation`
at `s = 3` with `W = ‖ξ‖²`, `g = eW`: `(EWk 3)^(4/3) ≤ EWk 4 · (EWk 0)^(1/3)`,
i.e. `EWk 4 ≥ EWk 3^(4/3) / EWk 0^(1/3)`. -/
theorem EWk_dissipation {T : ℝ} {w : ℝ → ES → ComplexSpace} (hG : Good T w) {t : ℝ}
    (hI0 : Integrable (eWk 0 w t)) (hI3 : Integrable (eWk 3 w t))
    (hI4 : Integrable (eWk 4 w t)) :
    (EWk 3 w t) ^ (4 / 3 : ℝ) ≤ EWk 4 w t * (EWk 0 w t) ^ (1 / 3 : ℝ) := by
  have hWm : AEMeasurable (fun ξ : ES => ENNReal.ofReal (‖ξ‖ ^ 2)) volume :=
    (ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).measurable)).aemeasurable
  have hgm : AEMeasurable (fun ξ : ES => ENNReal.ofReal (eW w t ξ)) volume :=
    (ENNReal.measurable_ofReal.comp (measurable_eW hG t)).aemeasurable
  have hW3 : ∀ ξ : ES, (ENNReal.ofReal (‖ξ‖ ^ 2)) ^ ((3 : ℝ) + 1) *
        ENNReal.ofReal (eW w t ξ) = ENNReal.ofReal (eWk 4 w t ξ) := by
    intro ξ
    have h1 : (ENNReal.ofReal (‖ξ‖ ^ 2)) ^ ((3 : ℝ) + 1) = ENNReal.ofReal (‖ξ‖ ^ 8) := by
      rw [ofReal_rpow_ofReal _ _ (pow_nonneg (norm_nonneg _) 2) (by norm_num)]
      congr 1
      rw [show ((3 : ℝ) + 1) = ((8 : ℕ) : ℝ) / 2 by norm_num, ← Real.rpow_natCast ‖ξ‖ 2,
        ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * (((8 : ℕ) : ℝ) / 2) = ((8 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast ‖ξ‖ 8
    rw [h1, ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) 8)]
    rfl
  have hW3' : ∀ ξ : ES, (ENNReal.ofReal (‖ξ‖ ^ 2)) ^ (3 : ℝ) *
        ENNReal.ofReal (eW w t ξ) = ENNReal.ofReal (eWk 3 w t ξ) := by
    intro ξ
    have h1 : (ENNReal.ofReal (‖ξ‖ ^ 2)) ^ (3 : ℝ) = ENNReal.ofReal (‖ξ‖ ^ 6) := by
      rw [ofReal_rpow_ofReal _ _ (pow_nonneg (norm_nonneg _) 2) (by norm_num)]
      congr 1
      rw [show (3 : ℝ) = ((6 : ℕ) : ℝ) / 2 by norm_num, ← Real.rpow_natCast ‖ξ‖ 2,
        ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * (((6 : ℕ) : ℝ) / 2) = ((6 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast ‖ξ‖ 6
    rw [h1, ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) 6)]
    rfl
  have hId4 : ∫⁻ ξ : ES, (ENNReal.ofReal (‖ξ‖ ^ 2)) ^ ((3 : ℝ) + 1) *
        ENNReal.ofReal (eW w t ξ) ∂volume = ENNReal.ofReal (EWk 4 w t) := by
    rw [lintegral_congr hW3]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hI4
      (Eventually.of_forall fun ξ => eWk_nonneg w 4 t ξ)).symm
  have hId3 : ∫⁻ ξ : ES, (ENNReal.ofReal (‖ξ‖ ^ 2)) ^ (3 : ℝ) *
        ENNReal.ofReal (eW w t ξ) ∂volume = ENNReal.ofReal (EWk 3 w t) := by
    rw [lintegral_congr hW3']
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hI3
      (Eventually.of_forall fun ξ => eWk_nonneg w 3 t ξ)).symm
  have hId0 : ∫⁻ ξ : ES, ENNReal.ofReal (eW w t ξ) ∂volume = ENNReal.ofReal (EWk 0 w t) := by
    have heq : (fun ξ => ENNReal.ofReal (eW w t ξ)) = fun ξ => ENNReal.ofReal (eWk 0 w t ξ) := by
      funext ξ
      congr 1
      unfold eWk eW
      simp
    rw [heq]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hI0
      (Eventually.of_forall fun ξ => eWk_nonneg w 0 t ξ)).symm
  have hH := Navier.Analysis.SobolevInterpolation.lintegral_interpolation (s := (3 : ℝ))
    (by norm_num) hWm hgm
  rw [hId3, hId0, hId4] at hH
  have hfin : (ENNReal.ofReal (EWk 0 w t)) ^ (1 / ((3 : ℝ) + 1)) *
      (ENNReal.ofReal (EWk 4 w t)) ^ ((3 : ℝ) / ((3 : ℝ) + 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hreal := ENNReal.toReal_mono hfin hH
  rw [ENNReal.toReal_ofReal (EWk_nonneg w 3 t), ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (EWk_nonneg w 0 t),
    ENNReal.toReal_ofReal (EWk_nonneg w 4 t)] at hreal
  have hnn0 : 0 ≤ EWk 0 w t := EWk_nonneg w 0 t
  have hnn4 : 0 ≤ EWk 4 w t := EWk_nonneg w 4 t
  have hnn3 : 0 ≤ EWk 3 w t := EWk_nonneg w 3 t
  have hpow := Real.rpow_le_rpow hnn3 hreal (by norm_num : (0 : ℝ) ≤ 4 / 3)
  rw [Real.mul_rpow (Real.rpow_nonneg hnn0 _) (Real.rpow_nonneg hnn4 _),
    ← Real.rpow_mul hnn0, ← Real.rpow_mul hnn4] at hpow
  have e0 : (1 / ((3 : ℝ) + 1)) * (4 / 3) = 1 / 3 := by norm_num
  have e4 : ((3 : ℝ) / ((3 : ℝ) + 1)) * (4 / 3) = 1 := by norm_num
  rw [e0, e4, Real.rpow_one, mul_comm] at hpow
  exact hpow

/-! ## 3. The threshold slot in `E`-form -/

/-- The constant in the logarithmic energy bracket. -/
def h3EZBracket (E₀ : ℝ) : ℝ := 2 + 2 * Real.log E₀

theorem h3EZBracket_nonneg {E₀ : ℝ} (hE₀ : 1 ≤ E₀) : 0 ≤ h3EZBracket E₀ := by
  unfold h3EZBracket
  linarith [Real.log_nonneg hE₀]

/-- The threshold inequality in the energy variable. Both logarithmic losses
from dividing by the vorticity are absorbed by viscosity above an explicit
threshold. The remaining logarithm of the square root contributes one half
of the log-energy coefficient. -/
theorem h3EZ_threshold_ineq {C κ E₀ E loss TR y : ℝ} (hC : 0 ≤ C)
    (hκ : 0 < κ) (hE₀ : 1 ≤ E₀) (hy : 0 ≤ y) (hE : 0 ≤ E)
    (hthreshold : (C / κ) ^ 3 ≤ E)
    (hTri : 2 * TR ≤ C * y *
        (1 + Real.log (1 + Real.sqrt E / y) + Real.log (1 + E₀ / y)) * E)
    (hDiss : κ * E ^ (4 / 3 : ℝ) ≤ loss) :
    (-2 * loss + 2 * TR) / (1 + E) ≤ (C / 2) * y * (h3EZBracket E₀ + Real.log (1 + E)) := by
  have hEn : 0 < 1 + E := by linarith
  have hBudget : 0 ≤ (C / 2) * y * (h3EZBracket E₀ + Real.log (1 + E)) :=
    mul_nonneg (mul_nonneg (div_nonneg hC (by norm_num)) hy)
      (add_nonneg (h3EZBracket_nonneg hE₀) (Real.log_nonneg (by linarith)))
  by_cases hy0 : y = 0
  · subst y
    simp only [mul_zero, zero_mul] at hTri ⊢
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [le_trans (mul_nonneg hκ.le (Real.rpow_nonneg hE _)) hDiss]) hEn.le
  have hypos := lt_of_le_of_ne hy (Ne.symm hy0)
  have hE₀pos : 0 < E₀ := zero_lt_one.trans_le hE₀
  have hInvpos : 0 < 1 + 1 / y := by positivity
  have hLogY : Real.log (1 + Real.sqrt E / y) ≤
      Real.log (1 + E) / 2 + Real.log (1 + 1 / y) := by
    rw [← Real.log_sqrt hEn.le, ← Real.log_mul (Real.sqrt_pos.2 hEn).ne' hInvpos.ne']
    refine Real.log_le_log (by positivity) ?_
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + E) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ 1 + E by linarith)
    have h2 := div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt (show E ≤ 1 + E by linarith)) hy
    rw [mul_add, mul_one, mul_one_div]
    linarith
  have hLog0 : Real.log (1 + E₀ / y) ≤ Real.log E₀ + Real.log (1 + 1 / y) := by
    rw [← Real.log_mul hE₀pos.ne' hInvpos.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [mul_add, mul_one, mul_one_div]
    linarith
  have hLogYm := mul_le_mul_of_nonneg_left hLogY hy
  have hLog0m := mul_le_mul_of_nonneg_left hLog0 hy
  have hInv := DampedThresholdGronwall.mul_log_one_add_inv_le hy
  have hBracket :
      y * (1 + Real.log (1 + Real.sqrt E / y) + Real.log (1 + E₀ / y)) ≤
        y * ((h3EZBracket E₀ + Real.log (1 + E)) / 2) + 2 := by
    unfold h3EZBracket
    simp only [mul_add, mul_one] at hLogYm hLog0m ⊢
    linarith
  have hroot : C / κ ≤ E ^ (1 / 3 : ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg (div_nonneg hC hκ.le) 3) hthreshold
      (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast (C / κ) 3, ← Real.rpow_mul (div_nonneg hC hκ.le),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    exact h
  have hCE : C * E ≤ loss := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp hroot) hE
    have hrpow : E ^ (4 / 3 : ℝ) = E ^ (1 / 3 : ℝ) * E := by
      rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num,
        Real.rpow_add_of_nonneg hE (by norm_num) (by norm_num), Real.rpow_one]
    rw [hrpow] at hDiss
    exact h.trans (by simpa only [mul_comm (E ^ (1 / 3 : ℝ)) κ, mul_assoc] using hDiss)
  have hTri' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBracket hC) hE
  refine (div_le_iff₀ hEn).mpr ?_
  have hRate := mul_le_mul_of_nonneg_left (show E ≤ 1 + E by linarith) hBudget
  linarith [hTri, hTri', hRate, hCE]

/-- Absorbing logarithmic growth by dissipation at the energy scale leaves
one sixth of the logarithmic energy in the rate. -/
theorem h3EZ_sixth_threshold_ineq {C κ E₀ E loss TR y : ℝ} (hC : 0 ≤ C)
    (hκ : 0 < κ) (hE₀ : 1 ≤ E₀) (hy : 0 ≤ y) (hE : 1 ≤ E)
    (hTri : 2 * TR ≤ C * y *
        (1 + Real.log (1 + Real.sqrt E / y) + Real.log (1 + E₀ / y)) * E)
    (hDiss : κ * E ^ (4 / 3 : ℝ) ≤ loss) :
    (-2 * loss + 2 * TR) / (1 + E) ≤ (C / 6) * y *
      (6 * (1 + Real.log E₀ + 2 * Real.log (1 + C / κ)) + Real.log (1 + E)) := by
  have hEn : 0 ≤ E := zero_le_one.trans hE
  have hEpos : 0 < E := zero_lt_one.trans_le hE
  have hDen : 0 < 1 + E := by positivity
  have hE₀pos : 0 < E₀ := zero_lt_one.trans_le hE₀
  let q := 1 + C / κ
  have hq1 : 1 ≤ q := by dsimp [q]; linarith [div_nonneg hC hκ.le]
  have hq : 0 < q := zero_lt_one.trans_le hq1
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hlog₀ : 0 ≤ Real.log E₀ := Real.log_nonneg hE₀
  have hlogE : 0 ≤ Real.log (1 + E) := Real.log_nonneg (by linarith)
  have hBudget : 0 ≤ (C / 6) * y *
      (6 * (1 + Real.log E₀ + 2 * Real.log q) + Real.log (1 + E)) := by positivity
  by_cases hy0 : y = 0
  · subst y
    simp only [mul_zero, zero_mul] at hTri ⊢
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [le_trans (mul_nonneg hκ.le (Real.rpow_nonneg hEn _)) hDiss]) hDen.le
  have hypos := lt_of_le_of_ne hy (Ne.symm hy0)
  let x := E ^ (1 / 3 : ℝ) / y
  have hx : 0 ≤ x := div_nonneg (Real.rpow_nonneg hEn _) hy
  have hxpos : 0 < 1 + x := by linarith
  have hEx : 1 ≤ E ^ (1 / 3 : ℝ) := Real.one_le_rpow hE (by norm_num)
  have hE6 : 1 ≤ E ^ (1 / 6 : ℝ) := Real.one_le_rpow hE (by norm_num)
  have hsplit : Real.sqrt E = E ^ (1 / 6 : ℝ) * E ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hEpos]
    norm_num
  have hLogY : Real.log (1 + Real.sqrt E / y) ≤
      Real.log (1 + E) / 6 + Real.log (1 + x) := by
    have hstep : Real.log (1 + Real.sqrt E / y) ≤
        Real.log (E ^ (1 / 6 : ℝ) * (1 + x)) := by
      refine Real.log_le_log (by positivity) ?_
      rw [hsplit, mul_div_assoc, mul_add, mul_one]
      exact add_le_add_left hE6 _
    rw [Real.log_mul (Real.rpow_pos_of_pos hEpos _).ne' hxpos.ne', Real.log_rpow hEpos] at hstep
    linarith [Real.log_le_log hEpos (show E ≤ 1 + E by linarith)]
  have hLog₀ : Real.log (1 + E₀ / y) ≤ Real.log E₀ + Real.log (1 + x) := by
    rw [← Real.log_mul hE₀pos.ne' hxpos.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [mul_add, mul_one]
    have hEratio := div_le_div_of_nonneg_right hEx hy
    have hRat := mul_le_mul_of_nonneg_left hEratio hE₀pos.le
    rw [mul_one_div] at hRat
    exact add_le_add hE₀ hRat
  have hCost : C * Real.log (1 + x) ≤ C * Real.log q + κ * x := by
    have hLog : Real.log (1 + x) ≤ Real.log q + x / q := by
      have hz : 0 < 1 + x / q := by positivity
      have hlo := Real.log_le_sub_one_of_pos hz
      have hle : Real.log (1 + x) ≤ Real.log (q * (1 + x / q)) := by
        refine Real.log_le_log hxpos ?_
        rw [mul_add, mul_one, show q * (x / q) = x by field_simp]
        linarith
      rw [Real.log_mul hq.ne' hz.ne'] at hle
      linarith
    have hmul := mul_le_mul_of_nonneg_left hLog hC
    have hCq : C / q ≤ κ := by
      apply (div_le_iff₀ hq).mpr
      dsimp [q]
      rw [mul_add, mul_one, show κ * (C / κ) = C by field_simp]
      linarith
    have hRest := mul_le_mul_of_nonneg_right hCq hx
    rw [mul_add, show C * (x / q) = (C / q) * x by ring] at hmul
    linarith
  have hTr := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl (1 : ℝ)) hLogY) hLog₀) hC
  have hTr' : C * (1 + Real.log (1 + Real.sqrt E / y) + Real.log (1 + E₀ / y)) ≤
      C * (1 + Real.log E₀ + 2 * Real.log q + Real.log (1 + E) / 6) + 2 * κ * x := by
    linarith
  have hTri' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTr' hy) hEn
  have hCancel : y * (2 * κ * x) * E = 2 * (κ * E ^ (4 / 3 : ℝ)) := by
    dsimp [x]
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num,
      Real.rpow_add_of_nonneg hEn (by norm_num) (by norm_num), Real.rpow_one]
    field_simp
  have hNum : -2 * loss + 2 * TR ≤
      (C / 6) * y * (6 * (1 + Real.log E₀ + 2 * Real.log q) + Real.log (1 + E)) * E := by
    linarith
  exact (div_le_iff₀ hDen).mpr <| hNum.trans
    (mul_le_mul_of_nonneg_left (show E ≤ 1 + E by linarith) hBudget)

/-! ## 4. The `E`-form rate board and the producer -/

/-- Compact-strip first derivative bounds keep the preterminal vorticity
supremum finite. -/
theorem vorticityRate_ne_top_of_regularOnCompacts {T : ℝ}
    {u : VelocityEvolution} {p : PressureEvolution} (hR : RegularOnCompacts T u p)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) T) : vorticityRate u t ≠ ⊤ := by
  obtain ⟨K, hstrip⟩ := hR t ht.2
  have hsup := (hstrip t ⟨ht.1, le_rfl⟩).2.2.2.1
  have hK : 0 ≤ K := (norm_nonneg (u t 0)).trans (hsup.1 0)
  have hcurl (x : Space) : ‖Vorticity.vorticity u t x‖ ≤ 2 * K := by
    have hcoord (i j : Fin 3) : ‖(fderiv ℝ (u t) x (basisVector i)) j‖ ≤ K :=
      (norm_le_pi_norm _ j).trans (hsup.2 x i)
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * K)).mpr fun i => ?_
    change ‖Vorticity.staticCurl (u t) x i‖ ≤ 2 * K
    fin_cases i
    · change ‖Vorticity.staticCurl (u t) x 0‖ ≤ 2 * K
      rw [LittlewoodPaleyBlock.staticCurl_comp_zero]
      exact (norm_sub_le _ _).trans (by linarith [hcoord 1 2, hcoord 2 1])
    · change ‖Vorticity.staticCurl (u t) x 1‖ ≤ 2 * K
      rw [LittlewoodPaleyBlock.staticCurl_comp_one]
      exact (norm_sub_le _ _).trans (by linarith [hcoord 2 0, hcoord 0 2])
    · change ‖Vorticity.staticCurl (u t) x 2‖ ≤ 2 * K
      rw [LittlewoodPaleyBlock.staticCurl_comp_two]
      exact (norm_sub_le _ _).trans (by linarith [hcoord 0 1, hcoord 1 0])
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.sqrt 3 * (2 * K)))
    ENNReal.ofReal_ne_top (iSup_le fun x => ENNReal.ofReal_le_ofReal ?_)
  exact (OfficialABEncoding.officialEuclideanNorm_le _).trans
    (mul_le_mul_of_nonneg_left (hcurl x) (Real.sqrt_nonneg 3))

/-- A represented Wiener evolution has a continuous vorticity rate.
Dominated convergence in the first Fourier moment gives convergence of all
first derivatives uniformly in space. The vorticity supremum preserves that
modulus of continuity. -/
theorem continuousOn_vortLevel_of_good_rep {T : ℝ}
    {u : VelocityEvolution} {p : PressureEvolution} (hR : RegularOnCompacts T u p)
    {w : ℝ → ES → ComplexSpace} (hG : Good T w)
    (hrep : ∀ t ∈ Ico (0 : ℝ) T, Rep (u t) (w t)) :
    ContinuousOn (vortLevel u) (Ico (0 : ℝ) T) := by
  obtain ⟨hm, M, hM, hb, hmom, hc⟩ := hG
  let g (s t : ℝ) (ξ : ES) := ‖ξ‖ * ‖w t ξ - w s ξ‖
  let D (s t : ℝ) := ∫ ξ, g s t ξ
  let B (ξ : ES) := 2 * (‖ξ‖ * (M ξ).toReal)
  have hB : Integrable B := by
    simpa only [B, pow_one] using (integrable_weight_toReal hM hmom 1).const_mul 2
  have hmeas (s t : ℝ) : AEStronglyMeasurable (g s t) :=
    continuous_norm.aestronglyMeasurable.mul (((hm t).sub (hm s)).norm.aestronglyMeasurable)
  have hdom (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
      ∀ᵐ ξ ∂(volume : Measure ES), ‖g s t ξ‖ ≤ B ξ := by
    filter_upwards [hb, ae_lt_top hM (lintegral_ne_top_of_mom hmom)] with ξ hξ hfin
    have hnorm (r : ℝ) (hr : r ∈ Icc 0 T) : ‖w r ξ‖ ≤ (M ξ).toReal := by
      simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using
        ENNReal.toReal_mono hfin.ne (hξ r hr)
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [g]; positivity)]
    dsimp [g, B]
    calc
      ‖ξ‖ * ‖w t ξ - w s ξ‖ ≤ ‖ξ‖ * (‖w t ξ‖ + ‖w s ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖ξ‖ * ((M ξ).toReal + (M ξ).toReal) :=
        mul_le_mul_of_nonneg_left (add_le_add (hnorm t ht) (hnorm s hs)) (norm_nonneg _)
      _ = 2 * (‖ξ‖ * (M ξ).toReal) := by ring
  have hDnn (s t : ℝ) : 0 ≤ D s t :=
    integral_nonneg fun ξ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hDsym (s t : ℝ) : D t s = D s t := by
    apply MeasureTheory.integral_congr_ae
    exact Eventually.of_forall fun ξ => by simp only [g, norm_sub_rev (w s ξ) (w t ξ)]
  have hDcont (s : ℝ) (hs : s ∈ Icc 0 T) : ContinuousOn (D s) (Icc 0 T) := by
    refine continuousOn_of_dominated (bound := B) (fun t _ => hmeas s t)
      (fun t ht => hdom s t hs ht) hB ?_
    filter_upwards [hc] with ξ hξ
    exact continuousOn_const.mul ((hξ.sub continuousOn_const).norm)
  have hcoord (s t : ℝ) (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T)
      (x : Space) (i j : Fin 3) :
      ‖fderiv ℝ (u t) x (basisVector j) i - fderiv ℝ (u s) x (basisVector j) i‖ ≤ D s t := by
    let F (r : ℝ) (ξ : ES) := ((ξ j : ℝ) : ℂ) * w r ξ i
    let y := ContinuousLeiLinPhysicalVelocity.euclidPoint x
    have htI : Integrable (F t) := LittlewoodPaleyBlock.integrable_moment (hrep t ht).datum i j
    have hsI : Integrable (F s) := LittlewoodPaleyBlock.integrable_moment (hrep s hs).datum i j
    rw [(hrep t ht).fderiv_coord_im x i j, (hrep s hs).fderiv_coord_im x i j]
    change ‖(𝓕⁻ (F t) y).im - (𝓕⁻ (F s) y).im‖ ≤ D s t
    rw [Real.norm_eq_abs, ← Complex.sub_im, ← fourierInv_sub_apply htI hsI y]
    refine (Complex.abs_im_le_norm _).trans
      ((WienerPlancherel.norm_fourierInv_le_integral _ y).trans ?_)
    refine integral_mono (htI.sub hsI).norm
      (hB.mono' (hmeas s t) (hdom s t (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht))) ?_
    intro ξ
    change ‖F t ξ - F s ξ‖ ≤ g s t ξ
    rw [show F t ξ - F s ξ = ((ξ j : ℝ) : ℂ) * (w t ξ i - w s ξ i) from
      (mul_sub _ _ _).symm, norm_mul, Complex.norm_real]
    exact mul_le_mul (PiLp.norm_apply_le ξ j)
      (norm_le_pi_norm (w t ξ - w s ξ) i) (norm_nonneg _) (norm_nonneg _)
  let c := Real.sqrt 3 * 2
  have hcurl (s t : ℝ) (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) (x : Space) :
      OfficialABEncoding.officialEuclideanNorm (Vorticity.vorticity u t x -
        Vorticity.vorticity u s x) ≤ c * D s t := by
    have hsum (a b a' b' : ℝ) (ha : ‖a - a'‖ ≤ D s t) (hb' : ‖b - b'‖ ≤ D s t) :
        ‖a - b - (a' - b')‖ ≤ 2 * D s t := by
      rw [show a - b - (a' - b') = a - a' - (b - b') by ring]
      exact (norm_sub_le _ _).trans (by linarith)
    have hpi : ‖Vorticity.vorticity u t x - Vorticity.vorticity u s x‖ ≤ 2 * D s t := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (hDnn s t))).mpr fun i => ?_
      change ‖Vorticity.staticCurl (u t) x i - Vorticity.staticCurl (u s) x i‖ ≤ 2 * D s t
      fin_cases i
      · change ‖Vorticity.staticCurl (u t) x 0 - Vorticity.staticCurl (u s) x 0‖ ≤ 2 * D s t
        simp only [LittlewoodPaleyBlock.staticCurl_comp_zero]
        exact hsum _ _ _ _ (hcoord s t hs ht x 2 1) (hcoord s t hs ht x 1 2)
      · change ‖Vorticity.staticCurl (u t) x 1 - Vorticity.staticCurl (u s) x 1‖ ≤ 2 * D s t
        simp only [LittlewoodPaleyBlock.staticCurl_comp_one]
        exact hsum _ _ _ _ (hcoord s t hs ht x 0 2) (hcoord s t hs ht x 2 0)
      · change ‖Vorticity.staticCurl (u t) x 2 - Vorticity.staticCurl (u s) x 2‖ ≤ 2 * D s t
        simp only [LittlewoodPaleyBlock.staticCurl_comp_two]
        exact hsum _ _ _ _ (hcoord s t hs ht x 1 0) (hcoord s t hs ht x 0 1)
    simpa only [c, mul_assoc] using
      (OfficialABEncoding.officialEuclideanNorm_le _).trans
        (mul_le_mul_of_nonneg_left hpi (Real.sqrt_nonneg 3))
  have hlevel (s t : ℝ) (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) :
      vortLevel u t ≤ vortLevel u s + c * D s t := by
    refine ENNReal.toReal_le_of_le_ofReal (by
      have : 0 ≤ D s t := hDnn s t
      dsimp [vortLevel, c]
      positivity) (iSup_le fun x => ENNReal.ofReal_le_ofReal ?_)
    have hsx : OfficialABEncoding.officialEuclideanNorm (Vorticity.vorticity u s x) ≤
        vortLevel u s := by
      have h := ENNReal.toReal_mono (vorticityRate_ne_top_of_regularOnCompacts hR hs)
        (le_iSup (fun y : Space => ENNReal.ofReal
          (OfficialABEncoding.officialEuclideanNorm (Vorticity.vorticity u s y))) x)
      simpa only [vortLevel, ENNReal.toReal_ofReal
        (OfficialABEncoding.officialEuclideanNorm_nonneg _)] using h
    have habs := (CZNearField.abs_officialEuclideanNorm_sub_officialEuclideanNorm_le
      (Vorticity.vorticity u t x) (Vorticity.vorticity u s x)).trans (hcurl s t hs ht x)
    linarith [le_abs_self
      (OfficialABEncoding.officialEuclideanNorm (Vorticity.vorticity u t x) -
        OfficialABEncoding.officialEuclideanNorm (Vorticity.vorticity u s x))]
  intro s hs
  have hmcont : ContinuousWithinAt (fun t => c * D s t) (Ico 0 T) s :=
    ((continuousOn_const.mul (hDcont s (Ico_subset_Icc_self hs))).mono Ico_subset_Icc_self) s hs
  rw [Metric.continuousWithinAt_iff] at hmcont ⊢
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := hmcont ε hε
  refine ⟨δ, hδ, fun t ht hts => ?_⟩
  have hsmall := hclose ht hts
  have hsame : D s s = 0 := by simp only [D, g, sub_self, norm_zero, mul_zero, MeasureTheory.integral_zero]
  have hnn : 0 ≤ c * D s t := mul_nonneg (by dsimp [c]; positivity) (hDnn s t)
  rw [Real.dist_eq, hsame, mul_zero, sub_zero, abs_of_nonneg hnn] at hsmall
  rw [Real.dist_eq, abs_lt]
  have hts' := hlevel s t hs ht
  have hst' := hlevel t s ht hs
  rw [hDsym s t] at hst'
  constructor <;> linarith

/-- **The `E`-form `H³` rate board** at a datum `(ν, u₀)` and vorticity budget `M`.

For every horizon and every `SolvesBefore` + `RegularOnCompacts` member from the
datum whose BKM vorticity control stays below `M`, there is a single `Rep` profile
family `w` along the evolution, with a parameter
`E₀ ≥ 1` in the trilinear estimate. The weighted energy `E3 t := EWk 3 w t` is differentiable
on `(0,T)` with the dissipation/trilinear split

    E3' t = -2ν · EWk 4 w t + 2 · Re TW3 w t,

and the trilinear term obeys the `gradSupLogHyp_proved` envelope
`2 · Re TW3 ≤ C·y·(1 + log(1+√E3/y) + log(1+E₀/y))·E3`.

The derivative clause is the content of `WienerHigherEnergy.hasDerivAt_EWk` +
`integral_weighted_dW` given the mild fixed point, so it is stated as a clause
rather than reproved; the trilinear clause is the genuinely open estimate (next
obligation (i) in the module header). The global `Good`/`Rep` family
supplies continuity of `vortLevel` through the first Fourier moment. -/
def H3DampedRateBoardE (ν : ℝ) (u₀ : SchwartzVelocity) (M : ℝ≥0) : Prop :=
  ∃ (C E₀ : ℝ), 0 ≤ C ∧ 1 ≤ E₀ ∧
    ∀ (T : ℝ), 0 < T → ∀ (u : VelocityEvolution) (p : PressureEvolution),
      (∀ x : Space, u 0 x = u₀ x) → SolvesBefore ν T u p → RegularOnCompacts T u p →
      bkmVorticityControl T u ≤ (M : ℝ≥0∞) →
      ∃ (w : ℝ → ES → ComplexSpace) (R : ℝ),
        (∀ t ∈ Ico (0 : ℝ) T, Rep (u t) (w t)) ∧
        Good T w ∧ 0 ≤ R ∧
        (∀ᵐ ξ ∂(volume : Measure ES), ∀ t ∈ Icc (0 : ℝ) T, ‖w t ξ‖ ≤ R) ∧
        (∀ t ∈ Ioo (0 : ℝ) T,
          HasDerivAt (EWk 3 w) (-(2 * ν) * EWk 4 w t + 2 * (TWk 3 w t).re) t) ∧
        ∀ t ∈ Ioo (0 : ℝ) T,
          2 * (TWk 3 w t).re ≤ C * vortLevel u t *
            (1 + Real.log (1 + Real.sqrt (EWk 3 w t) / vortLevel u t) +
              Real.log (1 + E₀ / vortLevel u t)) * EWk 3 w t

theorem ennreal_rpow_six (x : ℝ≥0∞) : x ^ (6 : ℝ) = x ^ (6 : ℕ) := by
  simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast x 6

/-- The envelope weight is bounded by the sixth power of the sum of the
sixth roots of its unweighted and sixth moments. Minkowski retains the two
budgets separately, including when one of them is zero. -/
theorem h3F_coord_le_moment_budget {v : VelocityField} {a : ES → ComplexSpace}
    (hr : Rep v a) (i : Fin 3) {B₀ B₃ : ℝ}
    (h₀ : profL2 a ^ 2 ≤ B₀) (h₃ : profH3 a ^ 2 ≤ B₃) :
    h3F (fun ξ => a ξ i) ≤ ENNReal.ofReal ((B₀ ^ (1 / 6 : ℝ) + B₃ ^ (1 / 6 : ℝ)) ^ 6) := by
  let d (ξ : ES) := ENNReal.ofReal (profL2Density a ξ)
  let f (ξ : ES) := d ξ ^ (1 / 6 : ℝ)
  let r (ξ : ES) := ENNReal.ofReal ‖ξ‖
  let g (ξ : ES) := r ξ * f ξ
  have hd : AEMeasurable d volume :=
    hr.integrable_profL2_integrand.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hf : AEMeasurable f volume := hd.pow_const _
  have hr' : AEMeasurable r volume := (continuous_norm.measurable.ennreal_ofReal).aemeasurable
  have hg : AEMeasurable g volume := hr'.mul hf
  have hf6 (ξ : ES) : f ξ ^ (6 : ℝ) = d ξ := by
    dsimp [f]
    rw [← ENNReal.rpow_mul, show (1 / 6 : ℝ) * 6 = 1 by norm_num, ENNReal.rpow_one]
  have hg6 (ξ : ES) : g ξ ^ (6 : ℝ) = ENNReal.ofReal (profH3Density a ξ) := by
    rw [show g ξ = r ξ * f ξ from rfl, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      hf6, ennreal_rpow_six]
    unfold r d profH3Density
    rw [← ENNReal.ofReal_pow (norm_nonneg ξ), ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg ξ) 6)]
  have hsum (ξ : ES) :
      (f + g) ξ ^ (6 : ℝ) = ENNReal.ofReal ((1 + ‖ξ‖) ^ 6) * d ξ := by
    change (f ξ + r ξ * f ξ) ^ (6 : ℝ) = _
    rw [← one_add_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hf6,
      ennreal_rpow_six]
    unfold r
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (norm_nonneg ξ),
      ← ENNReal.ofReal_pow (by positivity)]
  have hfi : (∫⁻ ξ, f ξ ^ (6 : ℝ)) = ENNReal.ofReal (profL2 a ^ 2) := by
    simp_rw [hf6]
    unfold d
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hr.integrable_profL2_integrand
      (Eventually.of_forall (profL2Density_nonneg a))).symm.trans
      (congrArg ENNReal.ofReal (integral_profL2Density a))
  have hgi : (∫⁻ ξ, g ξ ^ (6 : ℝ)) = ENNReal.ofReal (profH3 a ^ 2) := by
    simp_rw [hg6]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hr.integrable_profH3_integrand
      (Eventually.of_forall (profH3Density_nonneg a))).symm.trans
      (congrArg ENNReal.ofReal (integral_profH3Density a))
  have hm := ENNReal.lintegral_Lp_add_le (p := 6) hf hg (by norm_num)
  rw [hfi, hgi] at hm
  have hB₀ : 0 ≤ B₀ := (sq_nonneg _).trans h₀
  have hB₃ : 0 ≤ B₃ := (sq_nonneg _).trans h₃
  have hM := hm.trans (add_le_add
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h₀) (by norm_num : (0 : ℝ) ≤ 1 / 6))
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h₃) (by norm_num : (0 : ℝ) ≤ 1 / 6)))
  have hM6 := ENNReal.rpow_le_rpow hM (by norm_num : (0 : ℝ) ≤ 6)
  rw [← ENNReal.rpow_mul, show (1 / 6 : ℝ) * 6 = 1 by norm_num, ENNReal.rpow_one,
    ofReal_rpow_ofReal _ _ hB₀ (by norm_num), ofReal_rpow_ofReal _ _ hB₃ (by norm_num),
    ← ENNReal.ofReal_add (Real.rpow_nonneg hB₀ _) (Real.rpow_nonneg hB₃ _),
    ennreal_rpow_six, ← ENNReal.ofReal_pow (by positivity)] at hM6
  refine (lintegral_mono fun ξ => ?_).trans hM6
  rw [hsum, enorm_sq_eq_ofReal_sq]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (Finset.single_le_sum (fun j _ => pow_nonneg (norm_nonneg _) 2) (Finset.mem_univ i))) zero_le

/-- Equality for a profile on a single frequency radius. Thus the two-moment
majorant is sharp for the relaxed moment problem. -/
theorem h3MomentBudget_eq_of_single_radius (r d : ℝ≥0∞) :
    (d ^ (1 / 6 : ℝ) + (r ^ 6 * d) ^ (1 / 6 : ℝ)) ^ (6 : ℝ) = (1 + r) ^ 6 * d := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast r,
    ← ENNReal.rpow_mul, show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
    ← one_add_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, show (1 / 6 : ℝ) * 6 = 1 by norm_num, ENNReal.rpow_one,
    ennreal_rpow_six]

/-- **The producer.**  Given the `E`-form rate board at every datum and every
vorticity budget, `WienerH3Apriori bkmVorticityControl` holds.  The endpoint
`t = 0`, where `HasDerivAt` is unavailable, is handled by a `δ`-shift and an
`ε`-limit through continuity of `Z`.  The produced constant is explicit:
`K = (B₀^(1/6) + B₃^(1/6))⁶`, where `B₀ = (2π)² · kineticEnergy(u₀)` and
`B₃ = exp(min(F₂,F₆)) − 1`. Each `Fⱼ` is the threshold-Gronwall bound
`(cⱼ + max(log(1+Y₀²), log(1+Qⱼ)))·exp(C·M/j) − cⱼ`.
The half-rate uses `Q₂ = (C/κ)³`, `c₂ = 2 + 2 log E₀`. The sixth-rate uses
`Q₆ = 1`, `c₆ = 6 (1 + log E₀ + 2 log(1+C/κ))`.
The normalized Fourier datum fixes `Y₀` by uniqueness of representation.
The solution's energy inequality supplies the preterminal `L²` bound, after
enlarging `E₀` to account for the Wiener normalization. -/
theorem wienerH3Apriori_of_h3DampedRateBoardE
    (hboard : ∀ (ν : ℝ) (hν : 0 < ν) (u₀ : SchwartzVelocity) (hdiv : DivergenceFreeInitial u₀)
      (M : ℝ≥0), H3DampedRateBoardE ν u₀ M) :
    WienerH3Apriori bkmVorticityControl := by
  intro ν hν u₀ hdiv M
  obtain ⟨C, E₁, hC, hE₁1, hinst⟩ := hboard ν hν u₀ hdiv M
  let a₀ := ContinuousLeiLinPhysicalCarrier.fourierDatum ((-(2 * Real.pi)) • u₀)
  let Y₀ := profH3 a₀
  have hY₀ : 0 ≤ Y₀ := profH3_nonneg _
  let Edata : ℝ := kineticEnergy (fun _ x => u₀ x) 0
  let B₀ := (2 * Real.pi) ^ 2 * Edata
  have hB₀ : 0 ≤ B₀ := mul_nonneg (sq_nonneg _) (LerayWeak.kineticEnergy_nonneg _ _)
  let E₀ : ℝ := max E₁ (Real.sqrt B₀)
  have hB₀Le : B₀ ≤ E₀ ^ 2 := by
    rw [← Real.sq_sqrt hB₀]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have hE₁E₀ : E₁ ≤ E₀ := le_max_left _ _
  have hE₀p : 0 < E₀ := lt_of_lt_of_le zero_lt_one (hE₁1.trans hE₁E₀)
  let κ := ν * E₀ ^ (-(2 / 3 : ℝ))
  have hκ : 0 < κ := mul_pos hν (Real.rpow_pos_of_pos hE₀p _)
  set Zb : ℝ := Real.log (1 + Y₀ ^ 2) with hZbdef
  let c₂ := h3EZBracket E₀
  let c₆ := 6 * (1 + Real.log E₀ + 2 * Real.log (1 + C / κ))
  let Q₂ := (C / κ) ^ 3
  let F (a c Q : ℝ) :=
    (c + max Zb (Real.log (1 + Q))) * Real.exp (a * (M : ℝ)) - c
  let F₂ := F (C / 2) c₂ Q₂
  let F₆ := F (C / 6) c₆ 1
  classical
  let rate := if F₆ ≤ F₂ then C / 6 else C / 2
  let c := if F₆ ≤ F₂ then c₆ else c₂
  let Q := if F₆ ≤ F₂ then 1 else Q₂
  let Λ := Real.log (1 + Q)
  have hRate0 : 0 ≤ rate := by
    unfold rate
    split_ifs <;> positivity
  have hc0 : 0 ≤ c := by
    unfold c
    split_ifs
    · have hlogE := Real.log_nonneg (hE₁1.trans hE₁E₀)
      have hlogK := Real.log_nonneg (show 1 ≤ 1 + C / κ by
        linarith [div_nonneg hC hκ.le])
      dsimp [c₆]
      linarith
    · exact h3EZBracket_nonneg (hE₁1.trans hE₁E₀)
  have hCut : 0 ≤ Q := by
    unfold Q
    split_ifs
    · norm_num
    · exact pow_nonneg (div_nonneg hC hκ.le) 3
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (by linarith [hCut])
  have hSelect : (c + max Zb Λ) * Real.exp (rate * (M : ℝ)) - c = min F₂ F₆ := by
    change F rate c Q = min F₂ F₆
    by_cases hs : F₆ ≤ F₂
    · simp only [rate, c, Q, ite_eq_left hs, min_eq_right hs, F₆]
    · simp only [rate, c, Q, ite_eq_right hs, min_eq_left (le_of_lt (lt_of_not_ge hs)), F₂]
  have hCMnn : (0 : ℝ) ≤ rate * (M : ℝ) := by positivity
  have hexp1 : (1 : ℝ) ≤ Real.exp (rate * (M : ℝ)) := Real.one_le_exp hCMnn
  have hcmax0 : (0 : ℝ) ≤ c + max Zb Λ := add_nonneg hc0 (le_trans hΛ0 (le_max_right _ _))
  have hBnn : (0 : ℝ) ≤ Real.exp ((c + max Zb Λ) * Real.exp (rate * (M : ℝ)) - c) - 1 := by
    have h1 : c + max Zb Λ ≤ (c + max Zb Λ) * Real.exp (rate * (M : ℝ)) :=
      le_mul_of_one_le_right hcmax0 hexp1
    have h2 : (0 : ℝ) ≤ (c + max Zb Λ) * Real.exp (rate * (M : ℝ)) - c := by
      linarith [h1, hΛ0, le_max_right Zb Λ]
    have h3 : (1 : ℝ) ≤ Real.exp ((c + max Zb Λ) * Real.exp (rate * (M : ℝ)) - c) :=
      Real.one_le_exp h2
    linarith
  let B₃ := Real.exp (min F₂ F₆) - 1
  have hB₃ : 0 ≤ B₃ := by
    dsimp [B₃]
    rw [← hSelect]
    exact hBnn
  refine ⟨(B₀ ^ (1 / 6 : ℝ) + B₃ ^ (1 / 6 : ℝ)) ^ 6,
    pow_nonneg (add_nonneg (Real.rpow_nonneg hB₀ _) (Real.rpow_nonneg hB₃ _)) 6, ?_⟩
  intro T hT u p hinit hsol hR hN τ hτ0 hτT b hb i
  obtain ⟨w, R, hrep, hG, hR0, hRb, hderiv, hTri₁⟩ :=
    hinst T hT u p hinit hsol hR hN
  have hvortC := continuousOn_vortLevel_of_good_rep hR hG hrep
  have hYinit : profH3 (w 0) ≤ Y₀ := by
    have h0 := hrep 0 ⟨le_rfl, hT⟩
    rw [show u 0 = (fun x => u₀ x) from funext hinit] at h0
    have ha := rep_ae_eq h0 (rep_base u₀ hdiv)
    apply le_of_eq
    unfold Y₀ profH3
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ha] with ξ hξ
    change w 0 ξ = a₀ ξ at hξ
    change ‖ξ‖ ^ 6 * ∑ i : Fin 3, ‖w 0 ξ i‖ ^ 2 =
      ‖ξ‖ ^ 6 * ∑ i : Fin 3, ‖a₀ ξ i‖ ^ 2
    rw [hξ]
  have hvortfin : ∀ t ∈ Ico (0 : ℝ) T, vorticityRate u t ≠ ⊤ :=
    fun _ ht => vorticityRate_ne_top_of_regularOnCompacts hR ht
  have hEle (t : ℝ) (ht : t ∈ Ico (0 : ℝ) T) : profL2 (w t) ^ 2 ≤ B₀ := by
    have hEt : kineticEnergy u t ≤ Edata :=
      (hsol.energy_le_initial t ht.1 ht.2).trans_eq (by
        unfold Edata kineticEnergy
        simp_rw [hinit])
    rw [profL2_sq_eq_kineticEnergy (hrep t ht)]
    exact mul_le_mul_of_nonneg_left hEt (sq_nonneg _)
  set y : ℝ → ℝ := vortLevel u with hydef
  set Z : ℝ → ℝ := fun t => Real.log (1 + EWk 3 w t) with hZdef
  set Z' : ℝ → ℝ := fun t => (-(2 * ν) * EWk 4 w t + 2 * (TWk 3 w t).re) /
    (1 + EWk 3 w t) with hZ'def
  set T' : ℝ := (τ + T) / 2 with hTd
  have hT'0 : (0 : ℝ) ≤ T' := by linarith [hτ0]
  have hT'T : T' < T := by linarith [hτT]
  have hE3nn : ∀ t, 0 ≤ EWk 3 w t := fun t => EWk_nonneg w 3 t
  have hE4nn : ∀ t, 0 ≤ EWk 4 w t := fun t => EWk_nonneg w 4 t
  have hE0prof : ∀ t ∈ Ico (0 : ℝ) T, EWk 0 w t ≤ E₀ ^ 2 := by
    intro t ht
    rw [← profL2_sq_eq_EWk0 w t]
    exact (hEle t ht).trans hB₀Le
  have hI : ∀ (k : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) T → Integrable (eWk k w t) := by
    intro k t ht
    obtain ⟨Bd, hBd, -, -, hb, -⟩ := weighted_bounds hν hG hRb k
    refine hBd.mono' (measurable_eWk hG k t).aestronglyMeasurable ?_
    filter_upwards [hb] with ξ h
    rw [Real.norm_eq_abs]; exact h t ht
  have hDissAt : ∀ t ∈ Ico (0 : ℝ) T,
      ν * E₀ ^ (-(2 / 3 : ℝ)) * (EWk 3 w t) ^ (4 / 3 : ℝ) ≤ ν * EWk 4 w t := by
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    have hd := EWk_dissipation hG (hI 0 t ht') (hI 3 t ht') (hI 4 t ht')
    have h01 : (EWk 0 w t) ^ (1 / 3 : ℝ) ≤ (E₀ ^ 2) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (EWk_nonneg w 0 t) (hE0prof t ht) (by norm_num)
    have h02 : (E₀ ^ 2 : ℝ) ^ (1 / 3 : ℝ) = E₀ ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast E₀ 2, ← Real.rpow_mul hE₀p.le]
      congr 1
      norm_num
    rw [h02] at h01
    have hcoef : (0 : ℝ) ≤ ν * E₀ ^ (-(2 / 3 : ℝ)) :=
      mul_nonneg hν.le (Real.rpow_pos_of_pos hE₀p _).le
    have hstep : (EWk 3 w t) ^ (4 / 3 : ℝ) ≤ EWk 4 w t * E₀ ^ (2 / 3 : ℝ) :=
      hd.trans (mul_le_mul_of_nonneg_left h01 (hE4nn t))
    have hstep2 := mul_le_mul_of_nonneg_left hstep hcoef
    have hmul : E₀ ^ (-(2 / 3 : ℝ)) * E₀ ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hE₀p]; simp
    have heq : ν * E₀ ^ (-(2 / 3 : ℝ)) * (EWk 4 w t * E₀ ^ (2 / 3 : ℝ)) = ν * EWk 4 w t := by
      calc ν * E₀ ^ (-(2 / 3 : ℝ)) * (EWk 4 w t * E₀ ^ (2 / 3 : ℝ))
          = (ν * EWk 4 w t) * (E₀ ^ (-(2 / 3 : ℝ)) * E₀ ^ (2 / 3 : ℝ)) := by ring
        _ = ν * EWk 4 w t := by rw [hmul, mul_one]
    linarith [hstep2, heq]
  have hZcT : ContinuousOn Z (Icc (0 : ℝ) T) := by
    have h : ContinuousOn (EWk 3 w) (Icc (0 : ℝ) T) := continuousOn_EWk hν hG hRb 3
    unfold Z
    exact (continuousOn_const.add h).log (fun t _ => ne_of_gt (by dsimp; linarith [hE3nn t]))
  have hZc : ContinuousOn Z (Icc (0 : ℝ) T') :=
    hZcT.mono fun t ht => ⟨ht.1, le_of_lt (lt_of_le_of_lt ht.2 hT'T)⟩
  have hy_sub : ContinuousOn y (Icc (0 : ℝ) T') :=
    hvortC.mono fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hT'T⟩
  have hZ0 : Z 0 ≤ Zb := by
    unfold Z Zb
    refine Real.log_le_log (by linarith [hE3nn 0]) ?_
    have h1 : EWk 3 w 0 = profH3 (w 0) ^ 2 := (profH3_sq_eq_EWk3 w 0).symm
    rw [h1]
    nlinarith [hYinit, profH3_nonneg (w 0), hY₀]
  by_cases hτz : τ = 0
  · subst hτz
    have hfinal : Z 0 ≤ (c + max Zb Λ) * Real.exp (rate * (M : ℝ)) - c := by
      have h1 : c + max Zb Λ ≤ (c + max Zb Λ) * Real.exp (rate * (M : ℝ)) :=
        le_mul_of_one_le_right hcmax0 hexp1
      linarith [h1, hZ0, le_max_left Zb Λ]
    have hEbound : EWk 3 w 0 ≤ Real.exp ((c + max Zb Λ) * Real.exp (rate * (M : ℝ)) - c) - 1 := by
      have h1 : Real.exp (Z 0) = 1 + EWk 3 w 0 := by
        unfold Z
        rw [Real.exp_log (by linarith [hE3nn 0])]
      have h2 : Real.exp (Z 0) ≤ Real.exp ((c + max Zb Λ) * Real.exp (rate * (M : ℝ)) - c) :=
        Real.exp_le_exp.mpr hfinal
      linarith [h1, h2]
    have hYbound2 : profH3 (w 0) ^ 2 ≤ B₃ := by
      rw [profH3_sq_eq_EWk3]
      dsimp only [B₃]
      rw [← hSelect]
      exact hEbound
    calc h3F (fun ξ => b ξ i)
        ≤ h3EnvelopeBudget (u 0) := h3F_component_le_budget hb i
      _ = ⨆ j : Fin 3, h3F (fun ξ => w 0 ξ j) :=
            h3EnvelopeBudget_eq_iSup (hrep 0 ⟨le_rfl, hτT⟩)
      _ ≤ ENNReal.ofReal ((B₀ ^ (1 / 6 : ℝ) + B₃ ^ (1 / 6 : ℝ)) ^ 6) :=
            iSup_le fun j => h3F_coord_le_moment_budget (hrep 0 ⟨le_rfl, hτT⟩) j
              (hEle 0 ⟨le_rfl, hτT⟩) hYbound2
  · have hτpos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτz)
    have hZcShift : ∀ δ : ℝ, 0 < δ → δ < T' →
        ContinuousOn (fun sh => Z (sh + δ)) (Icc (0 : ℝ) (T' - δ)) := by
      intro δ hδ0 hδT'
      exact hZc.comp (continuousOn_id.add continuousOn_const) (fun sh hsh => by
        show sh + δ ∈ Icc (0 : ℝ) T'
        exact ⟨by linarith [hsh.1, hδ0], by linarith [hsh.2]⟩)
    have hZdShift : ∀ δ : ℝ, 0 < δ → δ < T' → ∀ t ∈ Ico (0 : ℝ) (T' - δ),
        HasDerivWithinAt (fun sh => Z (sh + δ)) (Z' (t + δ)) (Ici t) t := by
      intro δ hδ0 hδT' s hs
      have hsT : s + δ ∈ Ioo (0 : ℝ) T :=
        ⟨by linarith [hs.1, hδ0], by linarith [hs.2, hT'T]⟩
      have hd := hderiv (s + δ) hsT
      have h1 : HasDerivAt (fun t => 1 + EWk 3 w t)
          (-(2 * ν) * EWk 4 w (s + δ) + 2 * (TWk 3 w (s + δ)).re) (s + δ) := hd.const_add 1
      have h2 : HasDerivAt Z (Z' (s + δ)) (s + δ) := by
        have hl := h1.log (ne_of_gt (by linarith [hE3nn (s + δ)]))
        unfold Z Z'
        exact hl
      have h3 : HasDerivWithinAt Z (Z' (s + δ)) Set.univ (s + δ) := h2.hasDerivWithinAt
      have hid : HasDerivWithinAt (fun x : ℝ => x + δ) 1 (Ici s) s :=
        (hasDerivWithinAt_id s (Ici s)).add_const δ
      have h4 := HasDerivWithinAt.comp s h3 hid (fun x _ => Set.mem_univ _)
      have h4' : HasDerivWithinAt (Z ∘ fun x => x + δ) (Z' (s + δ)) (Ici s) s := by simpa [mul_one] using h4
      exact h4'
    have haCShift : ∀ δ : ℝ, 0 < δ → δ < T' →
        ContinuousOn (fun sh => rate * y (sh + δ)) (Icc (0 : ℝ) (T' - δ)) := by
      intro δ hδ0 hδT'
      exact (hy_sub.comp (continuousOn_id.add continuousOn_const) (fun sh hsh => by
        show sh + δ ∈ Icc (0 : ℝ) T'
        exact ⟨by linarith [hsh.1, hδ0], by linarith [hsh.2]⟩)).const_mul _
    have ha0Shift : ∀ δ : ℝ, 0 < δ → ∀ t ∈ Ico (0 : ℝ) (T' - δ), 0 ≤ rate * y (t + δ) := by
      intro δ hδ0 t ht
      exact mul_nonneg hRate0 ENNReal.toReal_nonneg
    have hAMShift : ∀ δ : ℝ, 0 < δ → δ < T' → ∀ t ∈ Icc (0 : ℝ) (T' - δ),
        ∫ x in (0 : ℝ)..t, rate * y (x + δ) ≤ rate * (M : ℝ) := by
      intro δ hδ0 hδT' t ht
      have hb : ∫ x in (0 : ℝ)..(t + δ), y x ∂volume ≤ (M : ℝ) :=
        rate_budget_of_control_le hN hvortfin hvortC
          ⟨by linarith [ht.1, hδ0], by linarith [ht.2, hT'T]⟩
      have hyIcc : ContinuousOn y (Icc (0 : ℝ) (t + δ)) :=
        hvortC.mono (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 (by linarith [ht.2, hT'T])⟩)
      have hmono : ∫ x in δ..(t + δ), y x ∂volume ≤ ∫ x in (0 : ℝ)..(t + δ), y x ∂volume :=
        intervalIntegral.integral_mono_interval (by linarith [hδ0]) (by linarith [ht.1])
          le_rfl (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
          (hyIcc.intervalIntegrable_of_Icc (by linarith [ht.1, hδ0]))
      calc ∫ x in (0 : ℝ)..t, rate * y (x + δ) ∂volume
          = rate * ∫ x in δ..(t + δ), y x ∂volume := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right, zero_add]
        _ ≤ rate * (M : ℝ) := mul_le_mul_of_nonneg_left (hmono.trans hb)
            hRate0
    have hineqShift : ∀ δ : ℝ, 0 < δ → δ < T' → ∀ t ∈ Ico (0 : ℝ) (T' - δ),
        Λ < Z (t + δ) → Z' (t + δ) ≤ rate * y (t + δ) * (c + Z (t + δ)) := by
      intro δ hδ0 hδT' t ht hgt
      have htT : t + δ ∈ Ico (0 : ℝ) T :=
        ⟨by linarith [ht.1, hδ0], by linarith [ht.2, hT'T]⟩
      have hΛZ : Q ≤ EWk 3 w (t + δ) := by
        by_contra h
        push_neg at h
        have hle : Z (t + δ) ≤ Λ := by
          unfold Z Λ
          exact Real.log_le_log (by linarith [hE3nn (t + δ)]) (by linarith [h])
        linarith [hgt, hle]
      have hTri₀ := hTri₁ (t + δ) ⟨by linarith [ht.1, hδ0], htT.2⟩
      have hy₀ : 0 ≤ vortLevel u (t + δ) := ENNReal.toReal_nonneg
      have hlog : Real.log (1 + E₁ / vortLevel u (t + δ)) ≤
          Real.log (1 + E₀ / vortLevel u (t + δ)) :=
        Real.log_le_log (by positivity)
          (add_le_add le_rfl (div_le_div_of_nonneg_right hE₁E₀ hy₀))
      have hTri' := hTri₀.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) (mul_nonneg hC hy₀))
        (hE3nn (t + δ)))
      have hDiss' := hDissAt (t + δ) htT
      unfold Z'
      rw [show -(2 * ν) * EWk 4 w (t + δ) = -2 * (ν * EWk 4 w (t + δ)) by ring]
      by_cases hs : F₆ ≤ F₂
      · have hE : 1 ≤ EWk 3 w (t + δ) := by simpa only [Q, ite_eq_left hs] using hΛZ
        simpa only [rate, c, c₆, y, Z, vortLevel, ite_eq_left hs] using
          h3EZ_sixth_threshold_ineq hC hκ (hE₁1.trans hE₁E₀) (ENNReal.toReal_nonneg)
            hE hTri' hDiss'
      · have hE : (C / κ) ^ 3 ≤ EWk 3 w (t + δ) := by
          simpa only [Q, Q₂, ite_eq_right hs] using hΛZ
        simpa only [rate, c, c₂, y, Z, vortLevel, ite_eq_right hs] using
          h3EZ_threshold_ineq hC hκ (hE₁1.trans hE₁E₀) (ENNReal.toReal_nonneg)
            (hE3nn _) hE hTri' hDiss'
    have hmain : ∀ ε : ℝ, 0 < ε →
        Z τ ≤ (c + max Zb Λ) * Real.exp (rate * (M : ℝ)) - c +
          ε * Real.exp (rate * (M : ℝ)) := by
      intro ε hε
      have hcont0 : ContinuousWithinAt Z (Icc (0 : ℝ) T) 0 :=
        hZcT.continuousWithinAt (by constructor <;> linarith [hT])
      rw [Metric.continuousWithinAt_iff] at hcont0
      obtain ⟨δ0, hδ0, hδ⟩ := hcont0 ε hε
      set δ : ℝ := min (δ0 / 2) (min (τ / 2) (T' / 2)) with hδdef
      have hδpos : 0 < δ :=
        lt_min (by linarith) (lt_min (by linarith) (by linarith [hτpos, hτT]))
      have hδlt0 : δ < δ0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hδτ : δ ≤ τ := le_trans (min_le_right _ _ |>.trans (min_le_left _ _)) (by linarith)
      have hδT' : δ < T' :=
        lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith [hτpos, hτT, hTd])
      have hZδ : Z δ ≤ Zb + ε := by
        have hd := hδ (x := δ) ⟨hδpos.le, by linarith [hδT', hT'T]⟩ (by
          simp only [Real.dist_eq, sub_zero, abs_of_pos hδpos]; exact hδlt0)
        have hZ0ε : Z δ < Z 0 + ε := by
          rw [Real.dist_eq] at hd
          have := abs_lt.mp hd
          linarith [this.2]
        linarith [hZ0ε, hZ0]
      have hg := threshold_gronwall_uniform_of_continuousRate (T := T' - δ) (Λ := Λ) (c := c)
        (M := rate * (M : ℝ)) (by linarith [hδT']) hc0 hΛ0
        (hZcShift δ hδpos hδT') (hZdShift δ hδpos hδT') (haCShift δ hδpos hδT')
        (ha0Shift δ hδpos) (hAMShift δ hδpos hδT') (hineqShift δ hδpos hδT')
        (τ - δ) ⟨by linarith [hδτ], by linarith [hτT, hTd]⟩
      have hg2 : Z τ ≤ (c + max (Z δ) Λ) * Real.exp (rate * (M : ℝ)) - c := by
        have h : Z ((τ - δ) + δ) ≤
            (c + max (Z (0 + δ)) Λ) * Real.exp (rate * (M : ℝ)) - c := hg
        rwa [show (τ - δ) + δ = τ by ring, zero_add] at h
      have hmax : max (Z δ) Λ ≤ max Zb Λ + ε :=
        max_le (le_trans hZδ (by linarith [le_max_left Zb Λ]))
          (by linarith [le_max_right Zb Λ])
      have hexp : (0 : ℝ) ≤ Real.exp (rate * (M : ℝ)) := (Real.exp_pos _).le
      have hfin : Z τ ≤ (c + max Zb Λ + ε) * Real.exp (rate * (M : ℝ)) - c :=
        hg2.trans (sub_le_sub_right
          (mul_le_mul_of_nonneg_right (by linarith [hmax]) hexp) c)
      linarith [hfin]
    have hfinal : Z τ ≤ (c + max Zb Λ) * Real.exp (rate * (M : ℝ)) - c := by
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      have h := hmain (ε / Real.exp (rate * (M : ℝ))) (div_pos hε (Real.exp_pos _))
      rwa [div_mul_cancel₀ ε (Real.exp_pos _).ne'] at h
    have hEbound : EWk 3 w τ ≤ Real.exp ((c + max Zb Λ) * Real.exp (rate * (M : ℝ)) - c) - 1 := by
      have h1 : Real.exp (Z τ) = 1 + EWk 3 w τ := by
        unfold Z
        rw [Real.exp_log (by linarith [hE3nn τ])]
      have h2 : Real.exp (Z τ) ≤ Real.exp ((c + max Zb Λ) * Real.exp (rate * (M : ℝ)) - c) :=
        Real.exp_le_exp.mpr hfinal
      linarith [h1, h2]
    have hYbound2 : profH3 (w τ) ^ 2 ≤ B₃ := by
      rw [profH3_sq_eq_EWk3]
      dsimp only [B₃]
      rw [← hSelect]
      exact hEbound
    calc h3F (fun ξ => b ξ i)
        ≤ h3EnvelopeBudget (u τ) := h3F_component_le_budget hb i
      _ = ⨆ j : Fin 3, h3F (fun ξ => w τ ξ j) :=
            h3EnvelopeBudget_eq_iSup (hrep τ ⟨hτ0, hτT⟩)
      _ ≤ ENNReal.ofReal ((B₀ ^ (1 / 6 : ℝ) + B₃ ^ (1 / 6 : ℝ)) ^ 6) :=
            iSup_le fun j => h3F_coord_le_moment_budget (hrep τ ⟨hτ0, hτT⟩) j
              (hEle τ ⟨hτ0, hτT⟩) hYbound2

/-! ## 5. The crown -/

/-- **The two-premise form in `E`-form.**  `BoardE` (the `H³` energy balance on the
Wiener carrier, with the trilinear bound as its open clause) together with the BKM
a priori bound reduces whole-space global regularity.  This is *not* a proof of
global regularity: see the module header for the exact next obligations. -/
theorem wholeSpaceGlobalRegularity_of_boardE_and_bkmApriori
    (hboard : ∀ (ν : ℝ) (hν : 0 < ν) (u₀ : SchwartzVelocity)
      (hdiv : DivergenceFreeInitial u₀) (M : ℝ≥0), H3DampedRateBoardE ν u₀ M)
    (hapriori : APrioriIn RegularOnCompacts bkmVorticityControl) :
    ProblemStatements.WholeSpaceGlobalRegularity :=
  crown_of_wienerH3Apriori bkmVorticityControl
    (wienerH3Apriori_of_h3DampedRateBoardE hboard) hapriori

/-! ## 6. Receipts -/

#check Navier.Analysis.WienerH3PieceBalance.profH3_sq_eq_EWk3
#check Navier.Analysis.WienerH3PieceBalance.profL2_sq_eq_EWk0
#check Navier.Analysis.WienerH3PieceBalance.profL2_sq_eq_kineticEnergy
#check Navier.Analysis.WienerH3PieceBalance.EWk_dissipation
#check Navier.Analysis.WienerH3PieceBalance.h3EZ_threshold_ineq
#check Navier.Analysis.WienerH3PieceBalance.vorticityRate_ne_top_of_regularOnCompacts
#check Navier.Analysis.WienerH3PieceBalance.continuousOn_vortLevel_of_good_rep
#check Navier.Analysis.WienerH3PieceBalance.wienerH3Apriori_of_h3DampedRateBoardE
#check Navier.Analysis.WienerH3PieceBalance.wholeSpaceGlobalRegularity_of_boardE_and_bkmApriori

#print axioms Navier.Analysis.WienerH3PieceBalance.profH3_sq_eq_EWk3
#print axioms Navier.Analysis.WienerH3PieceBalance.profL2_sq_eq_EWk0
#print axioms Navier.Analysis.WienerH3PieceBalance.profL2_sq_eq_kineticEnergy
#print axioms Navier.Analysis.WienerH3PieceBalance.EWk_dissipation
#print axioms Navier.Analysis.WienerH3PieceBalance.h3EZBracket_nonneg
#print axioms Navier.Analysis.WienerH3PieceBalance.h3EZ_threshold_ineq
#print axioms Navier.Analysis.WienerH3PieceBalance.h3EZ_sixth_threshold_ineq
#print axioms Navier.Analysis.WienerH3PieceBalance.vorticityRate_ne_top_of_regularOnCompacts
#print axioms Navier.Analysis.WienerH3PieceBalance.continuousOn_vortLevel_of_good_rep
#print axioms Navier.Analysis.WienerH3PieceBalance.ennreal_rpow_six
#print axioms Navier.Analysis.WienerH3PieceBalance.h3F_coord_le_moment_budget
#print axioms Navier.Analysis.WienerH3PieceBalance.h3MomentBudget_eq_of_single_radius
#print axioms Navier.Analysis.WienerH3PieceBalance.wienerH3Apriori_of_h3DampedRateBoardE
#print axioms Navier.Analysis.WienerH3PieceBalance.wholeSpaceGlobalRegularity_of_boardE_and_bkmApriori

end Navier.Analysis.WienerH3PieceBalance
