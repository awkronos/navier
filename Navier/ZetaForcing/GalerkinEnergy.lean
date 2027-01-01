import Mathlib.Analysis.ODE.Gronwall
import Navier.ZetaForcing.TriadCancellation
import Navier.ZetaForcing.EpsteinZeta
import Navier.ZetaForcing.ThetaHeatShatterGlue

/-!
# Energy of the forced Fourier-Galerkin Navier-Stokes system, uniform in the
truncation, with a sharp constant and zeta forcing

The forced Galerkin system on `T³` with retained modes `S` is
`∂ₜ u_k = G_k(u)`, where

`G_k(u) = -ν|k|² u_k - P(k) N_S(u)(k) + P(k) f_k`   (`k ∈ S`).

For a real velocity field the coefficients satisfy `u_{-k} = conj u_k`; the
energy is `E = Σ_{k∈S} |u_k|²`, the dissipation `D = Σ |k|²|u_k|²`, and the
forcing enters through `F₋₁ = Σ |k|^{-2}|f_k|² = ‖f‖²_{H^{-1}}`.

* `energy_rate_eq`: `Σ_k G_k(u) · u_{-k} = Σ_k (-ν|k|² u_k·u_{-k} + f_k·u_{-k})`
  (the nonlinearity and the pressure drop out exactly).
* `energy_rate_re_le`: `Re Σ_k G_k(u)·conj u_k ≤ -(ν/2) D + F₋₁/(2ν)`.  Since
  `d/dt (E/2) = Re Σ G_k·conj u_k`, this is the Galerkin energy inequality
  `E' ≤ -ν D + F₋₁/ν`, with no constant depending on `S`.
* `stationary_energy_le`: every stationary Galerkin state has
  `E ≤ D ≤ F₋₁/ν²`.
* `stationary_energy_sharp`: an explicit one-mode stationary state (a
  Kolmogorov shear flow at `|k| = 1`) has `E = F₋₁/ν² > 0`.  Hence `1` is the
  least constant `C` with `E ≤ C F₋₁/ν²` over all truncations, forcings and
  stationary states (`stationary_constant_isLeast`).
* `stationary_energy_le_zeta`: for zeta forcing `|f_k| = A |k|^{-s}`
  (`s > 1/2`) every stationary state of every truncation satisfies
  `E ≤ A² Z(s+1)/ν²`, with `Z` the cubic-lattice Epstein zeta function.

* `energy_trajectory_bound`: along every real, divergence-free Galerkin
  trajectory, `E(t) ≤ e^{-νt}E(0) + (1-e^{-νt}) F₋₁/ν²` (Gronwall).

Scope.  These are statements about the finite-dimensional Galerkin systems;
reality and divergence-freeness of the trajectory are hypotheses.  Nothing here says
anything about smoothness of limits as `S ↑ ℤ³`; 3D regularity stays open.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators ComplexConjugate

namespace Navier.ZetaForcing

open Navier
open Navier.Analysis.ComplexLerayProjection

/-- `|k|²` as a real number. -/
def normSqR (k : Mode) : ℝ := ∑ i, ((k i : ℤ) : ℝ) ^ 2

theorem normSqR_eq_normSqZ (k : Mode) : normSqR k = (normSqZ k : ℝ) := by
  simp only [normSqR, normSqZ]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

theorem one_le_normSqR {k : Mode} (hk : k ≠ 0) : 1 ≤ normSqR k := by
  rw [normSqR_eq_normSqZ]
  exact_mod_cast one_le_normSqZ hk

theorem normSq3_eq_normSqR (k : Mode) : normSq3 k = (normSqR k : ℂ) := by
  simp [normSq3, normSqR]

/-- `|z|² = Σ |zᵢ|²`. -/
def cnormSq (z : ComplexSpace) : ℝ := ∑ i, ‖z i‖ ^ 2

/-- Energy `E = Σ_{k∈S} |u_k|²`. -/
def energyS (S : Finset Mode) (u : Coeffs) : ℝ := ∑ k ∈ S, cnormSq (u k)

/-- Dissipation `D = Σ_{k∈S} |k|²|u_k|²`. -/
def dissS (S : Finset Mode) (u : Coeffs) : ℝ :=
  ∑ k ∈ S, normSqR k * cnormSq (u k)

/-- `F₋₁ = Σ_{k∈S} |k|^{-2}|f_k|²`. -/
def forceNeg1 (S : Finset Mode) (f : Coeffs) : ℝ :=
  ∑ k ∈ S, cnormSq (f k) / normSqR k

/-- The forced Galerkin vector field `G_k(u)`. -/
def galerkinField (ν : ℝ) (S : Finset Mode) (f u : Coeffs) (k : Mode) :
    ComplexSpace :=
  (-(ν : ℂ) * normSq3 k) • u k - complexLeray (modeR k) (convN S u k) +
    complexLeray (modeR k) (f k)

/-- Conjugate symmetry `u_{-k} = conj u_k` of a real velocity field. -/
def RealField (u : Coeffs) : Prop := ∀ k i, u (-k) i = conj (u k i)

/-- **Exact energy balance**: nonlinearity and pressure drop out. -/
theorem energy_rate_eq {S : Finset Mode} (hS : Symmetric S) (ν : ℝ)
    (f u : Coeffs) (hu : DivFreeOn S u) :
    (∑ k ∈ S, bdot (galerkinField ν S f u k) (u (-k))) =
      ∑ k ∈ S, ((-(ν : ℂ) * normSq3 k) * bdot (u k) (u (-k)) +
        bdot (f k) (u (-k))) := by
  have hN := energy_cancellation_leray hS u hu
  have hsplit : ∀ k ∈ S, bdot (galerkinField ν S f u k) (u (-k)) =
      ((-(ν : ℂ) * normSq3 k) * bdot (u k) (u (-k)) +
        bdot (f k) (u (-k))) -
        bdot (complexLeray (modeR k) (convN S u k)) (u (-k)) := by
    intro k hk
    rw [galerkinField, bdot_add_left, bdot_sub_left, bdot_smul_left,
      complexLeray_symm (modeR k) (f k), complexLeray_eq_self_of_transverse _ _
        (kdot_neg_mode_transverse hu (hS k hk))]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, hN, sub_zero]

theorem bdot_self_conj (z : ComplexSpace) :
    bdot z (fun i => conj (z i)) = (cnormSq z : ℂ) := by
  simp only [bdot, cnormSq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- Weighted AM-GM `Re(x conj y) ≤ (c/2)|y|² + |x|²/(2c)`. -/
theorem re_mul_conj_le (x y : ℂ) {c : ℝ} (hc : 0 < c) :
    (x * conj y).re ≤ c / 2 * ‖y‖ ^ 2 + ‖x‖ ^ 2 / (2 * c) := by
  have h1 : (x * conj y).re ≤ ‖x‖ * ‖y‖ := by
    calc (x * conj y).re ≤ ‖x * conj y‖ := Complex.re_le_norm _
      _ = ‖x‖ * ‖y‖ := by rw [norm_mul, Complex.norm_conj]
  have h2 : ‖x‖ * ‖y‖ ≤ c / 2 * ‖y‖ ^ 2 + ‖x‖ ^ 2 / (2 * c) := by
    have : c / 2 * ‖y‖ ^ 2 + ‖x‖ ^ 2 / (2 * c) - ‖x‖ * ‖y‖ =
        (c * ‖y‖ - ‖x‖) ^ 2 / (2 * c) := by
      field_simp
      ring
    have : 0 ≤ (c * ‖y‖ - ‖x‖) ^ 2 / (2 * c) := by positivity
    linarith
  linarith

/-- **Galerkin energy inequality, uniform in the truncation**:
`Re Σ_k G_k(u)·conj u_k ≤ -(ν/2) D + F₋₁/(2ν)`. -/
theorem energy_rate_re_le {S : Finset Mode} (hS : Symmetric S) (h0 : (0 : Mode) ∉ S)
    {ν : ℝ} (hν : 0 < ν) (f u : Coeffs) (hu : DivFreeOn S u)
    (hreal : RealField u) :
    (∑ k ∈ S, bdot (galerkinField ν S f u k) (u (-k))).re ≤
      -(ν / 2) * dissS S u + forceNeg1 S f / (2 * ν) := by
  rw [energy_rate_eq hS ν f u hu, Complex.re_sum]
  have hk : ∀ k ∈ S, (((-(ν : ℂ) * normSq3 k) * bdot (u k) (u (-k)) +
      bdot (f k) (u (-k)))).re ≤
      -(ν / 2) * (normSqR k * cnormSq (u k)) +
        cnormSq (f k) / normSqR k / (2 * ν) := by
    intro k hkS
    have hkne : k ≠ 0 := fun h => h0 (h ▸ hkS)
    have hw : 0 < normSqR k := lt_of_lt_of_le one_pos (one_le_normSqR hkne)
    have hu' : u (-k) = fun i => conj (u k i) := funext (hreal k)
    rw [hu', bdot_self_conj, normSq3_eq_normSqR, Complex.add_re]
    have hfirst : ((-(ν : ℂ) * (normSqR k : ℂ)) * (cnormSq (u k) : ℂ)).re =
        -ν * (normSqR k * cnormSq (u k)) := by
      rw [show (-(ν : ℂ) * (normSqR k : ℂ)) * (cnormSq (u k) : ℂ) =
          ((-ν * (normSqR k * cnormSq (u k)) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    rw [hfirst]
    have hsecond : (bdot (f k) fun i => conj (u k i)).re ≤
        ν * normSqR k / 2 * cnormSq (u k) +
          cnormSq (f k) / (2 * (ν * normSqR k)) := by
      simp only [bdot, Complex.re_sum, cnormSq, Finset.mul_sum, Finset.sum_div]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ =>
        re_mul_conj_le (f k i) (u k i) (mul_pos hν hw)
    have heq : cnormSq (f k) / (2 * (ν * normSqR k)) =
        cnormSq (f k) / normSqR k / (2 * ν) := by
      field_simp
    rw [heq] at hsecond
    nlinarith [hsecond]
  calc (∑ k ∈ S, (((-(ν : ℂ) * normSq3 k) * bdot (u k) (u (-k)) +
        bdot (f k) (u (-k)))).re)
      ≤ ∑ k ∈ S, (-(ν / 2) * (normSqR k * cnormSq (u k)) +
          cnormSq (f k) / normSqR k / (2 * ν)) := Finset.sum_le_sum hk
    _ = -(ν / 2) * dissS S u + forceNeg1 S f / (2 * ν) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
        rfl

theorem cnormSq_nonneg (z : ComplexSpace) : 0 ≤ cnormSq z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energyS_le_dissS {S : Finset Mode} (h0 : (0 : Mode) ∉ S) (u : Coeffs) :
    energyS S u ≤ dissS S u := by
  refine Finset.sum_le_sum fun k hk => ?_
  have hkne : k ≠ 0 := fun h => h0 (h ▸ hk)
  have := one_le_normSqR hkne
  nlinarith [cnormSq_nonneg (u k)]

/-- **Stationary energy bound**: a stationary Galerkin state has
`E ≤ D ≤ F₋₁/ν²`, for every truncation. -/
theorem stationary_energy_le {S : Finset Mode} (hS : Symmetric S)
    (h0 : (0 : Mode) ∉ S) {ν : ℝ} (hν : 0 < ν) (f u : Coeffs)
    (hu : DivFreeOn S u) (hreal : RealField u)
    (hstat : ∀ k ∈ S, galerkinField ν S f u k = 0) :
    energyS S u ≤ forceNeg1 S f / ν ^ 2 ∧ dissS S u ≤ forceNeg1 S f / ν ^ 2 := by
  have hrate := energy_rate_re_le hS h0 hν f u hu hreal
  have hzero : (∑ k ∈ S, bdot (galerkinField ν S f u k) (u (-k))) = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [hstat k hk]; simp [bdot]
  rw [hzero, Complex.zero_re] at hrate
  have hD : dissS S u ≤ forceNeg1 S f / ν ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : ν / 2 * dissS S u ≤ forceNeg1 S f / (2 * ν) := by linarith
    have h2 : forceNeg1 S f / (2 * ν) * (2 * ν) = forceNeg1 S f := by
      field_simp
    nlinarith
  exact ⟨le_trans (energyS_le_dissS h0 u) hD, hD⟩

/-! ## Sharpness: a Kolmogorov shear flow attains the constant -/

/-- The unit mode `e₁`. -/
def e1 : Mode := ![1, 0, 0]

/-- Modes `±e₁`. -/
def shearModes : Finset Mode := {e1, -e1}

/-- Shear coefficients `u_{±e₁} = e₂` (the flow `2 cos x₁ e₂`). -/
def shearField (k : Mode) : ComplexSpace :=
  if k = e1 ∨ k = -e1 then ![0, 1, 0] else 0

/-- The forcing `f = ν u` that holds the shear flow stationary. -/
def shearForce (ν : ℝ) (k : Mode) : ComplexSpace := (ν : ℂ) • shearField k

theorem shear_symmetric : Symmetric shearModes := by
  intro k hk
  simp only [shearModes, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
  rcases hk with h | h <;> subst h <;> simp

theorem shear_zero_not_mem : (0 : Mode) ∉ shearModes := by
  simp only [shearModes, e1, Finset.mem_insert, Finset.mem_singleton]
  decide

theorem shear_divFree : DivFreeOn shearModes shearField := by
  intro k hk
  simp only [shearModes, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h <;> subst h <;>
    simp [kdot, shearField, e1, Fin.sum_univ_three]

theorem shear_real : RealField shearField := by
  intro k i
  by_cases h : k = e1 ∨ k = -e1
  · have h' : -k = e1 ∨ -k = -e1 := by
      rcases h with h | h <;> subst h <;> simp
    simp only [shearField, h, h', if_true]
    fin_cases i <;> simp
  · have h' : ¬(-k = e1 ∨ -k = -e1) := by
      intro h'; apply h
      rcases h' with h' | h'
      · right; rw [← h', neg_neg]
      · left; rw [← neg_neg k, h', neg_neg]
    unfold shearField
    rw [if_neg h', if_neg h]
    simp

theorem shear_convN_zero (k : Mode) (hk : k ∈ shearModes) :
    convN shearModes shearField k = 0 := by
  simp only [shearModes, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h <;> subst h <;>
    simp [convN, shearModes, e1, Finset.sum_insert] <;> decide

theorem shear_stationary {ν : ℝ} (k : Mode) (hk : k ∈ shearModes) :
    galerkinField ν shearModes (shearForce ν) shearField k = 0 := by
  have hnorm : normSq3 k = 1 := by
    simp only [shearModes, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with h | h <;> subst h <;> simp [normSq3, e1, Fin.sum_univ_three]
  have htr : bdot (shearField k) (freqC (modeR k)) = 0 := by
    rw [← kdot_eq_bdot]; exact shear_divFree k hk
  rw [galerkinField, shear_convN_zero k hk, map_zero, sub_zero, hnorm,
    shearForce, complexLeray_comm_multiplier,
    complexLeray_eq_self_of_transverse _ _ htr]
  simp

theorem shear_energy : energyS shearModes shearField = 2 := by
  simp [energyS, shearModes, shearField, cnormSq, e1, Finset.sum_insert,
    Fin.sum_univ_three]
  norm_num

theorem shear_forceNeg1 (ν : ℝ) :
    forceNeg1 shearModes (shearForce ν) = 2 * ν ^ 2 := by
  simp [forceNeg1, shearModes, shearForce, shearField, cnormSq, normSqR, e1,
    Finset.sum_insert, Fin.sum_univ_three]
  ring

/-- **Sharpness**: the shear flow is stationary and attains
`E = F₋₁/ν²`. -/
theorem stationary_energy_sharp {ν : ℝ} (hν : 0 < ν) :
    (∀ k ∈ shearModes, galerkinField ν shearModes (shearForce ν) shearField k = 0) ∧
      energyS shearModes shearField =
        forceNeg1 shearModes (shearForce ν) / ν ^ 2 ∧
      0 < energyS shearModes shearField := by
  refine ⟨fun k hk => shear_stationary k hk, ?_, ?_⟩
  · rw [shear_energy, shear_forceNeg1]
    field_simp
  · rw [shear_energy]; norm_num

/-- The admissible constants: `C` such that every stationary state of every
symmetric truncation obeys `E ≤ C F₋₁/ν²`. -/
def StationaryConstant (C : ℝ) : Prop :=
  ∀ (S : Finset Mode) (ν : ℝ) (f u : Coeffs), Symmetric S → (0 : Mode) ∉ S →
    0 < ν → DivFreeOn S u → RealField u →
    (∀ k ∈ S, galerkinField ν S f u k = 0) →
    energyS S u ≤ C * (forceNeg1 S f / ν ^ 2)

/-- **The optimal constant is exactly `1`**: `1` is admissible, and no
smaller constant is. -/
theorem stationary_constant_isLeast : IsLeast {C : ℝ | StationaryConstant C} 1 := by
  refine ⟨?_, ?_⟩
  · intro S ν f u hS h0 hν hu hreal hstat
    rw [one_mul]
    exact (stationary_energy_le hS h0 hν f u hu hreal hstat).1
  · intro C hC
    obtain ⟨hstat, heq, hpos⟩ := stationary_energy_sharp (ν := 1) one_pos
    have := hC shearModes 1 (shearForce 1) shearField shear_symmetric
      shear_zero_not_mem one_pos shear_divFree shear_real hstat
    rw [← heq] at this
    by_contra hlt
    push_neg at hlt
    nlinarith

/-! ## Trajectories: the integrated energy inequality -/

/-- Along a Galerkin trajectory, `d/dt E = 2 Re Σ_k G_k(u)·conj u_k`. -/
theorem hasDerivAt_energyS {S : Finset Mode} {ν : ℝ} {f : Coeffs}
    {u : ℝ → Coeffs} {t : ℝ} (hreal : RealField (u t))
    (hode : ∀ k ∈ S, HasDerivAt (fun s => u s k) (galerkinField ν S f (u t) k) t) :
    HasDerivAt (fun s => energyS S (u s))
      (2 * (∑ k ∈ S, bdot (galerkinField ν S f (u t) k) (u t (-k))).re) t := by
  have hk : ∀ k ∈ S, HasDerivAt (fun s => cnormSq (u s k))
      (2 * (bdot (galerkinField ν S f (u t) k) (u t (-k))).re) t := by
    intro k hkS
    have hcomp := hasDerivAt_pi.1 (hode k hkS)
    have hsum : HasDerivAt (fun s => ∑ i, ‖u s k i‖ ^ 2)
        (∑ i, 2 * inner ℝ (u t k i) (galerkinField ν S f (u t) k i)) t :=
      HasDerivAt.fun_sum fun i _ => (hcomp i).norm_sq
    have hu' : u t (-k) = fun i => conj (u t k i) := funext (hreal k)
    refine HasDerivAt.congr_deriv (f := fun s => cnormSq (u s k)) hsum ?_
    rw [hu', bdot, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.inner]
  have := HasDerivAt.fun_sum hk
  refine HasDerivAt.congr_deriv (f := fun s => energyS S (u s)) this ?_
  rw [Complex.re_sum, Finset.mul_sum]

/-- **Energy inequality for the forced Galerkin system, uniform in the
truncation**: along every real, divergence-free trajectory,
`E(t) ≤ e^{-νt} E(0) + (1 - e^{-νt}) F₋₁/ν²` for `t ≥ 0`. -/
theorem energy_trajectory_bound {S : Finset Mode} (hS : Symmetric S)
    (h0 : (0 : Mode) ∉ S) {ν : ℝ} (hν : 0 < ν) (f : Coeffs) (u : ℝ → Coeffs)
    (hdiv : ∀ t, DivFreeOn S (u t)) (hreal : ∀ t, RealField (u t))
    (hode : ∀ t, ∀ k ∈ S,
      HasDerivAt (fun s => u s k) (galerkinField ν S f (u t) k) t)
    {t : ℝ} (ht : 0 ≤ t) :
    energyS S (u t) ≤ energyS S (u 0) * Real.exp (-ν * t) +
      forceNeg1 S f / ν ^ 2 * (1 - Real.exp (-ν * t)) := by
  have hder : ∀ x, HasDerivAt (fun s => energyS S (u s))
      (2 * (∑ k ∈ S, bdot (galerkinField ν S f (u x) k) (u x (-k))).re) x :=
    fun x => hasDerivAt_energyS (hreal x) (hode x)
  have hbound : ∀ x, 2 * (∑ k ∈ S, bdot (galerkinField ν S f (u x) k)
      (u x (-k))).re ≤ -ν * energyS S (u x) + forceNeg1 S f / ν := by
    intro x
    have h1 := energy_rate_re_le hS h0 hν f (u x) (hdiv x) (hreal x)
    have h2 := energyS_le_dissS h0 (u x)
    have h3 : forceNeg1 S f / (2 * ν) * 2 = forceNeg1 S f / ν := by
      field_simp
    nlinarith
  have hg := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun s => energyS S (u s))
    (f' := fun x => 2 * (∑ k ∈ S, bdot (galerkinField ν S f (u x) k)
      (u x (-k))).re)
    (δ := energyS S (u 0)) (K := -ν) (ε := forceNeg1 S f / ν) (a := 0) (b := t)
    (fun x _ => (hder x).continuousAt.continuousWithinAt)
    (fun x _ _r hr => (hder x).hasDerivWithinAt.liminf_right_slope_le hr)
    le_rfl (fun x _ => hbound x) t ⟨ht, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (by linarith), sub_zero] at hg
  have : forceNeg1 S f / ν / -ν * (Real.exp (-ν * t) - 1) =
      forceNeg1 S f / ν ^ 2 * (1 - Real.exp (-ν * t)) := by
    field_simp
    ring
  linarith [hg, this]

/-! ## Zeta forcing -/

/-- `F₋₁` of a zeta forcing `|f_k| = A |k|^{-s}` is at most `A² Z(s+1)`,
for every truncation. -/
theorem forceNeg1_le_zeta {S : Finset Mode} (h0 : (0 : Mode) ∉ S)
    {s A : ℝ} (hs : 1 / 2 < s) (f : Coeffs)
    (hf : ∀ k ∈ S, cnormSq (f k) = A ^ 2 * ((normSqZ k : ℕ) : ℝ) ^ (-s)) :
    forceNeg1 S f ≤ A ^ 2 * epsteinZeta (s + 1) := by
  have hsum := (summable_epsteinTerm_iff (s + 1)).2 (by linarith)
  have hterm : ∀ k ∈ S, cnormSq (f k) / normSqR k =
      A ^ 2 * epsteinTerm (s + 1) k := by
    intro k hk
    have hkne : k ≠ 0 := fun h => h0 (h ▸ hk)
    have hpos : (0 : ℝ) < (normSqZ k : ℝ) := by exact_mod_cast one_le_normSqZ hkne
    rw [hf k hk, normSqR_eq_normSqZ, epsteinTerm, if_neg hkne,
      show -(s + 1) = -s + (-1 : ℝ) by ring, Real.rpow_add hpos,
      Real.rpow_neg_one]
    field_simp
  rw [forceNeg1, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum S fun k _ => epsteinTerm_nonneg _ k) (sq_nonneg A)

/-- **Zeta-forced stationary states**: for `|f_k| = A|k|^{-s}`, `s > 1/2`,
every stationary state of every symmetric truncation has
`E ≤ A² Z(s+1)/ν²`. -/
theorem stationary_energy_le_zeta {S : Finset Mode} (hS : Symmetric S)
    (h0 : (0 : Mode) ∉ S) {ν : ℝ} (hν : 0 < ν) {s A : ℝ} (hs : 1 / 2 < s)
    (f u : Coeffs) (hu : DivFreeOn S u) (hreal : RealField u)
    (hf : ∀ k ∈ S, cnormSq (f k) = A ^ 2 * ((normSqZ k : ℕ) : ℝ) ^ (-s))
    (hstat : ∀ k ∈ S, galerkinField ν S f u k = 0) :
    energyS S u ≤ A ^ 2 * epsteinZeta (s + 1) / ν ^ 2 := by
  refine le_trans (stationary_energy_le hS h0 hν f u hu hreal hstat).1 ?_
  exact div_le_div_of_nonneg_right (forceNeg1_le_zeta h0 hs f hf)
    (by positivity)

/-- **Sharpened `s = 1` zeta-forced stationary energy bound**: uses the exact shell-1
stratification `epsteinZeta_two_sharpened_bounds` (`26 = 6 + 12 + 8`) to tighten the
explicit upper constant by `145/9` relative to the coarse shell bound. -/
theorem stationary_energy_le_zeta_two_sharpened {S : Finset Mode} (hS : Symmetric S)
    (h0 : (0 : Mode) ∉ S) {ν : ℝ} (hν : 0 < ν) {A : ℝ}
    (f u : Coeffs) (hu : DivFreeOn S u) (hreal : RealField u)
    (hf : ∀ k ∈ S, cnormSq (f k) = A ^ 2 * ((normSqZ k : ℕ) : ℝ) ^ (-(1 : ℝ)))
    (hstat : ∀ k ∈ S, galerkinField ν S f u k = 0) :
    energyS S u ≤ A ^ 2 * (4 * Real.pi ^ 2 + Real.pi ^ 4 / 45 - 145 / 9) / ν ^ 2 := by
  have h1 := stationary_energy_le_zeta hS h0 hν (s := 1) (by norm_num) f u hu hreal hf hstat
  have h2 : epsteinZeta (1 + 1) ≤ 4 * Real.pi ^ 2 + Real.pi ^ 4 / 45 - 145 / 9 := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using epsteinZeta_two_sharpened_bounds.2
  refine le_trans h1 ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (sq_nonneg A)) (by positivity)

/-- **Arbitrary-modulus peeled zeta-forcing bound**: for any modulus `M ≥ 1` (no mod-8
restriction), if the retained forcing modes `S` avoid the zero-residue sublattice
`M · ℤ³`, then `F₋₁ ≤ A² (1 - M^{-2(s+1)}) Z(s+1)`. -/
theorem forceNeg1_peeled_le {M : ℕ} (hM : 1 ≤ M) {S : Finset Mode}
    (h0 : (0 : Mode) ∉ S) (hpeel : ∀ k ∈ S, modChart M k ≠ 0)
    {s A : ℝ} (hs : 1 / 2 < s) (f : Coeffs)
    (hf : ∀ k ∈ S, cnormSq (f k) = A ^ 2 * ((normSqZ k : ℕ) : ℝ) ^ (-s)) :
    forceNeg1 S f ≤ A ^ 2 * ((1 - (M : ℝ) ^ (-(2 * (s + 1)))) * epsteinZeta (s + 1)) := by
  have hσ : (3 / 2 : ℝ) < s + 1 := by linarith
  have hsum : Summable fun k : Fin 3 → ℤ =>
      if modChart M k ≠ 0 then epsteinTerm (s + 1) k else 0 :=
    Summable.of_nonneg_of_le
      (fun k => by split_ifs <;> [exact epsteinTerm_nonneg _ k; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact epsteinTerm_nonneg _ k])
      ((summable_epsteinTerm_iff (s + 1)).2 hσ)
  have hterm : ∀ k ∈ S, cnormSq (f k) / normSqR k =
      A ^ 2 * (if modChart M k ≠ 0 then epsteinTerm (s + 1) k else 0) := by
    intro k hk
    have hkne : k ≠ 0 := fun h => h0 (h ▸ hk)
    have hpos : (0 : ℝ) < (normSqZ k : ℝ) := by exact_mod_cast one_le_normSqZ hkne
    rw [if_pos (hpeel k hk), hf k hk, normSqR_eq_normSqZ, epsteinTerm, if_neg hkne,
      show -(s + 1) = -s + (-1 : ℝ) by ring, Real.rpow_add hpos, Real.rpow_neg_one]
    field_simp
  rw [forceNeg1, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← peeledEpstein_eq hM hσ]
  exact mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum S fun k _ => by split_ifs <;> [exact epsteinTerm_nonneg _ k; exact le_rfl])
    (sq_nonneg A)

end Navier.ZetaForcing
