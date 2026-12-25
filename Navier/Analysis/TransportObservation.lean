import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Finite tracer observability and diffusion-limited spectral selection

For calibrated local gradients, the linear observation map identifies transport
only under an injectivity condition. Two-tracer inversion has a determinant
condition and explicit stability bound. Separately, under the scalar uniform
amplitude/noise diffusion model, the information shape has a unique optimal
radial scale. These contracts do not infer missing observations or prove
physical wind from RGB frames. -/

open scoped BigOperators

namespace Navier.Analysis.TransportObservation

def observe {m d : ℕ} (G : Fin m → Fin d → ℝ) (u : Fin d → ℝ) : Fin m → ℝ :=
  fun i => ∑ j, G i j * u j

theorem observe_sub {m d : ℕ} (G : Fin m → Fin d → ℝ) (u v : Fin d → ℝ) :
    observe G (u-v) = observe G u - observe G v := by
  funext i
  simp only [observe, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem observe_injective_of_trivial_null {m d : ℕ} (G : Fin m → Fin d → ℝ)
    (h : ∀ z : Fin d → ℝ, observe G z = 0 → z = 0) : Function.Injective (observe G) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply h
  rw [observe_sub, huv, sub_self]

theorem observe_not_injective_of_null {m d : ℕ} (G : Fin m → Fin d → ℝ)
    (z : Fin d → ℝ) (hz : z ≠ 0) (hG : observe G z = 0) :
    ¬ Function.Injective (observe G) := by
  intro h
  apply hz
  apply h
  rw [hG]
  funext i
  simp [observe]

theorem observe_injective_of_independent_columns {m d : ℕ} (G : Fin m → Fin d → ℝ)
    (h : LinearIndependent ℝ (fun j : Fin d => fun i : Fin m => G i j)) :
    Function.Injective (observe G) := by
  apply observe_injective_of_trivial_null
  intro z hz
  have hsum : (∑ j : Fin d, z j • (fun i : Fin m => G i j)) = 0 := by
    funext i
    simpa [observe, smul_eq_mul, mul_comm] using congrFun hz i
  funext j
  exact (Fintype.linearIndependent_iff.mp h z hsum) j

theorem two_tracer_unique {a b c d x y x' y' : ℝ}
    (hdet : a*d-b*c ≠ 0)
    (h₁ : a*x+b*y = a*x'+b*y') (h₂ : c*x+d*y = c*x'+d*y') :
    x=x' ∧ y=y' := by
  have hx : (a*d-b*c)*(x-x') = 0 := by linear_combination d*h₁-b*h₂
  have hy : (a*d-b*c)*(y-y') = 0 := by linear_combination a*h₂-c*h₁
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet),
         sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdet)⟩

theorem two_tracer_error_exact {a b c d x y x' y' e₁ e₂ : ℝ}
    (hdet : a*d-b*c ≠ 0)
    (h₁ : a*x+b*y-(a*x'+b*y') = e₁)
    (h₂ : c*x+d*y-(c*x'+d*y') = e₂) :
    x-x' = (d*e₁-b*e₂)/(a*d-b*c) ∧
    y-y' = (a*e₂-c*e₁)/(a*d-b*c) := by
  constructor
  · apply (eq_div_iff hdet).2
    linear_combination d*h₁-b*h₂
  · apply (eq_div_iff hdet).2
    linear_combination a*h₂-c*h₁

theorem two_tracer_error_bound {a b c d x y x' y' e₁ e₂ : ℝ}
    (hdet : a*d-b*c ≠ 0)
    (h₁ : a*x+b*y-(a*x'+b*y') = e₁)
    (h₂ : c*x+d*y-(c*x'+d*y') = e₂) :
    |x-x'| ≤ (|d| * |e₁| + |b| * |e₂|) / |a*d-b*c| ∧
    |y-y'| ≤ (|a| * |e₂| + |c| * |e₁|) / |a*d-b*c| := by
  obtain ⟨hx,hy⟩ := two_tracer_error_exact hdet h₁ h₂
  constructor
  · rw [hx, abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    simpa [abs_mul, abs_neg] using abs_sub_le (d*e₁) 0 (b*e₂)
  · rw [hy, abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    simpa [abs_mul, abs_neg] using abs_sub_le (a*e₂) 0 (c*e₁)

theorem information_shape_le (x : ℝ) :
    x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h : x ≤ Real.exp (x - 1) := by
    linarith [Real.add_one_le_exp (x - 1)]
  calc
    _ ≤ Real.exp (x - 1) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
      ring

theorem information_shape_lt (x : ℝ) (hx : x ≠ 1) :
    x * Real.exp (-x) < Real.exp (-1) := by
  have h : x < Real.exp (x - 1) := by
    linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hx)]
  calc
    _ < Real.exp (x - 1) * Real.exp (-x) :=
      mul_lt_mul_of_pos_right h (Real.exp_pos _)
    _ = Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- For a = 2κΔt > 0 and s = |k|², s*exp(-a*s)
is maximized at s = 1/a. The directional information tensor additionally
depends on k/|k|; this is the scalar radial weight only. -/
theorem diffusion_limited_scale_max (a s : ℝ) (ha : 0 < a) :
    s * Real.exp (-(a * s)) ≤ (1 / a) * Real.exp (-1) := by
  apply le_of_mul_le_mul_left _ ha
  calc
    a * (s * Real.exp (-(a * s))) =
        (a * s) * Real.exp (-(a * s)) := by ring
    _ ≤ Real.exp (-1) := information_shape_le (a * s)
    _ = a * ((1 / a) * Real.exp (-1)) := by
      field_simp

theorem diffusion_limited_scale_strict (a s : ℝ) (ha : 0 < a)
    (hs : s ≠ 1 / a) :
    s * Real.exp (-(a * s)) < (1 / a) * Real.exp (-1) := by
  have h : a * s ≠ 1 := by
    intro heq
    apply hs
    apply (eq_div_iff ha.ne').mpr
    linarith
  apply lt_of_mul_lt_mul_left _ ha.le
  calc
    a * (s * Real.exp (-(a * s))) =
        (a * s) * Real.exp (-(a * s)) := by ring
    _ < Real.exp (-1) := information_shape_lt (a * s) h
    _ = a * ((1 / a) * Real.exp (-1)) := by
      field_simp

theorem diffusion_limited_scale_eq_iff (a s : ℝ) (ha : 0 < a) :
    s * Real.exp (-(a * s)) = (1 / a) * Real.exp (-1) ↔ s = 1 / a := by
  constructor
  · intro h
    by_contra hs
    exact (ne_of_lt (diffusion_limited_scale_strict a s ha hs)) h
  · intro hs
    subst s
    have h : a * (1 / a) = 1 := by field_simp
    rw [h]

/-- A known common additive forcing offset cannot create observation
identifiability. It cancels between hypotheses. -/
theorem known_forcing_observation_injective_iff {m d : ℕ}
    (G : Fin m → Fin d → ℝ) (f : Fin m → ℝ) :
    Function.Injective (fun u => observe G u + f) ↔
      Function.Injective (observe G) := by
  constructor
  · intro h u v huv
    apply h
    exact congrArg (fun v => v + f) huv
  · intro h u v huv
    apply h
    exact add_right_cancel huv

/-- Multiple action-calibrated observations identify the state precisely
when their joint nullspace contains only zero, in the stated linear model. -/
def activeObserve {A : Type*} {m d : ℕ}
    (G : A → Fin m → Fin d → ℝ) (u : Fin d → ℝ) :
    A → Fin m → ℝ := fun a => observe (G a) u

theorem activeObserve_injective_iff_joint_null {A : Type*} {m d : ℕ}
    (G : A → Fin m → Fin d → ℝ) :
    Function.Injective (activeObserve G) ↔
      (∀ z : Fin d → ℝ, (∀ a, observe (G a) z = 0) → z = 0) := by
  constructor
  · intro h z hz
    apply h
    funext a i
    have hh := congrFun (hz a) i
    simpa [activeObserve, observe] using hh
  · intro h u v huv
    apply sub_eq_zero.mp
    apply h
    intro a
    have hh : observe (G a) u = observe (G a) v := congrFun huv a
    rw [observe_sub, hh, sub_self]

/-- A second calibrated measurement intersects the existing feasible fiber;
there is no guarantee of strict gain without separation. -/
theorem active_fiber_card_le {H Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    (S : Finset H) (f : H → Y) (g : H → Z) (y : Y) (z : Z) :
    ((S.filter (fun h => f h = y ∧ g h = z)).card) ≤
      (S.filter (fun h => f h = y)).card := by
  apply Finset.card_le_card
  intro h hh
  rw [Finset.mem_filter] at hh ⊢
  exact ⟨hh.1, hh.2.1⟩

/-- Energy-limited scalar information objective under a per-mode gain
bound. This is not a vector conditioning or unconstrained optimality claim. -/
theorem budgeted_mode_gain_le {ι : Type*} (S : Finset ι)
    (energy gain : ι → ℝ) (B M : ℝ)
    (he : ∀ i ∈ S, 0 ≤ energy i) (hg : ∀ i ∈ S, gain i ≤ M)
    (hB : (∑ i ∈ S, energy i) ≤ B) (hM : 0 ≤ M) :
    (∑ i ∈ S, energy i * gain i) ≤ B * M := by
  calc
    _ ≤ ∑ i ∈ S, energy i * M :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hg i hi) (he i hi))
    _ = (∑ i ∈ S, energy i) * M := by rw [Finset.sum_mul]
    _ ≤ B * M := mul_le_mul_of_nonneg_right hB hM

/-- Finite prime-indexed (or other) calibrated spectral catalogues have the
same diffusion-limited scalar upper bound when the mode model applies. -/
theorem budgeted_diffusion_information_le {ι : Type*} (S : Finset ι)
    (energy s : ι → ℝ) (a B : ℝ) (ha : 0 < a)
    (he : ∀ i ∈ S, 0 ≤ energy i)
    (hB : (∑ i ∈ S, energy i) ≤ B) :
    (∑ i ∈ S, energy i * (s i * Real.exp (-(a * s i)))) ≤
      B * ((1/a) * Real.exp (-1)) :=
  budgeted_mode_gain_le S energy (fun i => s i * Real.exp (-(a * s i))) B _
    he (fun i _ => diffusion_limited_scale_max a (s i) ha) hB (by positivity)

/-- Perturbation of a calibrated observation operator. All norms use the
same chosen normed spaces; no claim that RGB supplies this calibration. -/
theorem calibrated_gain_lower {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (G Gh : E →+ F) (gamma delta : ℝ)
    (hgain : ∀ z, gamma * ‖z‖ ≤ ‖Gh z‖)
    (herr : ∀ z, ‖Gh z - G z‖ ≤ delta * ‖z‖) (z : E) :
    (gamma-delta) * ‖z‖ ≤ ‖G z‖ := by
  have ht : ‖Gh z‖ ≤ ‖Gh z - G z‖ + ‖G z‖ := by
    calc
      _ = ‖(Gh z - G z) + G z‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith [hgain z, herr z, ht]

theorem calibrated_gain_injective {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (G Gh : E →+ F) (gamma delta : ℝ)
    (hmargin : delta < gamma)
    (hgain : ∀ z, gamma * ‖z‖ ≤ ‖Gh z‖)
    (herr : ∀ z, ‖Gh z - G z‖ ≤ delta * ‖z‖) :
    Function.Injective G := by
  intro x y hxy
  have h := calibrated_gain_lower G Gh gamma delta hgain herr (x-y)
  rw [map_sub, hxy, sub_self, norm_zero] at h
  have hz : ‖x-y‖ = 0 := by
    by_contra hn
    have hpos : 0 < (gamma-delta) * ‖x-y‖ :=
      mul_pos (sub_pos.mpr hmargin) (lt_of_le_of_ne (norm_nonneg (x-y)) (Ne.symm hn))
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Robust reconstruction with explicit observed residual, data error and
operator error. A margin failure cannot give a finite certified inverse. -/
theorem calibrated_residual_reconstruction_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (G Gh : E →+ F) (gamma delta db r : ℝ)
    (hmargin : delta < gamma)
    (hgain : ∀ z, gamma * ‖z‖ ≤ ‖Gh z‖)
    (herr : ∀ z, ‖Gh z - G z‖ ≤ delta * ‖z‖)
    (u uh : E) (b bh : F)
    (htruth : G u = b)
    (hdata : ‖bh-b‖ ≤ db)
    (hresid : ‖Gh uh-bh‖ ≤ r) :
    ‖uh-u‖ ≤ (delta * ‖uh‖ + r + db)/(gamma-delta) := by
  have hl := calibrated_gain_lower G Gh gamma delta hgain herr (uh-u)
  rw [map_sub,htruth] at hl
  have hr : ‖G uh - b‖ ≤ delta * ‖uh‖ + r + db := by
    have hmodel : ‖G uh-Gh uh‖ ≤ delta * ‖uh‖ := by
      rw [norm_sub_rev]
      exact herr uh
    have hsum : G uh-b = (G uh-Gh uh)+(Gh uh-bh)+(bh-b) := by abel
    rw [hsum]
    calc
      _ ≤ ‖(G uh-Gh uh)+(Gh uh-bh)‖ + ‖bh-b‖ := norm_add_le _ _
      _ ≤ (‖G uh-Gh uh‖+‖Gh uh-bh‖)+‖bh-b‖ := by
        exact add_le_add (norm_add_le (G uh-Gh uh) (Gh uh-bh)) le_rfl
      _ ≤ _ := by linarith
  apply (le_div_iff₀ (sub_pos.mpr hmargin)).mpr
  linarith [hl,hr, mul_comm (gamma-delta) ‖uh-u‖]

/-- Two unit-noise observations on the complementary rows (2,2),(2,-2)
provide an isotropic directional information floor of 8. -/
theorem complementary_bundle_information (x y : ℝ) :
    (2*x+2*y)^2+(2*x-2*y)^2 = 8*(x^2+y^2) := by ring

/-- Choosing the individually strongest row (10,0) first need not maximize
the final worst-direction information: both remaining two-row bundles have
only 4 at the unit vertical direction, while the complementary bundle has 8. -/
theorem greedy_scalar_can_miss_directional_floor :
    (10:ℝ)^2 > (2:ℝ)^2+(2:ℝ)^2 ∧
    ((10:ℝ)*0)^2+((2:ℝ)*0+(2:ℝ)*1)^2 < 8 ∧
    ((10:ℝ)*0)^2+((2:ℝ)*0-(2:ℝ)*1)^2 < 8 := by norm_num

/-- Periodic tracer independent of the horizontal coordinate. -/
noncomputable def shearPassiveTracer (kappa t y : ℝ) : ℝ := Real.exp (-kappa*t) * Real.cos y

/-- Horizontal velocity component; the transverse component is zero. -/
noncomputable def horizontalShear (sgn y : ℝ) : ℝ := sgn * Real.sin y

theorem shearTracer_time_deriv (kappa t y : ℝ) :
    deriv (fun t => shearPassiveTracer kappa t y) t =
      -kappa * shearPassiveTracer kappa t y := by
  have h := ((Real.hasDerivAt_exp (-kappa*t)).comp t
    ((hasDerivAt_id t).const_mul (-kappa))).mul_const (Real.cos y)
  unfold shearPassiveTracer
  have hd : deriv (fun x : ℝ => Real.exp (-kappa*x) * Real.cos y) t =
      Real.exp (-kappa*t) * (-kappa*1) * Real.cos y := by
    simpa only [Function.comp_apply] using h.deriv
  rw [hd]
  ring

theorem shearTracer_y_deriv (kappa t y : ℝ) :
    deriv (shearPassiveTracer kappa t) y = -Real.exp (-kappa*t)*Real.sin y := by
  have h := (Real.hasDerivAt_cos y).const_mul (Real.exp (-kappa*t))
  unfold shearPassiveTracer
  rw [h.deriv]
  ring

theorem shearTracer_yy_deriv (kappa t y : ℝ) :
    deriv (fun y => deriv (shearPassiveTracer kappa t) y) y =
      -shearPassiveTracer kappa t y := by
  have hfun : (fun y => deriv (shearPassiveTracer kappa t) y) =
      (fun y => -Real.exp (-kappa*t)*Real.sin y) :=
    funext (shearTracer_y_deriv kappa t)
  rw [hfun]
  rw [((Real.hasDerivAt_sin y).const_mul (-Real.exp (-kappa*t))).deriv]
  unfold shearPassiveTracer
  ring

/-- A single horizontal-independent tracer has no advective sensitivity
to any horizontal shear. This holds pointwise, not just on samples. -/
theorem horizontal_shear_blind_tracer (kappa t x y sgn : ℝ) :
    horizontalShear sgn y * deriv (fun _ : ℝ => shearPassiveTracer kappa t y) x = 0 := by
  simp

/-- The passive tracer satisfies the heat equation and the horizontal
advection-diffusion component for either sign of this shear. -/
theorem shear_passive_transport_identity (kappa t x y sgn : ℝ) :
    deriv (fun t => shearPassiveTracer kappa t y) t +
      horizontalShear sgn y * deriv (fun _ : ℝ => shearPassiveTracer kappa t y) x =
      kappa * deriv (fun y => deriv (shearPassiveTracer kappa t) y) y := by
  rw [shearTracer_time_deriv, horizontal_shear_blind_tracer, shearTracer_yy_deriv]
  ring

theorem horizontalShear_y_deriv (sgn y : ℝ) :
    deriv (horizontalShear sgn) y = sgn * Real.cos y := by
  exact ((Real.hasDerivAt_sin y).const_mul sgn).deriv

theorem horizontalShear_yy_deriv (sgn y : ℝ) :
    deriv (fun y => deriv (horizontalShear sgn) y) y = -horizontalShear sgn y := by
  have hfun : (fun y => deriv (horizontalShear sgn) y) =
      (fun y => sgn*Real.cos y) := funext (horizontalShear_y_deriv sgn)
  rw [hfun]
  rw [((Real.hasDerivAt_cos y).const_mul sgn).deriv]
  unfold horizontalShear
  ring

/-- The viscous term in this steady shear balances the declared horizontal
forcing νu. This pins a component identity, not a general 3D NS theorem. -/
theorem horizontal_shear_force_balance (nu sgn y : ℝ) :
    nu * deriv (fun y => deriv (horizontalShear sgn) y) y +
      nu * horizontalShear sgn y = 0 := by
  rw [horizontalShear_yy_deriv]
  ring

/-- A second tracer with horizontal derivative cos x separates opposite
shears at every point with nonzero measured sensitivity. -/
theorem opposite_shears_separated_by_second_tracer (x y : ℝ)
    (h : Real.sin y * Real.cos x ≠ 0) :
    horizontalShear 1 y * deriv Real.sin x ≠
      horizontalShear (-1) y * deriv Real.sin x := by
  rw [Real.deriv_sin]
  unfold horizontalShear
  intro heq
  apply h
  linarith

end Navier.Analysis.TransportObservation
