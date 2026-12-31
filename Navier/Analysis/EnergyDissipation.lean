import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Integrated energy-dissipation identity for the projected (Galerkin) system

For the abstract projected Navier–Stokes system `u' = −ν A u + B u` on a real
inner-product space — `A` the (projected) Stokes operator, `B` the projected
nonlinearity with the skew property `⟨B u, u⟩ = 0` — pairing the equation with
`u` and integrating in time gives the **energy-dissipation identity**

  `‖u(T)‖² + 2ν ∫₀ᵀ ⟨A u(t), u(t)⟩ dt = ‖u(0)‖²`,

the exact finite-mode energy *equality* of the Galerkin construction
[Leray, Acta Math. 63 (1934), §§18–20; Temam, *Navier–Stokes Equations*,
Ch. III §3, eq. (3.29); Constantin–Foias, *NSE*, Ch. II].  Its `t ≥ 0`
half-line form consumes exactly the forward solutions produced by
`Navier.Analysis.LerayWeak.finiteDim_dissipative_ode_global`
(right-derivatives within `Set.Ici 0`), using the right-derivative fundamental
theorem of calculus (`intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`,
which needs the derivative only on the open interior `Ioo 0 T`).

* `energy_dissipation_identity_forward` — the identity itself.
* `dissipation_integral_le_forward` — the `Set.Ioc`-integral corollary
  `∫_{(0,T]} ⟨A u, u⟩ ≤ ‖u(0)‖²/(2ν)`: with `A := A_m` the projected Stokes
  operator (`⟨A_m u, u⟩` = enstrophy of the finite-mode field) this is
  pointwise-in-`m` exactly the `UniformEnstrophyBound` field of
  `Navier.Analysis.LerayWeak.GalerkinApproximation`, with the uniform constant
  `C = ‖u₀‖²/(2ν)`.  This banks the dissipation-bound engine of
  `galerkin_approximation_exists`; only the finite-mode basis and the
  time-regularity/consistency bookkeeping remain there.

Sign conventions match `Navier.Analysis.LerayWeak.galerkin_apriori_bound`
(`u' = −(ν • A u) + B u`, `A` dissipative, `B` skew); the identity itself does
not need dissipativity of `A` — only the skewness of `B` — and the corollary
needs only `ν > 0` and `‖u(T)‖² ≥ 0`.
-/

set_option autoImplicit false

noncomputable section

open intervalIntegral MeasureTheory Set

namespace Navier.Analysis.EnergyDissipation

/-- **Integrated energy-dissipation identity (forward form).**  If `u` solves
the abstract projected system `u' = −(ν • A u) + B u` forward in time (as
right-derivatives within `Set.Ici 0`, the exact output shape of
`finiteDim_dissipative_ode_global`), with `B` skew along the trajectory and
`t ↦ ⟨A u(t), u(t)⟩` continuous on `[0, ∞)`, then for every `T ≥ 0`

  `‖u T‖² + 2ν ∫₀ᵀ ⟨A (u t), u t⟩ dt = ‖u 0‖²`.

Pairing the ODE with `u` kills the skew term, so `(‖u‖²)' = −2ν⟨A u, u⟩`; the
right-derivative FTC (`integral_eq_sub_of_hasDeriv_right_of_le`, derivative
needed only on `Ioo 0 T`) integrates this exactly.  [Leray 1934 §§18–20;
Temam III §3 eq. (3.29).] -/
theorem energy_dissipation_identity_forward
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : ℝ) (A B : E → E) (u u' : ℝ → E)
    (hu : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (u' t) (Set.Ici (0 : ℝ)) t)
    (hode : ∀ t : ℝ, 0 ≤ t → u' t = -(ν • A (u t)) + B (u t))
    (hB : ∀ t : ℝ, 0 ≤ t → inner ℝ (B (u t)) (u t) = 0)
    (hcont : ContinuousOn (fun t : ℝ => (inner ℝ (A (u t)) (u t) : ℝ)) (Set.Ici (0 : ℝ)))
    {T : ℝ} (hT : 0 ≤ T) :
    ‖u T‖ ^ 2 + 2 * ν * (∫ t in (0 : ℝ)..T, (inner ℝ (A (u t)) (u t) : ℝ)) = ‖u 0‖ ^ 2 := by
  -- the squared norm has right-derivative `−2ν⟨A u, u⟩` on the interior
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) T,
      HasDerivWithinAt (fun s => ‖u s‖ ^ 2)
        (-(2 * ν) * (inner ℝ (A (u x)) (u x) : ℝ)) (Set.Ioi x) x := by
    intro x hx
    have hd : HasDerivWithinAt u (u' x) (Set.Ioi x) x :=
      (hu x hx.1.le).mono (fun y hy => le_trans hx.1.le (le_of_lt hy))
    have h := hd.inner ℝ hd
    have hrw : (fun s => ‖u s‖ ^ 2) = (fun s => (inner ℝ (u s) (u s) : ℝ)) := by
      funext s; rw [real_inner_self_eq_norm_sq]
    have heq : (inner ℝ (u x) (u' x) : ℝ) + inner ℝ (u' x) (u x)
        = -(2 * ν) * inner ℝ (A (u x)) (u x) := by
      rw [real_inner_comm (u' x) (u x), hode x hx.1.le, inner_add_left, inner_neg_left,
        inner_smul_left, hB x hx.1.le]
      simp only [conj_trivial, add_zero]
      ring
    rw [hrw, ← heq]
    exact h
  -- `‖u‖²` is continuous on `[0, T]` (from the within-derivatives)
  have hcontOn : ContinuousOn (fun s => ‖u s‖ ^ 2) (Set.Icc (0 : ℝ) T) := by
    intro s hs
    exact ((((hu s hs.1).continuousWithinAt).mono Set.Icc_subset_Ici_self).norm).pow 2
  -- the dissipation density is interval-integrable
  have hint : IntervalIntegrable
      (fun t => -(2 * ν) * (inner ℝ (A (u t)) (u t) : ℝ)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    exact continuousOn_const.mul (hcont.mono Set.Icc_subset_Ici_self)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hcontOn hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  linarith [hftc]

/-- **Uniform dissipation-integral bound (`UniformEnstrophyBound` shape).**  For
`ν > 0`, a forward solution of the projected system has

  `∫_{(0,T]} ⟨A (u t), u t⟩ dt ≤ ‖u 0‖² / (2ν)`  for every `T ≥ 0`.

This is the energy-dissipation identity plus `‖u T‖² ≥ 0`, in the
`Set.Ioc`-integral form that the `enstrophy_bounded` field of
`GalerkinApproximation` consumes: with `A := A_m` the projected Stokes operator
(`⟨A_m u, u⟩` = enstrophy of the finite-mode field) and
`‖u_m(0)‖ ≤ ‖u₀‖_{L²}` (Galerkin projection contraction), the constant
`C = ‖u₀‖²_{L²}/(2ν)` is uniform in `m`.  [Temam III §3; Leray 1934 §20.] -/
theorem dissipation_integral_le_forward
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : ℝ} (hν : 0 < ν) (A B : E → E) (u u' : ℝ → E)
    (hu : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (u' t) (Set.Ici (0 : ℝ)) t)
    (hode : ∀ t : ℝ, 0 ≤ t → u' t = -(ν • A (u t)) + B (u t))
    (hB : ∀ t : ℝ, 0 ≤ t → inner ℝ (B (u t)) (u t) = 0)
    (hcont : ContinuousOn (fun t : ℝ => (inner ℝ (A (u t)) (u t) : ℝ)) (Set.Ici (0 : ℝ)))
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in Set.Ioc (0 : ℝ) T, (inner ℝ (A (u t)) (u t) : ℝ)) ≤ ‖u 0‖ ^ 2 / (2 * ν) := by
  have hid := energy_dissipation_identity_forward ν A B u u' hu hode hB hcont hT
  rw [intervalIntegral.integral_of_le hT] at hid
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ν)]
  nlinarith [hid, sq_nonneg ‖u T‖]

/-- Tangency at z=q, strict elsewhere for q>0. -/
theorem cubic_tangent {z q : ℝ} (hz : 0 ≤ z) (hq : 0 ≤ q) :
    z^3*(q-z) ≤ q^3*(q-z) := by
  have h : 0 ≤ (z-q)^2 * (z^2+z*q+q^2) := by positivity
  linarith only [h]

/-- Multiply the stretching estimate by shifted enstrophy. Here z = √G,
e is enstrophy plus a nonnegative shift, and Y bounds G²/e. -/
theorem shifted_stretching {e d z ν k Y : ℝ} (he : 0 < e) (hn : 0 < ν)
    (hinterp : z^4 ≤ e*Y) (hstretch : d + 2*ν*Y ≤ 2*ν*k*z^3) :
    e*d ≤ 2*ν*(z^3*(k*e-z)) := by
  linarith only [mul_le_mul_of_nonneg_left hstretch he.le,
    mul_le_mul_of_nonneg_left hinterp hn.le]

/-- Pay for √G by enstrophy and the endpoint correction. -/
theorem enstrophy_step {e d z ν k : ℝ} (he : 0 < e) (hz : 0 ≤ z)
    (hn : 0 < ν) (hk : 0 < k)
    (h : e*d ≤ 2*ν*(z^3*(k*e-z))) :
    z ≤ k*e + (-d/e^2)/(2*ν*k^3) := by
  have ht := h.trans (mul_le_mul_of_nonneg_left
    (cubic_tangent hz (mul_pos hk he).le) (by positivity))
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ he
  linarith only [ht]

/-- Integrate a majorant with an exact reciprocal-enstrophy correction. -/
theorem integrate_enstrophy_majorant {e d E z : ℝ → ℝ} {T ν k L : ℝ}
    (hT : 0 ≤ T) (hn : 0 < ν) (hk : 0 < k)
    (he : ∀ t ∈ Icc 0 T, 0 < e t)
    (hc : ContinuousOn z (Icc 0 T)) (hd : ContinuousOn d (Icc 0 T))
    (hE : ∀ t ∈ Icc 0 T, HasDerivAt E (-2*ν*(e t-L)) t)
    (hder : ∀ t ∈ Icc 0 T, HasDerivAt e (d t) t)
    (h : ∀ t ∈ Icc 0 T, z t ≤ k*e t + (-d t/(e t)^2)/(2*ν*k^3)) :
    (∫ t in (0:ℝ)..T, z t) ≤ k/(2*ν)*(E 0-E T) + k*L*T +
      ((e T)⁻¹ - (e 0)⁻¹)/(2*ν*k^3) := by
  let F := fun t => -(k/(2*ν))*E t + k*L*t + (e t)⁻¹/(2*ν*k^3)
  let g := fun t => k*e t + (-d t/(e t)^2)/(2*ν*k^3)
  have ce : ContinuousOn e (Icc 0 T) :=
    fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc 0 T) :=
    (continuousOn_const.mul ce).add ((hd.neg.div (ce.pow 2)
      (fun t ht => pow_ne_zero _ (he t ht).ne')).div_const _)
  have hg : IntervalIntegrable g MeasureTheory.volume 0 T :=
    (show ContinuousOn g (uIcc 0 T) by rwa [uIcc_of_le hT]).intervalIntegrable
  have hz' : IntervalIntegrable z MeasureTheory.volume 0 T :=
    (show ContinuousOn z (uIcc 0 T) by rwa [uIcc_of_le hT]).intervalIntegrable
  have hf : ∀ t ∈ uIcc 0 T, HasDerivAt F (g t) t := by
    rw [uIcc_of_le hT]
    intro t ht
    have hh := (((hE t ht).const_mul (-(k/(2*ν)))).add
      ((hasDerivAt_id' t).const_mul (k*L))).add
      (((hder t ht).inv (he t ht).ne').div_const (2*ν*k^3))
    convert hh using 1
    dsimp [g]
    have het := he t ht
    field_simp; ring
  have hm := intervalIntegral.integral_mono_on hT hz' hg
    h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf hg] at hm
  exact hm.trans (le_of_eq (by dsimp [F]; ring))
/-- E is energy, e is enstrophy plus a constant shift, z is sqrt G. -/
theorem enstrophy_budget {e d E z : ℝ → ℝ} {T ν k L : ℝ}
    (hT : 0 ≤ T) (hn : 0 < ν) (hk : 0 < k)
    (he : ∀ t ∈ Icc 0 T, 0 < e t)
    (hz : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (hc : ContinuousOn z (Icc 0 T)) (hd : ContinuousOn d (Icc 0 T))
    (hE : ∀ t ∈ Icc 0 T, HasDerivAt E (-2*ν*(e t-L)) t)
    (hder : ∀ t ∈ Icc 0 T, HasDerivAt e (d t) t)
    (h : ∀ t ∈ Icc 0 T, e t*d t ≤ 2*ν*((z t)^3*(k*e t-z t))) :
    (∫ t in (0:ℝ)..T, z t) ≤ k/(2*ν)*(E 0-E T) + k*L*T +
      ((e T)⁻¹ - (e 0)⁻¹)/(2*ν*k^3) := by
  exact integrate_enstrophy_majorant hT hn hk he hc hd hE hder
    (fun t ht => enstrophy_step (he t ht) (hz t ht) hn hk (h t ht))

/-- A fourth-order tangent also pays for fluctuations about k e. -/
theorem fourth_step {e d z ν k : ℝ} (he : 0 < e) (hz : 0 ≤ z)
    (hn : 0 < ν) (hk : 0 < k)
    (h : e*d ≤ 2*ν*(z^3*(k*e-z))) :
    (3*(k*e)+z^4/(k*e)^3)/4 ≤ k*e + (-d/e^2)/(2*ν*k^3) := by
  have ht : 0 ≤ (z-k*e)^2*(3*z^2+2*z*(k*e)+(k*e)^2) := by positivity
  field_simp
  linarith only [h, mul_nonneg hn.le ht]

/-- Integrated fourth-order majorant. Weighted AM–GM bounds z by the
integrand. Keeping the fourth power controls bursts with z much larger
than k e. No smallness assumption enters either budget. -/
theorem weighted_fourth_budget {e d E z : ℝ → ℝ} {T ν k L : ℝ}
    (hT : 0 ≤ T) (hn : 0 < ν) (hk : 0 < k)
    (he : ∀ t ∈ Icc 0 T, 0 < e t)
    (hz : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (hc : ContinuousOn z (Icc 0 T)) (hd : ContinuousOn d (Icc 0 T))
    (hE : ∀ t ∈ Icc 0 T, HasDerivAt E (-2*ν*(e t-L)) t)
    (hder : ∀ t ∈ Icc 0 T, HasDerivAt e (d t) t)
    (h : ∀ t ∈ Icc 0 T, e t*d t ≤ 2*ν*((z t)^3*(k*e t-z t))) :
    (∫ t in (0:ℝ)..T, (3*(k*e t)+(z t)^4/(k*e t)^3)/4) ≤ k/(2*ν)*(E 0-E T) + k*L*T +
      ((e T)⁻¹ - (e 0)⁻¹)/(2*ν*k^3) := by
  have ce : ContinuousOn e (Icc 0 T) :=
    fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have cq : ContinuousOn (fun t => k*e t) (Icc 0 T) := continuousOn_const.mul ce
  refine integrate_enstrophy_majorant hT hn hk he ?_ hd hE hder
    (fun t ht => fourth_step (he t ht) (hz t ht) hn hk (h t ht))
  exact ((continuousOn_const.mul cq).add ((hc.pow 4).div (cq.pow 3)
    (fun t ht => pow_ne_zero _ (mul_pos hk (he t ht)).ne'))).div_const _

/-- Optimal quartic envelope for enstrophy production. Here z = √G,
b is enstrophy, C bounds positive stretching divided by G^(3/2),
and m can include the interpolation loss in viscous dissipation. -/
theorem stretching_envelope {b d z C m : ℝ} (hb : 0 < b) (hm : 0 < m)
    (h : b*d ≤ 2*z^3*(C*b-m*z)) :
    2*d/b^3 ≤ 27*C^4/(64*m^3) := by
  have hq : 0 ≤ (4*m*z-3*C*b)^2 * ((4*m*z+C*b)^2 + 2*(C*b)^2) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ hb
  linarith only [hq, mul_le_mul_of_nonneg_left h (show 0 ≤ 128*m^3 by positivity)]

/-- The scalar envelope is attained at the optimizing frequency ratio. -/
theorem stretching_envelope_attained {b C m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    let z := 3*C*b/(4*m)
    2*(2*z^3*(C*b-m*z)/b)/b^3 = 27*C^4/(64*m^3) := by
  dsimp
  field_simp ; ring

/-- A finite interval with positive enstrophy and continuous rates.
The drop in reciprocal squared enstrophy requires cumulative stretching,
even if production changes sign along the trajectory. -/
theorem reciprocal_enstrophy_drop {b d z C m : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hb : ∀ t ∈ Icc 0 T, 0 < b t) (hm : ∀ t ∈ Icc 0 T, 0 < m t)
    (hd : ContinuousOn d (Icc 0 T)) (hc : ContinuousOn C (Icc 0 T))
    (hm' : ContinuousOn m (Icc 0 T))
    (hder : ∀ t ∈ Icc 0 T, HasDerivAt b (d t) t)
    (h : ∀ t ∈ Icc 0 T, b t*d t ≤ 2*(z t)^3*(C t*b t-m t*z t)) :
    1/(b 0)^2 - 1/(b T)^2 ≤ ∫ t in (0:ℝ)..T, 27*(C t)^4/(64*(m t)^3) := by
  let F := fun t => -1/(b t)^2
  let g := fun t => 2*d t/(b t)^3
  have cb : ContinuousOn b (Icc 0 T) :=
    fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc 0 T) :=
    (continuousOn_const.mul hd).div (cb.pow 3) (fun t ht => pow_ne_zero _ (hb t ht).ne')
  have cr : ContinuousOn (fun t => 27*(C t)^4/(64*(m t)^3)) (Icc 0 T) :=
    (continuousOn_const.mul (hc.pow 4)).div (continuousOn_const.mul (hm'.pow 3))
      (fun t ht => by have := hm t ht; positivity)
  rw [← uIcc_of_le hT] at cg cr
  have hf : ∀ t ∈ uIcc 0 T, HasDerivAt F (g t) t := by
    rw [uIcc_of_le hT]
    intro t ht
    have hp := hb t ht
    have hh := ((hasDerivAt_const t (-1:ℝ)).div ((hder t ht).pow 2) (pow_ne_zero 2 hp.ne'))
    convert hh using 1
    dsimp [g]
    field_simp; ring
  have hg : IntervalIntegrable g volume 0 T := cg.intervalIntegrable
  have hi := intervalIntegral.integral_mono_on hT hg cr.intervalIntegrable
    (fun t ht => stretching_envelope (hb t ht) (hm t ht) (h t ht))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf hg] at hi
  exact le_trans (le_of_eq (by dsimp [F]; ring)) hi

/-- An energy-enstrophy restart test. A positive initial surplus bounds
all later enstrophies on the smooth positive interval. The coefficient L
can be chosen from the scalar stretching envelope. -/
theorem energy_enstrophy_restart {E b d : ℝ → ℝ} {ν L T : ℝ}
    (hT : 0 ≤ T) (hn : 0 < ν) (hL : 0 ≤ L) (he : 0 ≤ E T)
    (hb : ∀ t ∈ Icc 0 T, 0 < b t)
    (he' : ∀ t ∈ Icc 0 T, HasDerivAt E (-2*ν*b t) t)
    (hb' : ∀ t ∈ Icc 0 T, HasDerivAt b (d t) t)
    (hg : ∀ t ∈ Icc 0 T, d t ≤ L*(b t)^3)
    (hs : L*E 0 < 2*ν/b 0) :
    b T ≤ 2*ν / (2*ν/b 0 - L*E 0) := by
  let F := fun t => 2*ν/b t - L*E t
  let f := fun t => -(2*ν*d t)/(b t)^2 - L*(-2*ν*b t)
  have hf : ∀ t ∈ Icc 0 T, HasDerivAt F (f t) t := by
    intro t ht
    have hh := ((hasDerivAt_const t (2*ν)).div (hb' t ht) (hb t ht).ne').sub
      ((he' t ht).const_mul L)
    convert hh using 1
    dsimp [f]
    ring
  have hm : MonotoneOn F (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have hmem : t ∈ Icc 0 T := interior_subset ht
    rw [(hf t hmem).deriv]
    have hp := hb t hmem
    have hpos := mul_nonneg (show 0 ≤ 2*ν/(b t)^2 by positivity)
      (sub_nonneg.mpr (hg t hmem))
    exact hpos.trans (le_of_eq (by dsimp [f]; field_simp; ring))
  have hh := hm (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  change 2*ν/b 0 - L*E 0 ≤ 2*ν/b T - L*E T at hh
  have hi := hh.trans (sub_le_self _ (mul_nonneg hL he))
  rw [le_div_iff₀ (sub_pos.mpr hs), mul_comm]
  exact (le_div_iff₀ (hb T (right_mem_Icc.mpr hT))).mp hi

/-!
## Sharp Two-Sided Spectral Energy & Dissipation Envelopes and Exact Eigenmode Attainment

Upgrades `dissipation_integral_le_forward` (`∫_{(0,T]} ⟨A u, u⟩ ≤ ‖u 0‖² / (2ν)`) to
exact two-sided Poincaré / Galerkin-cutoff sandwiches (`L ≤ X ≤ U`) with explicit
eigenmode attainment on both finite horizons `[0, T]` and the `T → ∞` limit, plus the
sharp global maximum of `cubic_tangent`.
-/

/-- Helper: right-derivative weighted-energy integral identity for `t ↦ ‖u t‖² exp(2 ν c t)`. -/
private lemma weighted_energy_integral_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν c : ℝ) (A B : E → E) (u u' : ℝ → E)
    (hu : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (u' t) (Set.Ici (0 : ℝ)) t)
    (hode : ∀ t : ℝ, 0 ≤ t → u' t = -(ν • A (u t)) + B (u t))
    (hB : ∀ t : ℝ, 0 ≤ t → inner ℝ (B (u t)) (u t) = 0)
    (hcont : ContinuousOn (fun t : ℝ => (inner ℝ (A (u t)) (u t) : ℝ)) (Set.Ici (0 : ℝ)))
    {T : ℝ} (hT : 0 ≤ T) :
    ‖u T‖ ^ 2 * Real.exp (2 * ν * c * T) - ‖u 0‖ ^ 2 =
      ∫ t in (0 : ℝ)..T,
        2 * ν * (c * ‖u t‖ ^ 2 - (inner ℝ (A (u t)) (u t) : ℝ)) *
          Real.exp (2 * ν * c * t) := by
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) T,
      HasDerivWithinAt (fun s => ‖u s‖ ^ 2 * Real.exp (2 * ν * c * s))
        (2 * ν * (c * ‖u x‖ ^ 2 - (inner ℝ (A (u x)) (u x) : ℝ)) *
          Real.exp (2 * ν * c * x)) (Set.Ioi x) x := by
    intro x hx
    have hd : HasDerivWithinAt u (u' x) (Set.Ioi x) x :=
      (hu x hx.1.le).mono (fun y hy => le_trans hx.1.le (le_of_lt hy))
    have hnorm : HasDerivWithinAt (fun s => ‖u s‖ ^ 2)
        (-(2 * ν) * (inner ℝ (A (u x)) (u x) : ℝ)) (Set.Ioi x) x := by
      have h := hd.inner ℝ hd
      have hrw : (fun s => ‖u s‖ ^ 2) = (fun s => (inner ℝ (u s) (u s) : ℝ)) := by
        funext s; rw [real_inner_self_eq_norm_sq]
      have heq : (inner ℝ (u x) (u' x) : ℝ) + inner ℝ (u' x) (u x) =
          -(2 * ν) * inner ℝ (A (u x)) (u x) := by
        rw [real_inner_comm (u' x) (u x), hode x hx.1.le, inner_add_left, inner_neg_left,
          inner_smul_left, hB x hx.1.le]
        simp only [conj_trivial, add_zero]
        ring
      rw [hrw, ← heq]
      exact h
    have hexp : HasDerivWithinAt (fun s => Real.exp (2 * ν * c * s))
        (Real.exp (2 * ν * c * x) * (2 * ν * c)) (Set.Ioi x) x := by
      have hlin : HasDerivAt (fun s : ℝ => 2 * ν * c * s) (2 * ν * c) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * ν * c)
      exact (hlin.exp).hasDerivWithinAt
    convert hnorm.mul hexp using 1
    ring
  have hcont_norm : ContinuousOn (fun s => ‖u s‖ ^ 2) (Set.Icc (0 : ℝ) T) := fun s hs =>
    ((((hu s hs.1).continuousWithinAt).mono Set.Icc_subset_Ici_self).norm).pow 2
  have hcont_exp : ContinuousOn (fun s => Real.exp (2 * ν * c * s)) (Set.Icc (0 : ℝ) T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hcontOn : ContinuousOn (fun s => ‖u s‖ ^ 2 * Real.exp (2 * ν * c * s))
      (Set.Icc (0 : ℝ) T) := hcont_norm.mul hcont_exp
  have hint : IntervalIntegrable
      (fun t => 2 * ν * (c * ‖u t‖ ^ 2 - (inner ℝ (A (u t)) (u t) : ℝ)) *
        Real.exp (2 * ν * c * t)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    exact ((continuousOn_const.mul ((continuousOn_const.mul hcont_norm).sub
      (hcont.mono Set.Icc_subset_Ici_self)))).mul hcont_exp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hcontOn hderiv hint
  simp only [mul_zero, Real.exp_zero, mul_one] at hftc
  exact hftc.symm

/-- **Sharp two-sided Poincaré / spectral-ceiling energy decay envelope**:
if `lam * ‖u t‖² ≤ ⟨A (u t), u t⟩ ≤ Lam * ‖u t‖²` along a forward solution (`ν > 0`), then
for every `T ≥ 0`,
`‖u 0‖² exp(-2 ν Lam T) ≤ ‖u T‖² ≤ ‖u 0‖² exp(-2 ν lam T)`. -/
theorem energy_two_sided_of_spectral_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν lam Lam : ℝ} (hν : 0 < ν) (A B : E → E) (u u' : ℝ → E)
    (hu : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (u' t) (Set.Ici (0 : ℝ)) t)
    (hode : ∀ t : ℝ, 0 ≤ t → u' t = -(ν • A (u t)) + B (u t))
    (hB : ∀ t : ℝ, 0 ≤ t → inner ℝ (B (u t)) (u t) = 0)
    (hcont : ContinuousOn (fun t : ℝ => (inner ℝ (A (u t)) (u t) : ℝ)) (Set.Ici (0 : ℝ)))
    (hspec : ∀ t : ℝ, 0 ≤ t →
      lam * ‖u t‖ ^ 2 ≤ (inner ℝ (A (u t)) (u t) : ℝ) ∧
        (inner ℝ (A (u t)) (u t) : ℝ) ≤ Lam * ‖u t‖ ^ 2)
    {T : ℝ} (hT : 0 ≤ T) :
    ‖u 0‖ ^ 2 * Real.exp (-(2 * ν * Lam * T)) ≤ ‖u T‖ ^ 2 ∧
      ‖u T‖ ^ 2 ≤ ‖u 0‖ ^ 2 * Real.exp (-(2 * ν * lam * T)) := by
  constructor
  · have hid := weighted_energy_integral_identity ν Lam A B u u' hu hode hB hcont hT
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T,
        2 * ν * (Lam * ‖u t‖ ^ 2 - (inner ℝ (A (u t)) (u t) : ℝ)) *
          Real.exp (2 * ν * Lam * t) := by
      refine intervalIntegral.integral_nonneg hT fun t ht => ?_
      have hhi := (hspec t ht.1).2
      have hdiff : 0 ≤ Lam * ‖u t‖ ^ 2 - (inner ℝ (A (u t)) (u t) : ℝ) := by linarith
      exact mul_nonneg (mul_nonneg (by positivity) hdiff) (Real.exp_pos _).le
    have hle : ‖u 0‖ ^ 2 ≤ ‖u T‖ ^ 2 * Real.exp (2 * ν * Lam * T) := by linarith
    calc ‖u 0‖ ^ 2 * Real.exp (-(2 * ν * Lam * T))
        ≤ (‖u T‖ ^ 2 * Real.exp (2 * ν * Lam * T)) * Real.exp (-(2 * ν * Lam * T)) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = ‖u T‖ ^ 2 := by rw [mul_assoc, ← Real.exp_add]; simp
  · have hid := weighted_energy_integral_identity ν lam A B u u' hu hode hB hcont hT
    have hnp : ∫ t in (0 : ℝ)..T,
        2 * ν * (lam * ‖u t‖ ^ 2 - (inner ℝ (A (u t)) (u t) : ℝ)) *
          Real.exp (2 * ν * lam * t) ≤ 0 := by
      have hpos : 0 ≤ ∫ t in (0 : ℝ)..T,
          -(2 * ν * (lam * ‖u t‖ ^ 2 - (inner ℝ (A (u t)) (u t) : ℝ)) *
            Real.exp (2 * ν * lam * t)) := by
        refine intervalIntegral.integral_nonneg hT fun t ht => ?_
        have hlo := (hspec t ht.1).1
        have hdiff : 0 ≤ (inner ℝ (A (u t)) (u t) : ℝ) - lam * ‖u t‖ ^ 2 := by linarith
        have hmul : 0 ≤ 2 * ν * ((inner ℝ (A (u t)) (u t) : ℝ) - lam * ‖u t‖ ^ 2) *
            Real.exp (2 * ν * lam * t) :=
          mul_nonneg (mul_nonneg (by positivity) hdiff) (Real.exp_pos _).le
        linarith
      rw [intervalIntegral.integral_neg] at hpos
      linarith
    have hle : ‖u T‖ ^ 2 * Real.exp (2 * ν * lam * T) ≤ ‖u 0‖ ^ 2 := by linarith
    calc ‖u T‖ ^ 2
        = (‖u T‖ ^ 2 * Real.exp (2 * ν * lam * T)) * Real.exp (-(2 * ν * lam * T)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ ‖u 0‖ ^ 2 * Real.exp (-(2 * ν * lam * T)) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- **Sharp two-sided dissipation-integral sandwich**:
strictly upgrades `dissipation_integral_le_forward` (`≤ ‖u 0‖² / (2ν)`) to both a sharp
lower bound and a strictly sharper finite-time upper bound under two-sided spectral bounds
`lam * ‖u t‖² ≤ ⟨A (u t), u t⟩ ≤ Lam * ‖u t‖²`:
`(‖u 0‖² / (2ν)) (1 - exp(-2 ν lam T)) ≤ ∫_{(0,T]} ⟨A u, u⟩ ≤ (‖u 0‖² / (2ν)) (1 - exp(-2 ν Lam T))`. -/
theorem dissipation_integral_two_sided_of_spectral_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν lam Lam : ℝ} (hν : 0 < ν) (A B : E → E) (u u' : ℝ → E)
    (hu : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (u' t) (Set.Ici (0 : ℝ)) t)
    (hode : ∀ t : ℝ, 0 ≤ t → u' t = -(ν • A (u t)) + B (u t))
    (hB : ∀ t : ℝ, 0 ≤ t → inner ℝ (B (u t)) (u t) = 0)
    (hcont : ContinuousOn (fun t : ℝ => (inner ℝ (A (u t)) (u t) : ℝ)) (Set.Ici (0 : ℝ)))
    (hspec : ∀ t : ℝ, 0 ≤ t →
      lam * ‖u t‖ ^ 2 ≤ (inner ℝ (A (u t)) (u t) : ℝ) ∧
        (inner ℝ (A (u t)) (u t) : ℝ) ≤ Lam * ‖u t‖ ^ 2)
    {T : ℝ} (hT : 0 ≤ T) :
    ‖u 0‖ ^ 2 / (2 * ν) * (1 - Real.exp (-(2 * ν * lam * T))) ≤
        (∫ t in Set.Ioc (0 : ℝ) T, (inner ℝ (A (u t)) (u t) : ℝ)) ∧
      (∫ t in Set.Ioc (0 : ℝ) T, (inner ℝ (A (u t)) (u t) : ℝ)) ≤
        ‖u 0‖ ^ 2 / (2 * ν) * (1 - Real.exp (-(2 * ν * Lam * T))) := by
  have hid := energy_dissipation_identity_forward ν A B u u' hu hode hB hcont hT
  rw [intervalIntegral.integral_of_le hT] at hid
  obtain ⟨hElo, hEhi⟩ := energy_two_sided_of_spectral_bounds hν A B u u' hu hode hB hcont hspec hT
  have h2ν : (0 : ℝ) < 2 * ν := by positivity
  constructor
  · rw [show ‖u 0‖ ^ 2 / (2 * ν) * (1 - Real.exp (-(2 * ν * lam * T))) =
        (‖u 0‖ ^ 2 - ‖u 0‖ ^ 2 * Real.exp (-(2 * ν * lam * T))) / (2 * ν) by ring]
    rw [div_le_iff₀ h2ν]
    nlinarith
  · rw [show ‖u 0‖ ^ 2 / (2 * ν) * (1 - Real.exp (-(2 * ν * Lam * T))) =
        (‖u 0‖ ^ 2 - ‖u 0‖ ^ 2 * Real.exp (-(2 * ν * Lam * T))) / (2 * ν) by ring]
    rw [le_div_iff₀ h2ν]
    nlinarith

/-- **Exact eigenmode attainment witness for energy decay, dissipation integral, and the
`T → ∞` supremum `‖u 0‖² / (2ν)`**:
on `E = ℝ` with `A x = lam * x`, `B x = 0`, and `u t = u₀ * exp(-ν lam t)` (`ν > 0, lam > 0`),
BOTH endpoints of `energy_two_sided_of_spectral_bounds` and
`dissipation_integral_two_sided_of_spectral_bounds` are attained with exact equality for every
`T ≥ 0`, and `∫_{(0,T]} ⟨A u, u⟩ → ‖u 0‖² / (2ν)` as `T → ∞`. -/
theorem eigenmode_attains_energy_and_dissipation {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (u₀ : ℝ) :
    let A : ℝ → ℝ := fun x => lam * x
    let u : ℝ → ℝ := fun t => u₀ * Real.exp (-(ν * lam * t))
    (∀ T : ℝ, 0 ≤ T →
      ‖u T‖ ^ 2 = ‖u 0‖ ^ 2 * Real.exp (-(2 * ν * lam * T)) ∧
      (∫ t in Set.Ioc (0 : ℝ) T, (inner ℝ (A (u t)) (u t) : ℝ)) =
        ‖u 0‖ ^ 2 / (2 * ν) * (1 - Real.exp (-(2 * ν * lam * T)))) ∧
    Filter.Tendsto (fun T : ℝ => ∫ t in Set.Ioc (0 : ℝ) T, (inner ℝ (A (u t)) (u t) : ℝ))
      Filter.atTop (nhds (‖u 0‖ ^ 2 / (2 * ν))) := by
  intro A u
  let B : ℝ → ℝ := fun _ => 0
  let u' : ℝ → ℝ := fun t => -(ν * lam) * u t
  have hu : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (u' t) (Set.Ici (0 : ℝ)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => -(ν * lam * s)) (-(ν * lam)) t := by
      have := (hasDerivAt_id t).const_mul (-(ν * lam))
      convert this using 1
      · funext s; simp only [id]; ring
      · ring
    have hexp := (hlin.exp).const_mul u₀
    convert hexp.hasDerivWithinAt using 1
    dsimp [u', u]; ring
  have hode : ∀ t : ℝ, 0 ≤ t → u' t = -(ν • A (u t)) + B (u t) := by
    intro t _; simp [u', A, B]; ring
  have hB : ∀ t : ℝ, 0 ≤ t → inner ℝ (B (u t)) (u t) = 0 := by intro t _; simp [B]
  have hcont : ContinuousOn (fun t : ℝ => (inner ℝ (A (u t)) (u t) : ℝ)) (Set.Ici (0 : ℝ)) := by
    have hcu : Continuous u :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
    have hprod : Continuous (fun t : ℝ => lam * u t * u t) :=
      ((continuous_const (y := lam)).mul hcu).mul hcu
    exact hprod.continuousOn.congr fun t _ => by simp [A, mul_comm]
  have hspec : ∀ t : ℝ, 0 ≤ t →
      lam * ‖u t‖ ^ 2 ≤ (inner ℝ (A (u t)) (u t) : ℝ) ∧
        (inner ℝ (A (u t)) (u t) : ℝ) ≤ lam * ‖u t‖ ^ 2 := by
    intro t _
    have heq : (inner ℝ (A (u t)) (u t) : ℝ) = lam * ‖u t‖ ^ 2 := by
      simp [A, Real.norm_eq_abs, sq_abs]
      ring
    exact ⟨heq.ge, heq.le⟩
  have hpoint : ∀ T : ℝ, 0 ≤ T →
      ‖u T‖ ^ 2 = ‖u 0‖ ^ 2 * Real.exp (-(2 * ν * lam * T)) ∧
      (∫ t in Set.Ioc (0 : ℝ) T, (inner ℝ (A (u t)) (u t) : ℝ)) =
        ‖u 0‖ ^ 2 / (2 * ν) * (1 - Real.exp (-(2 * ν * lam * T))) := by
    intro T hT
    obtain ⟨hElo, hEhi⟩ := energy_two_sided_of_spectral_bounds hν A B u u' hu hode hB hcont hspec hT
    obtain ⟨hDlo, hDhi⟩ :=
      dissipation_integral_two_sided_of_spectral_bounds hν A B u u' hu hode hB hcont hspec hT
    exact ⟨le_antisymm hEhi hElo, le_antisymm hDhi hDlo⟩
  refine ⟨hpoint, ?_⟩
  have hexp0 : Filter.Tendsto (fun T : ℝ => Real.exp (-(2 * ν * lam * T)))
      Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun T : ℝ => (2 * ν * lam) * T) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id
    exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hmul)
  have hlim : Filter.Tendsto
      (fun T : ℝ => ‖u 0‖ ^ 2 / (2 * ν) * (1 - Real.exp (-(2 * ν * lam * T))))
      Filter.atTop (nhds (‖u 0‖ ^ 2 / (2 * ν))) := by
    have h1 := (tendsto_const_nhds (x := ‖u 0‖ ^ 2 / (2 * ν))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0)
    simpa using h1
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
  exact (hpoint T hT).2.symm

/-- **Sharp two-sided global envelope for `cubic_tangent`'s kernel `z³ (q - z)` on `[0, q]`**:
`0 ≤ z³ (q - z) ≤ (27 / 256) q⁴`, with lower attainment at `z = 0, q` and unique global
maximum attainment at `z = (3 / 4) q`. -/
theorem cubic_tangent_sharp_maximum {q : ℝ} (hq : 0 ≤ q) :
    (∀ z : ℝ, 0 ≤ z → z ≤ q → 0 ≤ z ^ 3 * (q - z) ∧ z ^ 3 * (q - z) ≤ (27 / 256 : ℝ) * q ^ 4) ∧
    ((3 / 4 * q) ^ 3 * (q - 3 / 4 * q) = (27 / 256 : ℝ) * q ^ 4) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ q → z ^ 3 * (q - z) = (27 / 256 : ℝ) * q ^ 4 → z = 3 / 4 * q) := by
  have hid : ∀ z : ℝ, (27 / 256 : ℝ) * q ^ 4 - z ^ 3 * (q - z) =
      (z - 3 / 4 * q) ^ 2 * ((z + 1 / 4 * q) ^ 2 + 1 / 8 * q ^ 2) := by
    intro z; ring
  refine ⟨?_, by ring, ?_⟩
  · intro z hz0 hzq
    refine ⟨mul_nonneg (pow_nonneg hz0 3) (by linarith), ?_⟩
    have hnn : 0 ≤ (z - 3 / 4 * q) ^ 2 * ((z + 1 / 4 * q) ^ 2 + 1 / 8 * q ^ 2) := by positivity
    linarith [hid z]
  · intro z hz0 hzq heq
    have hprod0 : (z - 3 / 4 * q) ^ 2 * ((z + 1 / 4 * q) ^ 2 + 1 / 8 * q ^ 2) = 0 := by
      linarith [hid z]
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · have : z - 3 / 4 * q = 0 := sq_eq_zero_iff.mp h1
      linarith
    · have hq0 : q = 0 := by
        have hsq : q ^ 2 = 0 := by nlinarith [sq_nonneg (z + 1 / 4 * q)]
        exact sq_eq_zero_iff.mp hsq
      subst hq0; linarith

end Navier.Analysis.EnergyDissipation
