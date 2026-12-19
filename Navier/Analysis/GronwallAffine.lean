import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Lattice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The affine, time-dependent Grönwall step

`Navier/Analysis/BKMLogBootstrap.lean` reduces
`sliceSeminorm_locallyBounded` (Majda–Bertozzi §3.2.3) to a **weighted energy
inequality** of the shape

  `E'(t) ≤ a(t)·E(t) + b(t)`,

where `E(t) = ‖x^α D^β u(t)‖²_{L²}` is a polynomially weighted energy, `a` is
the commutator/Calderón–Zygmund rate and `b` collects the unweighted forcing.
The step that turns that differential inequality into a **single local bound**
is the affine, time-dependent Grönwall inequality proved here.

Mathlib supplies only the *constant-rate* `gronwallBound`
(`Mathlib/Analysis/ODE/Gronwall.lean`), and
`Navier.Analysis.BealeKatoMajda.gronwall_log_apriori` supplies only the
*purely multiplicative* time-dependent rate `Y' ≤ g·Y` (and requires `Y > 0`).
Neither covers `Y' ≤ a·Y + b`, which is what a weighted energy identity
produces: the commutator term is proportional to the weighted energy, but the
pressure/forcing term is not, so it appears additively.

Everything in this file is kernel-clean (`#print axioms` shows only `propext`,
`Classical.choice`, `Quot.sound`).

## Contents

* `gronwall_affine_signed` — the exact integrating-factor convolution; the
  growth and forcing rates may have either sign. This retains viscous damping.
* `gronwall_affine_apriori` — `Y' ≤ a·Y + b` on `(0,T)` with `a, b ≥ 0`
  continuous gives `Y t ≤ (Y 0 + ∫₀ᵗ b)·exp(∫₀ᵗ a)` on `[0,T]`.
* `exists_bound_of_affine_gronwall` — the local-boundedness shape the
  seminorm-propagation residual actually consumes: one constant `M` bounding
  `Y` on the whole window.
-/

namespace Navier.Analysis.GronwallAffine

open MeasureTheory intervalIntegral Set Filter
open scoped Topology

/-- Signed, time-dependent Grönwall with the full forcing convolution.
No positivity of the trajectory or its two coefficients is required. -/
theorem gronwall_affine_signed
    {Y Y' a b : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hac : ContinuousOn a (Set.Icc 0 T)) (hbc : ContinuousOn b (Set.Icc 0 T))
    (hYc : ContinuousOn Y (Set.Icc 0 T))
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ a t * Y t + b t) :
    ∀ t ∈ Set.Icc 0 T,
      Y t ≤ (Y 0 + ∫ s in (0:ℝ)..t, b s * Real.exp (-(∫ v in (0:ℝ)..s, a v))) *
        Real.exp (∫ s in (0:ℝ)..t, a s) := by
  have huIcc : Set.uIcc (0:ℝ) T = Set.Icc 0 T := Set.uIcc_of_le hT
  have haint : IntegrableOn a (Set.Icc 0 T) volume := hac.integrableOn_compact isCompact_Icc
  set P : ℝ → ℝ := fun u => ∫ s in (0:ℝ)..u, a s with hP
  have hPcont : ContinuousOn P (Set.Icc 0 T) := by
    have := continuousOn_primitive_interval (a := 0) (b := T) (f := a) (μ := volume)
      (by rw [huIcc]; exact haint)
    rwa [huIcc] at this
  -- The damped forcing `b·e^{−P}`.
  set F : ℝ → ℝ := fun s => b s * Real.exp (-(P s)) with hF
  have hFcont : ContinuousOn F (Set.Icc 0 T) :=
    hbc.mul ((hPcont.neg).rexp)
  have hFint : IntegrableOn F (Set.Icc 0 T) volume := hFcont.integrableOn_compact isCompact_Icc
  set Q : ℝ → ℝ := fun u => ∫ s in (0:ℝ)..u, F s with hQ
  have hQcont : ContinuousOn Q (Set.Icc 0 T) := by
    have := continuousOn_primitive_interval (a := 0) (b := T) (f := F) (μ := volume)
      (by rw [huIcc]; exact hFint)
    rwa [huIcc] at this
  set W : ℝ → ℝ := fun t => Y t * Real.exp (-(P t)) - Q t with hW
  have hWc : ContinuousOn W (Set.Icc 0 T) := (hYc.mul (hPcont.neg).rexp).sub hQcont
  -- Derivative of `W` on the interior.
  have hWderiv : ∀ x ∈ Set.Ioo 0 T,
      HasDerivAt W ((Y' x - a x * Y x - b x) * Real.exp (-(P x))) x := by
    intro x hx
    have hx0 : (0:ℝ) ≤ x := le_of_lt hx.1
    have haatx : ContinuousAt a x := hac.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have haint0x : IntervalIntegrable a volume 0 x := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hx0]
      exact hac.mono (Set.Icc_subset_Icc le_rfl (le_of_lt hx.2))
    have hasmaf : StronglyMeasurableAtFilter a (nhds x) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hac.mono Set.Ioo_subset_Icc_self) x hx
    have hPd : HasDerivAt P (a x) x := integral_hasDerivAt_right haint0x hasmaf haatx
    have hEd : HasDerivAt (fun t => Real.exp (-(P t))) (-(a x) * Real.exp (-(P x))) x := by
      have hneg : HasDerivAt (fun t => -(P t)) (-(a x)) x := hPd.neg
      have h2 := hneg.exp
      have hr : Real.exp (-(P x)) * -(a x) = -(a x) * Real.exp (-(P x)) := by ring
      rwa [hr] at h2
    have hFatx : ContinuousAt F x := hFcont.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hFint0x : IntervalIntegrable F volume 0 x := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hx0]
      exact hFcont.mono (Set.Icc_subset_Icc le_rfl (le_of_lt hx.2))
    have hFsmaf : StronglyMeasurableAtFilter F (nhds x) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hFcont.mono Set.Ioo_subset_Icc_self) x hx
    have hQd : HasDerivAt Q (b x * Real.exp (-(P x))) x := by
      have h := integral_hasDerivAt_right hFint0x hFsmaf hFatx
      simpa [hF] using h
    have hprod : HasDerivAt (fun t => Y t * Real.exp (-(P t)))
        (Y' x * Real.exp (-(P x)) + Y x * (-(a x) * Real.exp (-(P x)))) x :=
      (hYderiv x hx).mul hEd
    have hsub := hprod.sub hQd
    have heq : Y' x * Real.exp (-(P x)) + Y x * (-(a x) * Real.exp (-(P x)))
        - b x * Real.exp (-(P x)) = (Y' x - a x * Y x - b x) * Real.exp (-(P x)) := by ring
    rw [heq] at hsub
    rw [hW]
    exact hsub
  have hWanti : AntitoneOn W (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hWc
    · rw [interior_Icc]; intro x hx
      exact (hWderiv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro x hx
      rw [(hWderiv x hx).deriv]
      have hxIcc : x ∈ Set.Icc 0 T := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have hle : Y' x - a x * Y x - b x ≤ 0 := by linarith [hbound x hx]
      exact mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le
  intro t ht
  have h0mem : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hWle : W t ≤ W 0 := hWanti h0mem ht ht.1
  have hP0 : P 0 = 0 := by simp [hP]
  have hQ0 : Q 0 = 0 := by simp [hQ]
  have hW0 : W 0 = Y 0 := by simp [hW, hP0, hQ0]
  rw [hW0] at hWle
  have hkey : Y t * Real.exp (-(P t)) ≤ Y 0 + Q t := by
    change Y t * Real.exp (-(P t)) - Q t ≤ Y 0 at hWle
    linarith
  have hmul : Y t = (Y t * Real.exp (-(P t))) * Real.exp (P t) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  calc
    Y t = (Y t * Real.exp (-(P t))) * Real.exp (P t) := hmul
    _ ≤ (Y 0 + Q t) * Real.exp (P t) :=
      mul_le_mul_of_nonneg_right hkey (Real.exp_pos _).le
    _ = _ := by rfl

/-- The kernel is exact for the equality ODE. In particular signed damping
retains the time of each forcing contribution rather than applying one
worst-case multiplier to the full forcing history. -/
theorem gronwall_affine_signed_eq
    {Y Y' a b : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hac : ContinuousOn a (Set.Icc 0 T)) (hbc : ContinuousOn b (Set.Icc 0 T))
    (hYc : ContinuousOn Y (Set.Icc 0 T))
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (heq : ∀ t ∈ Set.Ioo 0 T, Y' t = a t * Y t + b t) :
    ∀ t ∈ Set.Icc 0 T,
      Y t = (Y 0 + ∫ s in (0:ℝ)..t, b s * Real.exp (-(∫ v in (0:ℝ)..s, a v))) *
        Real.exp (∫ s in (0:ℝ)..t, a s) := by
  intro t ht
  apply le_antisymm (gronwall_affine_signed hT hac hbc hYc hYderiv
    (fun x hx => (heq x hx).le) t ht)
  have hneg : ∀ x ∈ Set.Ioo 0 T, -(Y' x) ≤ a x * (-(Y x)) + (-(b x)) := by
    intro x hx
    rw [heq x hx]
    ring_nf
    exact le_rfl
  have h := gronwall_affine_signed hT hac hbc.neg hYc.neg
    (fun x hx => (hYderiv x hx).neg) hneg t ht
  simp only [Pi.neg_apply, neg_mul, intervalIntegral.integral_neg] at h
  rw [← neg_add, neg_mul] at h
  exact neg_le_neg_iff.mp h

/-- Promote a squared-energy rate to a regularized norm rate without dividing
by a possibly zero error. The extra term is proportional to ε and only to
the *negative* part of the rate. -/
theorem regularized_norm_rate {Y : ℝ → ℝ} {Y' a b ε t : ℝ}
    (hY : 0 ≤ Y t) (hb : 0 ≤ b) (hε : 0 < ε)
    (hd : HasDerivAt Y Y' t)
    (he : Y' ≤ 2 * a * Y t + 2 * b * √(Y t)) :
    HasDerivAt (fun x => √(Y x + ε^2)) (Y' / (2 * √(Y t + ε^2))) t ∧
      Y' / (2 * √(Y t + ε^2)) ≤ a * √(Y t + ε^2) + b + max (-a) 0 * ε := by
  have hj : 0 < Y t + ε^2 := by positivity
  let q := √(Y t + ε^2)
  have hq : 0 < q := Real.sqrt_pos.2 hj
  have hqs : q^2 = Y t + ε^2 := Real.sq_sqrt hj.le
  have hsmall : √(Y t) ≤ q := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have heps : ε ≤ q := by
    rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hr : HasDerivAt (fun x => √(Y x + ε^2)) (Y' / (2*q)) t := by
    exact (hd.add_const (ε^2)).sqrt hj.ne'
  refine ⟨hr, ?_⟩
  change Y' / (2*q) ≤ a*q + b + max (-a) 0 * ε
  apply (div_le_iff₀ (by positivity)).2
  have hf := mul_le_mul_of_nonneg_left hsmall hb
  have hm : -a * ε^2 ≤ max (-a) 0 * (ε*q) := calc
    _ ≤ max (-a) 0 * ε^2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [pow_two] using mul_le_mul_of_nonneg_left heps hε.le)
      (le_max_right _ _)
  have heq : a * Y t = a * q^2 - a * ε^2 := by rw [hqs]; ring
  rw [show 2 * a * Y t = 2 * (a * Y t) by ring, heq] at he
  nlinarith only [he, hf, hm]

/-- A differentiable squared error feeds the signed envelope on each
smooth restart segment, including times with zero unregularized error. -/
theorem regularized_error_envelope
    {Y Y' a b : ℝ → ℝ} {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε)
    (hac : ContinuousOn a (Set.Icc 0 T)) (hbc : ContinuousOn b (Set.Icc 0 T))
    (hYc : ContinuousOn Y (Set.Icc 0 T))
    (hYnonneg : ∀ t ∈ Set.Ioo 0 T, 0 ≤ Y t)
    (hbnonneg : ∀ t ∈ Set.Ioo 0 T, 0 ≤ b t)
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (he : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ 2*a t*Y t + 2*b t*√(Y t)) :
    ∀ t ∈ Set.Icc 0 T,
      √(Y t + ε^2) ≤ (√(Y 0 + ε^2) +
        ∫ s in (0:ℝ)..t, (b s + max (-(a s)) 0 * ε) *
          Real.exp (-(∫ v in (0:ℝ)..s, a v))) * Real.exp (∫ s in (0:ℝ)..t, a s) := by
  have hbc' : ContinuousOn (fun s => b s + max (-(a s)) 0 * ε) (Set.Icc 0 T) :=
    hbc.add ((hac.neg.sup continuousOn_const).mul continuousOn_const)
  exact gronwall_affine_signed hT hac hbc' ((hYc.add continuousOn_const).sqrt)
    (fun x hx => (regularized_norm_rate (hYnonneg x hx) (hbnonneg x hx) hε
      (hYderiv x hx) (he x hx)).1)
    (fun x hx => by simpa only [add_assoc] using
      (regularized_norm_rate (hYnonneg x hx) (hbnonneg x hx) hε
        (hYderiv x hx) (he x hx)).2)

/-- The genuine norm-error envelope obtained by taking the zero-regularizer
limit. No differentiability of the unregularized norm at a zero is assumed. -/
theorem sqrt_error_envelope
    {Y Y' a b : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hac : ContinuousOn a (Set.Icc 0 T)) (hbc : ContinuousOn b (Set.Icc 0 T))
    (hYc : ContinuousOn Y (Set.Icc 0 T))
    (hYnonneg : ∀ t ∈ Set.Ioo 0 T, 0 ≤ Y t)
    (hbnonneg : ∀ t ∈ Set.Ioo 0 T, 0 ≤ b t)
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (he : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ 2*a t*Y t + 2*b t*√(Y t)) :
    ∀ t ∈ Set.Icc 0 T,
      √(Y t) ≤ (√(Y 0) + ∫ s in (0:ℝ)..t, b s * Real.exp (-(∫ v in (0:ℝ)..s, a v))) *
        Real.exp (∫ s in (0:ℝ)..t, a s) := by
  intro t ht
  let P : ℝ → ℝ := fun u => ∫ s in (0:ℝ)..u, a s
  have haint : IntegrableOn a (Set.Icc 0 T) volume := hac.integrableOn_compact isCompact_Icc
  have hPcont : ContinuousOn P (Set.Icc 0 T) := by
    have := continuousOn_primitive_interval (a := 0) (b := T) (f := a) (μ := volume)
      (by rw [Set.uIcc_of_le hT]; exact haint)
    rwa [Set.uIcc_of_le hT] at this
  let B : ℝ → ℝ := fun s => b s * Real.exp (-(P s))
  let C : ℝ → ℝ := fun s => max (-(a s)) 0 * Real.exp (-(P s))
  have hB : IntervalIntegrable B volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht.1]
    exact (hbc.mul hPcont.neg.rexp).mono (Set.Icc_subset_Icc le_rfl ht.2)
  have hC : IntervalIntegrable C volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht.1]
    exact ((hac.neg.sup continuousOn_const).mul hPcont.neg.rexp).mono
      (Set.Icc_subset_Icc le_rfl ht.2)
  let R : ℝ → ℝ := fun ε => (√(Y 0 + ε^2) + ((∫ s in (0:ℝ)..t, B s) +
      (∫ s in (0:ℝ)..t, C s)*ε)) * Real.exp (P t)
  let L : ℝ → ℝ := fun ε => √(Y t + ε^2)
  have hLc : Continuous L := (continuous_const.add (continuous_id.pow 2)).sqrt
  have hRc : Continuous R := (((continuous_const.add (continuous_id.pow 2)).sqrt).add
    (continuous_const.add (continuous_const.mul continuous_id))).mul continuous_const
  have hlim : L 0 ≤ R 0 := by
    apply le_of_tendsto_of_tendsto
      (hLc.continuousAt.continuousWithinAt (s := Set.Ioi (0:ℝ)).tendsto)
      (hRc.continuousAt.continuousWithinAt (s := Set.Ioi (0:ℝ)).tendsto)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h := regularized_error_envelope hT (show 0 < ε from hε) hac hbc hYc
      hYnonneg hbnonneg hYderiv he t ht
    have hlin : (∫ s in (0:ℝ)..t, (b s + max (-(a s)) 0 * ε) *
          Real.exp (-(P s))) = (∫ s in (0:ℝ)..t, B s) + (∫ s in (0:ℝ)..t, C s) * ε := by
      calc
        _ = ∫ s in (0:ℝ)..t, B s + C s * ε := by
          apply intervalIntegral.integral_congr
          intro x _
          dsimp [B, C]
          ring
        _ = _ := by
          rw [intervalIntegral.integral_add hB (hC.mul_const ε), intervalIntegral.integral_mul_const]
    change L ε ≤ R ε
    dsimp only [R]
    rw [← hlin]
    exact h
  simpa [L, R, B, P] using hlim

/-- The old positive-rate interface, as a corollary of the signed estimate.
This preserves the existing BKM consumer and avoids a second proof of the
underlying integrating-factor comparison. -/
theorem gronwall_affine_apriori
    {Y Y' a b : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hac : ContinuousOn a (Set.Icc 0 T)) (hbc : ContinuousOn b (Set.Icc 0 T))
    (hanonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ a t)
    (hbnonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ b t)
    (hYc : ContinuousOn Y (Set.Icc 0 T))
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ a t * Y t + b t) :
    ∀ t ∈ Set.Icc 0 T, Y t ≤ (Y 0 + ∫ s in (0:ℝ)..t, b s) * Real.exp (∫ s in (0:ℝ)..t, a s) := by
  let P : ℝ → ℝ := fun u => ∫ s in (0:ℝ)..u, a s
  -- `P` is nonnegative on the window (the rate is nonnegative).
  have hPnonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ P t := by
    intro t ht
    have hint : IntervalIntegrable a volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ht.1]
      exact hac.mono (Set.Icc_subset_Icc le_rfl ht.2)
    exact intervalIntegral.integral_nonneg ht.1
      (fun s hs => hanonneg s ⟨hs.1, le_trans hs.2 ht.2⟩)
  intro t ht
  have hbint : IntervalIntegrable b volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht.1]
    exact hbc.mono (Set.Icc_subset_Icc le_rfl ht.2)
  have haint : IntegrableOn a (Set.Icc 0 T) volume := hac.integrableOn_compact isCompact_Icc
  have hPcont : ContinuousOn P (Set.Icc 0 T) := by
    have := continuousOn_primitive_interval (a := 0) (b := T) (f := a) (μ := volume)
      (by rw [Set.uIcc_of_le hT]; exact haint)
    rwa [Set.uIcc_of_le hT] at this
  have hFint : IntervalIntegrable (fun s => b s * Real.exp (-(P s))) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht.1]
    exact (hbc.mul hPcont.neg.rexp).mono (Set.Icc_subset_Icc le_rfl ht.2)
  have hQle : (∫ s in (0:ℝ)..t, b s * Real.exp (-(P s))) ≤ ∫ s in (0:ℝ)..t, b s := by
    refine intervalIntegral.integral_mono_on ht.1 hFint hbint ?_
    intro s hs
    have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    calc
      _ ≤ b s * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by simpa using hPnonneg s hsIcc)) (hbnonneg s hsIcc)
      _ = _ := mul_one _
  exact (gronwall_affine_signed hT hac hbc hYc hYderiv hbound t ht).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right hQle _) (Real.exp_pos _).le)

/-- **The local-boundedness shape.**  The consumer in
`sliceSeminorm_locallyBounded` does not need the sharp Grönwall constant, only
*one* bound valid on the whole window.  This packages
`gronwall_affine_apriori` into that shape. -/
theorem exists_bound_of_affine_gronwall
    {Y Y' a b : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hac : ContinuousOn a (Set.Icc 0 T)) (hbc : ContinuousOn b (Set.Icc 0 T))
    (hanonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ a t)
    (hbnonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ b t)
    (hYc : ContinuousOn Y (Set.Icc 0 T))
    (hYderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (Y' t) t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, Y' t ≤ a t * Y t + b t) :
    ∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, Y t ≤ M := by
  have hcont : ContinuousOn
      (fun t => (Y 0 + ∫ s in (0:ℝ)..t, b s) * Real.exp (∫ s in (0:ℝ)..t, a s))
      (Set.Icc 0 T) := by
    have huIcc : Set.uIcc (0:ℝ) T = Set.Icc 0 T := Set.uIcc_of_le hT
    have haint : IntegrableOn a (Set.Icc 0 T) volume := hac.integrableOn_compact isCompact_Icc
    have hbint : IntegrableOn b (Set.Icc 0 T) volume := hbc.integrableOn_compact isCompact_Icc
    have hPa : ContinuousOn (fun u => ∫ s in (0:ℝ)..u, a s) (Set.Icc 0 T) := by
      have := continuousOn_primitive_interval (a := 0) (b := T) (f := a) (μ := volume)
        (by rw [huIcc]; exact haint)
      rwa [huIcc] at this
    have hPb : ContinuousOn (fun u => ∫ s in (0:ℝ)..u, b s) (Set.Icc 0 T) := by
      have := continuousOn_primitive_interval (a := 0) (b := T) (f := b) (μ := volume)
        (by rw [huIcc]; exact hbint)
      rwa [huIcc] at this
    exact (continuousOn_const.add hPb).mul hPa.rexp
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  refine ⟨M, fun t ht => ?_⟩
  exact le_trans (gronwall_affine_apriori hT hac hbc hanonneg hbnonneg hYc hYderiv hbound t ht)
    (hM ⟨t, ht, rfl⟩)

#print axioms gronwall_affine_signed
#print axioms gronwall_affine_signed_eq
#print axioms regularized_norm_rate
#print axioms regularized_error_envelope
#print axioms sqrt_error_envelope
#print axioms gronwall_affine_apriori
#print axioms exists_bound_of_affine_gronwall

end Navier.Analysis.GronwallAffine
