import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Conditional scalar energy comparison for noisy linear nudging. In the
Navier use, E=‖w‖²/2, r=‖Ow‖ and ε bounds observation noise; the actual
PDE estimate and combined viscous/observable coercivity are hypotheses.
The existing homogeneous comparison in ComparisonGronwall is distinct. -/

namespace Navier.Analysis.NoisySensorEnergy

open Set

/-- A sharp scalar Young estimate plus the required measured-coercivity input. -/
theorem noisy_rate {g r ε μ ν D S decay E : ℝ} (hμ : 0 ≤ μ)
    (hbalance : g + ν*D ≤ S*E - μ*r^2 + μ*ε*r)
    (hcoercive : (S+decay)*E ≤ ν*D + (μ/2)*r^2) :
    g ≤ -decay*E + μ*ε^2/2 := by
  nlinarith [mul_nonneg hμ (sq_nonneg (r-ε))]

/-- A lower sensor gain on visible energy is sufficient only when the
complement has its own coercivity. Here Evis+Eblind is the actual energy
(split assumed orthogonal); a lower gain cannot be borrowed for blind modes. -/
theorem visible_blind_coercivity {Evis Eblind νD ρvis ρblind μ σ r c : ℝ}
    (hvis : 0 ≤ Evis) (hblind : 0 ≤ Eblind) (hμ : 0 ≤ μ)
    (hvisc : ρvis*Evis+ρblind*Eblind ≤ νD)
    (hgain : 2*σ^2*Evis ≤ r^2) (hcvis : c ≤ ρvis+μ*σ^2) (hcblind : c ≤ ρblind) :
    c*(Evis+Eblind) ≤ νD+(μ/2)*r^2 := by
  have hg := mul_le_mul_of_nonneg_left hgain (show 0 ≤ μ/2 by positivity)
  have hv := mul_le_mul_of_nonneg_right hcvis hvis
  have hb := mul_le_mul_of_nonneg_right hcblind hblind
  nlinarith

/-- Exact finite-time scalar floor for a bounded additive forcing budget. -/
theorem forced_floor {T decay Q : ℝ} {E g : ℝ → ℝ}
    (hT : 0 ≤ T) (hdecay : 0 < decay)
    (hc : ContinuousOn E (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt E (g t) t)
    (hbound : ∀ t ∈ Ioo 0 T, g t ≤ -decay*E t+Q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    E t ≤ E 0 * Real.exp (-decay*t) + (Q/decay)*(1-Real.exp (-decay*t)) := by
  let c := Q/decay
  have hdecayc : decay*c = Q := by dsimp [c]; field_simp
  let W := fun s : ℝ => Real.exp (decay*s) * (E s-c)
  have hW : AntitoneOn W (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      ((continuous_const.mul continuous_id).continuousOn.rexp.mul (hc.sub continuousOn_const))
    · intro s hs
      have hs' : s ∈ Ioo 0 T := by simpa only [interior_Icc] using hs
      have hddecay : HasDerivAt (fun u : ℝ => decay*u) decay s := by
        simpa using (hasDerivAt_id s).const_mul decay
      exact ((hddecay.exp).mul ((hd s hs').sub_const c)).hasDerivWithinAt
    · intro s hs
      have hs' : s ∈ Ioo 0 T := by simpa only [interior_Icc] using hs
      have hng : decay*(E s-c)+g s ≤ 0 := by nlinarith [hbound s hs']
      have hp := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (decay*s)).le hng
      change Real.exp (decay*s)*decay*(E s-c)+Real.exp (decay*s)*g s ≤ 0
      convert hp using 1
      ring
  have hw := hW ⟨le_rfl, hT⟩ ht ht.1
  have h := mul_le_mul_of_nonneg_right hw (Real.exp_pos (-decay*t)).le
  have he : Real.exp (decay*t)*Real.exp (-decay*t) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  dsimp [W] at h
  rw [mul_zero, Real.exp_zero, one_mul] at h
  have h' : E t-c ≤ (E 0-c)*Real.exp (-decay*t) := by
    convert h using 1
    calc
      E t-c = (Real.exp (decay*t)*Real.exp (-decay*t))*(E t-c) := by rw [he, one_mul]
      _ = Real.exp (decay*t)*(E t-c)*Real.exp (-decay*t) := by ring
  change E t ≤ E 0 * Real.exp (-decay*t) + c*(1-Real.exp (-decay*t))
  nlinarith

/-- Conditional Navier-style noisy filtering comparison on its actual
energy ledger. Blind modes must be controlled via viscosity or other input. -/
theorem conditional_noisy_energy {T decay μ ν ε : ℝ} {E g D S r : ℝ → ℝ}
    (hT : 0 ≤ T) (hdecay : 0 < decay) (hμ : 0 ≤ μ)
    (hc : ContinuousOn E (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt E (g t) t)
    (hbal : ∀ t ∈ Ioo 0 T, g t+ν*D t ≤ S t*E t-μ*(r t)^2+μ*ε*r t)
    (hcoe : ∀ t ∈ Ioo 0 T, (S t+decay)*E t ≤ ν*D t+(μ/2)*(r t)^2)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    E t ≤ E 0 * Real.exp (-decay*t) + ((μ*ε^2/2)/decay)*(1-Real.exp (-decay*t)) :=
  forced_floor hT hdecay hc hd (fun s hs => noisy_rate hμ (hbal s hs) (hcoe s hs)) ht

/-- If the visible sector is unstable without nudging and the blind sector
has positive decay, the normalized noise floor μ/min(a+cμ,b) is uniquely
minimized where the two decay rates balance. Here a<0 is the unnudged visible
rate, b>0 the blind rate, and c>0 the squared sensor gain. -/
theorem balanced_gain_unique {a b c μ : ℝ} (ha : a < 0) (hb : 0 < b)
    (hc : 0 < c) (hμ : 0 < a+c*μ) :
    let k := (b-a)/c
    k/b ≤ μ/min (a+c*μ) b ∧ (k/b = μ/min (a+c*μ) b ↔ μ = k) := by
  let k := (b-a)/c
  have hk : a+c*k = b := by dsimp [k]; field_simp; ring
  change k/b ≤ μ/min (a+c*μ) b ∧ (k/b = μ/min (a+c*μ) b ↔ μ = k)
  have heq (h : μ = k) : k/b = μ/min (a+c*μ) b := by rw [h, hk, min_self]
  have hlt (hne : μ ≠ k) : k/b < μ/min (a+c*μ) b := by
    rcases lt_or_gt_of_ne hne with hm | hm
    · have hcm := mul_lt_mul_of_pos_left hm hc
      have ha' : a+c*μ ≤ b := by linarith
      rw [min_eq_left ha', div_lt_div_iff₀ hb hμ]
      have hpos := mul_pos (neg_pos.mpr ha) (sub_pos.mpr hm)
      have hdiff : μ*b-k*(a+c*μ) = -a*(k-μ) := by
        rw [← hk]
        ring
      linarith
    · have hcm := mul_lt_mul_of_pos_left hm hc
      have hb' : b ≤ a+c*μ := by linarith
      rw [min_eq_right hb']
      exact div_lt_div_of_pos_right hm hb
  exact ⟨by by_cases h : μ = k
            · exact (heq h).le
            · exact (hlt h).le,
    ⟨fun h => by by_contra hn; exact (ne_of_lt (hlt hn)) h, heq⟩⟩

end Navier.Analysis.NoisySensorEnergy

#print axioms Navier.Analysis.NoisySensorEnergy.noisy_rate
#print axioms Navier.Analysis.NoisySensorEnergy.forced_floor
#print axioms Navier.Analysis.NoisySensorEnergy.conditional_noisy_energy

#print axioms Navier.Analysis.NoisySensorEnergy.visible_blind_coercivity

#print axioms Navier.Analysis.NoisySensorEnergy.balanced_gain_unique
