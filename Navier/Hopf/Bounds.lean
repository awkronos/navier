import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Navier.Hopf.Diagram

/-!
# Two-sided helicity bounds with pinned constants and witnesses
# (Navier/Hopf, part 4)

Lane HOPFNAV-1214B. Tim's constant-pinning rule (12-09): a certified
quantitative bound carries both sides `L ≤ X ≤ U` and a witness — here a
dual certificate, the endpoint diagrams that realize the bounds. For the
**clasp pair of the Hopf link** the family is: well-formed diagrams whose
`(0,1)` between-crossing list has exactly two entries and closes
(`∃ z, gaussSum = 2z`, the carrier form of "is a genuine oriented diagram"
— the odd-sum case is where sciplane answers `invalid_params`). Over it the
unit-flux PL helicity obeys

```
  L ≤ H(D, 1, 1) ≤ U     with  L = −1, U = +1,
```

`U` realized by `hopfPlus` (`H = +1`), `L` realized by `hopfMinus`
(`H = −1`), and the midpoint realized by `claspPair` (`H = 0`); the general
flux form is `|H(D, Φ₁, Φ₂)| ≤ |Φ₁|·|Φ₂|` with equality on both Hopf
diagrams, so the constant `1` cannot be lowered — it is attained inside the
family. The engine is the count bound `|lk| ≤ m` for `2m` between crossings,
from which `m = 1` pins.
-/

set_option autoImplicit false

namespace Navier.Hopf.Bounds

open Navier.Hopf

/-! ### The count bound for the Gauss sum -/

/-- Every valid crossing entry has absolute sign value 1. -/
lemma abs_eps (c : Cross) (hc : c.ε = 1 ∨ c.ε = -1) : |c.ε| = 1 := by
  rcases hc with h | h <;> rw [h] <;> simp

/-- Two-sided bound for a signed sum of unit entries: the sum sits between
`- length` and `+ length` (the triangle inequality derived by induction, so
no `abs_add` is needed). -/
lemma abs_sum_entries_le (L : List Cross) (h : ∀ c ∈ L, c.ε = 1 ∨ c.ε = -1) :
    -((L.length : Int)) ≤ (L.map fun c => c.ε).sum ∧
      (L.map fun c => c.ε).sum ≤ (L.length : Int) := by
  induction L with
  | nil => simp
  | cons a as ih =>
      have ha : a.ε = 1 ∨ a.ε = -1 := h a (List.Mem.head as)
      have has : ∀ c ∈ as, c.ε = 1 ∨ c.ε = -1 := fun c hc => h c (List.Mem.tail a hc)
      obtain ⟨lo, hi⟩ := ih has
      have hl : (((a :: as).length : ℕ) : Int) = (as.length : Int) + 1 := by
        rw [List.length_cons]
        simp
      rw [List.map_cons, List.sum_cons]
      rcases ha with r1 | r1
      · rw [r1, hl]; refine ⟨?_, ?_⟩ <;> linarith
      · rw [r1, hl]; refine ⟨?_, ?_⟩ <;> linarith

/-- **Count bound:** for a diagram whose between entries all carry signs
`±1`, the Gauss sum is bounded by the number of between crossings:
`|gaussSum D i j| ≤ betweenCount D i j`. -/
theorem abs_gaussSum_le_betweenCount (D : Diagram) (i j : Nat)
    (hv : ∀ c ∈ between D i j, c.ε = 1 ∨ c.ε = -1) :
    |gaussSum D i j| ≤ betweenCount D i j := by
  obtain ⟨lo, hi⟩ := abs_sum_entries_le (between D i j) hv
  have hsum : ((between D i j).map (fun c => c.ε)).sum = gaussSum D i j := rfl
  rw [hsum] at lo hi
  rw [betweenCount, abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### Linking and helicity bounds -/

/-- **Linking-number count bound.** A closing diagram with exactly `2m`
between crossings has `|lk| ≤ m`. -/
theorem abs_linkingNumber_le_of_even (D : Diagram) (m : Nat)
    (hv : ∀ c ∈ between D 0 1, c.ε = 1 ∨ c.ε = -1)
    (hlen : betweenCount D 0 1 = 2 * m)
    (he : ∃ z : Int, gaussSum D 0 1 = 2 * z) :
    |linkingNumber D 0 1| ≤ m := by
  obtain ⟨z, hz⟩ := he
  have hlk : linkingNumber D 0 1 = z := linkingNumber_of_even D 0 1 z hz
  rw [hlk]
  have hsum : |gaussSum D 0 1| ≤ betweenCount D 0 1 :=
    abs_gaussSum_le_betweenCount D 0 1 hv
  have h2 : |(2 : Int) * z| ≤ (2 * (m : Int)) := by
    have h' := hsum
    rw [hz] at h'
    rw [hlen] at h'
    exact_mod_cast h'
  rcases lt_or_ge z 0 with hzn | hzp
  · rw [abs_of_neg (by linarith : (2 : ℤ) * z < 0)] at h2
    rw [abs_of_neg hzn]
    omega
  · rw [abs_of_nonneg (by linarith : (0 : ℤ) ≤ 2 * z)] at h2
    rw [abs_of_nonneg hzp]
    omega

/-- **General flux bound:** `|H(D, Φ₁, Φ₂)| ≤ m · |Φ₁| · |Φ₂|` for a closing
well-formed diagram with `2m` between crossings. -/
theorem abs_helicity_le_mul (D : Diagram) (m : Nat) (Φ₁ Φ₂ : Int)
    (hv : ∀ c ∈ between D 0 1, c.ε = 1 ∨ c.ε = -1)
    (hlen : betweenCount D 0 1 = 2 * m)
    (he : ∃ z : Int, gaussSum D 0 1 = 2 * z) :
    |helicity D Φ₁ Φ₂| ≤ (m : Int) * |Φ₁| * |Φ₂| := by
  have h := abs_linkingNumber_le_of_even D m hv hlen he
  unfold helicity
  rw [abs_mul, abs_mul]
  have h2 : |linkingNumber D 0 1| * (|Φ₁| * |Φ₂|) ≤ (m : Int) * (|Φ₁| * |Φ₂|) :=
    mul_le_mul_of_nonneg_right h (by positivity)
  simpa [mul_assoc, mul_comm, mul_left_comm] using h2

/-! ### Pinned row: the clasp pair of the Hopf link -/

/-- **Pinned two-sided bound, unit fluxes, with witnesses.** Over the
two-between-crossing closing family, the unit-flux PL helicity obeys
`−1 ≤ H(D,1,1) ≤ 1`; the upper endpoint is attained by `hopfPlus`, the
lower by `hopfMinus`, and the midpoint by `claspPair` — all three diagrams
well-formed. The constant `1` is exact: it is realized inside the family, so
no `U < 1` bounds it. -/
theorem pin_hopf_clasp_pair :
    (∀ D : Diagram, (∀ c ∈ between D 0 1, c.ε = 1 ∨ c.ε = -1) →
        betweenCount D 0 1 = 2 →
        (∃ z : Int, gaussSum D 0 1 = 2 * z) →
        (-1 : Int) ≤ helicity D 1 1 ∧ helicity D 1 1 ≤ 1) ∧
    helicity hopfPlus 1 1 = 1 ∧
    helicity hopfMinus 1 1 = -1 ∧
    helicity claspPair 1 1 = 0 ∧
    WellFormed hopfPlus ∧ WellFormed hopfMinus ∧ WellFormed claspPair := by
  refine ⟨fun D hv hlen he => ?_, by simpa using helicity_hopfPlus 1 1,
    by simpa using helicity_hopfMinus 1 1, helicity_claspPair 1 1,
    hopfPlus_wf, ?_, claspPair_wf⟩
  · have h := abs_helicity_le_mul D 1 1 1 hv (by omega) he
    simp only [Nat.cast_one, abs_one, one_mul] at h
    exact abs_le.mp h
  · have hw : WellFormed hopfMinus := by
      intro c hc; fin_cases hc <;> simp_all [WellFormed]
    exact hw

/-- **General-flux pinning.** Over the same family with fluxes `Φ₁, Φ₂`:
`−|Φ₁|·|Φ₂| ≤ H ≤ |Φ₁|·|Φ₂|`, with both endpoints realized (dual
certificates): `|H(hopfPlus)| = |Φ₁|·|Φ₂| = |H(hopfMinus)|` and the clasp at
`H = 0`. -/
theorem pin_hopf_clasp_general (Φ₁ Φ₂ : Int) :
    (∀ D : Diagram, (∀ c ∈ between D 0 1, c.ε = 1 ∨ c.ε = -1) →
        betweenCount D 0 1 = 2 →
        (∃ z : Int, gaussSum D 0 1 = 2 * z) →
        -(|Φ₁| * |Φ₂|) ≤ helicity D Φ₁ Φ₂ ∧
        helicity D Φ₁ Φ₂ ≤ |Φ₁| * |Φ₂|) ∧
    |helicity hopfPlus Φ₁ Φ₂| = |Φ₁| * |Φ₂| ∧
    |helicity hopfMinus Φ₁ Φ₂| = |Φ₁| * |Φ₂| ∧
    helicity claspPair Φ₁ Φ₂ = 0 := by
  refine ⟨fun D hv hlen he => ?_, ?_, ?_, helicity_claspPair Φ₁ Φ₂⟩
  · have h := abs_helicity_le_mul D 1 Φ₁ Φ₂ hv (by omega) he
    simp only [Nat.cast_one, one_mul] at h
    exact abs_le.mp h
  · rw [helicity_hopfPlus, abs_mul]
  · rw [helicity_hopfMinus, abs_neg, abs_mul]

/-- **The m-family bound** (for scale-up): closing well-formed diagrams with
`2m` between crossings and unit fluxes satisfy `|H| ≤ m`. -/
theorem helicity_bound_m (D : Diagram) (m : Nat)
    (hv : ∀ c ∈ between D 0 1, c.ε = 1 ∨ c.ε = -1)
    (hlen : betweenCount D 0 1 = 2 * m)
    (he : ∃ z : Int, gaussSum D 0 1 = 2 * z) :
    |helicity D 1 1| ≤ (m : Int) := by
  have h := abs_helicity_le_mul D m 1 1 hv hlen he
  simp only [abs_one, mul_one] at h
  exact h

end Navier.Hopf.Bounds
