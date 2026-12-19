import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Negative-temperature seed: the log-Hamiltonian is unbounded above

**Consumer / program position.** Lane NVX-1214-COLLIDE, item (5), feeding the Onsager-clustering
seeding of HELIX. For same-sign vortices the logarithmic energy `H = −Σ_{i<j} Γᵢ Γⱼ log|xᵢ−xⱼ|`
drives to `+∞` as a like-sign pair approaches: the mathematical fact behind negative absolute
temperature and Onsager 1949 clustering. Here it is exhibited for the `n = 3` same-sign case
(`Γ₁ = Γ₂ = Γ₃ = +1`) by a concrete one-parameter family in which vortices 1 and 2 coalesce, and the
energy is proved unbounded above on the configuration space by `∀ M, ∃ X, H X > M`.

**Honesty of the claim.** A finite, explicit limit computation on the carrier — NOT a
statistical-mechanical partition-function theorem and NOT a Navier–Stokes claim. Only the
unboundedness-above direction is established (the same-sign clustering tendency); the partition
function and the negative-temperature Gibbs measure are future (HELIX) targets, named not built.
-/

set_option autoImplicit false
noncomputable section

namespace Navier.Vortex.NegativeTemperature

/-- A point vortex: plane position and real strength. -/
structure Vortex where
  position : ℂ
  strength : ℝ

/-- An `n`-vortex configuration. -/
abbrev Configuration (n : ℕ) := Fin n → Vortex

/-- The separation `|xᵢ − xⱼ|`. -/
def sep {n : ℕ} (X : Configuration n) (i j : Fin n) : ℝ :=
  ‖(X i).position - (X j).position‖

/-- The logarithmic Hamiltonian `H = −Σ_{i<j} Γᵢ Γⱼ log|xᵢ − xⱼ|`. -/
def energy {n : ℕ} (X : Configuration n) : ℝ :=
  - Finset.sum ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2) fun p =>
      (X p.1).strength * (X p.2).strength * Real.log (sep X p.1 p.2)

/-- The symmetric same-sign triple with vortices 1 and 2 approaching along the real axis:
`x₁ = 0`, `x₂ = ε`, `x₃ = 1`, all strengths `+1`. -/
def coalescing (ε : ℝ) : Configuration 3 :=
  fun i =>
    { position := if (i : ℕ) = 0 then 0 else if (i : ℕ) = 1 then (ε : ℂ) else 1,
      strength := 1 }

theorem coalescing_pos0 (ε : ℝ) : (coalescing ε (0 : Fin 3)).position = 0 := by
  simp [coalescing]

theorem coalescing_pos1 (ε : ℝ) : (coalescing ε (1 : Fin 3)).position = (ε : ℂ) := by
  simp [coalescing]

theorem coalescing_pos2 (ε : ℝ) : (coalescing ε (2 : Fin 3)).position = 1 := by
  simp [coalescing]

/-- All strengths in `coalescing ε` are `1`. -/
theorem coalescing_strength (ε : ℝ) (i : Fin 3) : (coalescing ε i).strength = 1 := rfl

/-- The `‖(r : ℂ)‖ = |r|` fact for real coefficients. -/
theorem norm_coe_abs (r : ℝ) : ‖(r : ℂ)‖ = |r| := by simp

/-- The three pairwise separations of `coalescing ε` (for `0 < ε < 1`). -/
theorem sep_coalescing (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    sep (coalescing ε) (0 : Fin 3) (1 : Fin 3) = ε ∧
      sep (coalescing ε) (0 : Fin 3) (2 : Fin 3) = 1 ∧
      sep (coalescing ε) (1 : Fin 3) (2 : Fin 3) = 1 - ε := by
  refine ⟨?_, ?_, ?_⟩
  · show ‖(coalescing ε 0).position - (coalescing ε 1).position‖ = ε
    rw [coalescing_pos0, coalescing_pos1, zero_sub, norm_neg, norm_coe_abs,
      abs_of_nonneg (le_of_lt hε0)]
  · show ‖(coalescing ε 0).position - (coalescing ε 2).position‖ = 1
    rw [coalescing_pos0, coalescing_pos2, zero_sub, norm_neg, norm_one]
  · show ‖(coalescing ε 1).position - (coalescing ε 2).position‖ = 1 - ε
    rw [coalescing_pos1, coalescing_pos2]
    have hcast : (ε : ℂ) - 1 = ((ε - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_coe_abs, abs_of_neg (by linarith)]
    linarith

/-- **Explicit energy of `coalescing ε`:** `H = −log ε − log(1 − ε)` for `0 < ε < 1`. -/
theorem energy_coalescing (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    energy (coalescing ε) = -Real.log ε - Real.log (1 - ε) := by
  classical
  have hset : (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2)
      = ({((0:Fin 3), (1:Fin 3)), ((0:Fin 3), (2:Fin 3)), ((1:Fin 3), (2:Fin 3))}
          : Finset (Fin 3 × Fin 3)) := by decide
  have hA : (((0:Fin 3), (1:Fin 3)) : Fin 3 × Fin 3) ∉
      ({((0:Fin 3), (2:Fin 3)), ((1:Fin 3), (2:Fin 3))} : Finset (Fin 3 × Fin 3)) := by decide
  have hB : (((0:Fin 3), (2:Fin 3)) : Fin 3 × Fin 3) ∉
      ({((1:Fin 3), (2:Fin 3))} : Finset (Fin 3 × Fin 3)) := by decide
  unfold energy
  rw [hset]
  rw [Finset.sum_insert hA, Finset.sum_insert hB, Finset.sum_singleton]
  simp only [Prod.fst, Prod.snd, coalescing_strength, mul_one]
  have h01 := (sep_coalescing ε hε0 hε1).1
  have h02 := (sep_coalescing ε hε0 hε1).2.1
  have h12 := (sep_coalescing ε hε0 hε1).2.2
  rw [h01, h02, h12, Real.log_one]
  ring

/-- **Unbounded above.** For every real bound there is a same-sign triple configuration whose energy
exceeds it: `sup H = +∞`, the mathematical content of the negative-temperature clustering tendency. -/
theorem energy_unbounded : ∀ M : ℝ, ∃ X : Configuration 3, energy X > M := by
  intro M
  set ε := Real.exp (-(|M| + 2)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := by
    rw [hε]
    refine Real.exp_lt_one_iff.mpr ?_
    linarith [abs_nonneg M]
  refine ⟨coalescing ε, ?_⟩
  rw [energy_coalescing ε hε0 hε1]
  have h1 : -Real.log ε = |M| + 2 := by
    rw [hε, Real.log_exp]
    ring
  have h2 : 0 ≤ -Real.log (1 - ε) :=
    neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  have hM : M < |M| + 2 := by linarith [le_abs_self M]
  linarith

end Navier.Vortex.NegativeTemperature
