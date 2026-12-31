import Mathlib

/-!
# The cubic-lattice Epstein zeta function and zeta forcing on `T³`

For a forcing with Fourier amplitudes `|f_k| = |k|^{-s}` on `T³`, the
squared `Hʳ` norm is the cubic-lattice Epstein zeta value

`Z(s - r) = Σ_{k ∈ ℤ³ \ 0} |k|^{-2(s-r)}`.

Results (all kernel-checked, two-sided):

* `summable_epsteinTerm_iff`: `Z(σ)` converges **iff** `σ > 3/2`.  The
  threshold `3/2` is exact: summable on one side, divergent on the other.
* `epsteinZeta_le` / `le_epsteinZeta`: for `σ > 3/2`,
  `3^{-σ} (24 R(2σ-2) + 2 R(2σ)) ≤ Z(σ) ≤ 24 R(2σ-2) + 2 R(2σ)`,
  where `R(p) = Σ_{n ≥ 1} n^{-p}` is the Riemann zeta series.  The proof
  counts the sup-norm shells: `#{k : ‖k‖_∞ = n} = 24 n² + 2` exactly, and
  `n² ≤ |k|² ≤ 3 n²` on that shell.
* `epsteinZeta_two_bounds`: `(4π² + π⁴/45)/9 ≤ Z(2) ≤ 4π² + π⁴/45`.
  Numerically `Z(2) = 16.5323...` lies inside `[4.63, 41.6]`; the bracket is
  rigorous but wide (`Navier/ZetaForcing/epstein_zeta_cubic.py` evaluates
  `Z(2) = 16.5323159597616696438927045929` by the theta-function formula).
* `forcing_Hr_norm_sq`: the `Hʳ` norm identity and its exact finiteness
  threshold `s - r > 3/2` for `|f_k| = |k|^{-s}`.

At `σ = 5/2` the bracket reads
`3^{-5/2}(24 ζ(3) + 2 ζ(5)) ≤ Z(5/2) ≤ 24 ζ(3) + 2 ζ(5)`: odd zeta values
enter the forcing norms through the shell counting, as real numbers inside
inequalities.  Nothing about their arithmetic nature is used or needed.

## Odd zeta values and the Navier-Stokes estimates

The estimates of this directory (`GalerkinEnergy`, `TriadCancellation`,
`Enstrophy`) use only the ordered-field structure of `ℝ`: finite sums,
convergent series, the AM-GM inequality and Gronwall.  Every constant they
pin is either combinatorial (the threshold `3/2`, the shell count `24n²+2`) or
attained by an explicit witness (the stationary constant `1`).

Joint algebraic independence of `π, ζ(3), ζ(5), …` over `ℚ̄` (openai/math at
`0a7d702ba75d`, `lean/docs/382.md`, comparator `HoffmanBasis.lean`) is a
qualitative statement: it says `P(π, ζ(3), …) ≠ 0` for nonzero algebraic
`P`, with no lower bound on `|P(π, ζ(3), …)|`.  No step here uses such a
non-vanishing: the parameters `ν, A, s` are arbitrary reals, so no estimate
reduces to an algebraic relation among zeta values.  Where an arithmetic
input could matter at all (near-resonant triads on a torus with irrational
aspect ratios in a dispersive variant, e.g. rotating or stratified flow), it
must be a quantitative Diophantine lower bound on linear forms
`|n₁ + n₂α + n₃β| ≥ c |n|^{-τ}`; independence gives only `≠ 0`.  Plain
Navier-Stokes on `T³` has no dispersive frequencies, so no small divisors
arise.  Conclusion: no step of the forced Galerkin energy, cancellation or
stationary estimates can use the independence theorem, and none does.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Navier.ZetaForcing

/-- `|k|²` of a lattice vector, as a natural number. -/
def normSqZ (k : Fin 3 → ℤ) : ℕ := ∑ i, (k i).natAbs ^ 2

/-- `‖k‖_∞` of a lattice vector. -/
def supNorm (k : Fin 3 → ℤ) : ℕ := Finset.univ.sup fun i => (k i).natAbs

/-- The Epstein summand `|k|^{-2σ}`, with the zero mode removed. -/
def epsteinTerm (σ : ℝ) (k : Fin 3 → ℤ) : ℝ :=
  if k = 0 then 0 else ((normSqZ k : ℕ) : ℝ) ^ (-σ)

/-- The cubic-lattice Epstein zeta function `Z(σ) = Σ' |k|^{-2σ}`. -/
def epsteinZeta (σ : ℝ) : ℝ := ∑' k, epsteinTerm σ k

/-- The Riemann zeta series `R(p) = Σ_n n^{-p}` (the `n = 0` term is `0`
whenever `p ≠ 0`). -/
def zetaSeries (p : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-p)

/-- The sup-norm box `[-n, n]³`. -/
def boxZ (n : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- The sup-norm shell `‖k‖_∞ = n`. -/
def shell (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (boxZ n).filter fun k => supNorm k = n

theorem natAbs_le_supNorm (k : Fin 3 → ℤ) (i : Fin 3) :
    (k i).natAbs ≤ supNorm k :=
  Finset.le_sup (f := fun i => (k i).natAbs) (Finset.mem_univ i)

theorem mem_boxZ (k : Fin 3 → ℤ) (n : ℕ) : k ∈ boxZ n ↔ supNorm k ≤ n := by
  simp only [boxZ, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · intro h
    refine Finset.sup_le fun i _ => ?_
    have := h i
    omega
  · intro h i
    have := le_trans (natAbs_le_supNorm k i) h
    omega

theorem mem_shell (k : Fin 3 → ℤ) (n : ℕ) : k ∈ shell n ↔ supNorm k = n := by
  simp only [shell, Finset.mem_filter, mem_boxZ]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨h.le, h⟩

theorem card_boxZ (n : ℕ) : (boxZ n).card = (2 * n + 1) ^ 3 := by
  simp only [boxZ, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

theorem shell_succ (n : ℕ) : shell (n + 1) = boxZ (n + 1) \ boxZ n := by
  ext k
  simp only [mem_shell, Finset.mem_sdiff, mem_boxZ]
  omega

theorem card_shell_succ (n : ℕ) :
    (shell (n + 1)).card = 24 * (n + 1) ^ 2 + 2 := by
  have hsub : boxZ n ⊆ boxZ (n + 1) := fun k hk => by
    rw [mem_boxZ] at hk ⊢; omega
  rw [shell_succ, Finset.card_sdiff_of_subset hsub, card_boxZ, card_boxZ]
  have h1 : (2 * n + 1) ^ 3 ≤ (2 * (n + 1) + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  zify [h1]
  ring

theorem supNorm_eq_zero_iff (k : Fin 3 → ℤ) : supNorm k = 0 ↔ k = 0 := by
  constructor
  · intro h
    funext i
    have := natAbs_le_supNorm k i
    simp only [Pi.zero_apply]
    omega
  · intro h
    subst h
    simp [supNorm]

theorem shell_zero : shell 0 = {0} := by
  ext k
  rw [mem_shell, supNorm_eq_zero_iff, Finset.mem_singleton]

theorem sq_supNorm_le_normSqZ (k : Fin 3 → ℤ) :
    supNorm k ^ 2 ≤ normSqZ k := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
    Finset.univ_nonempty (fun i => (k i).natAbs)
  have : supNorm k = (k i).natAbs := hi
  rw [this, normSqZ]
  exact Finset.single_le_sum (f := fun j => (k j).natAbs ^ 2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem normSqZ_le_three_sq_supNorm (k : Fin 3 → ℤ) :
    normSqZ k ≤ 3 * supNorm k ^ 2 := by
  rw [normSqZ]
  calc (∑ i, (k i).natAbs ^ 2) ≤ ∑ _i : Fin 3, supNorm k ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          Nat.pow_le_pow_left (natAbs_le_supNorm k i) 2
    _ = 3 * supNorm k ^ 2 := by simp

theorem epsteinTerm_nonneg (σ : ℝ) (k : Fin 3 → ℤ) : 0 ≤ epsteinTerm σ k := by
  unfold epsteinTerm
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem one_le_normSqZ {k : Fin 3 → ℤ} (hk : k ≠ 0) : 1 ≤ normSqZ k := by
  have h1 : 1 ≤ supNorm k := by
    rcases Nat.eq_zero_or_pos (supNorm k) with h | h
    · exact absurd ((supNorm_eq_zero_iff k).1 h) hk
    · exact h
  have := sq_supNorm_le_normSqZ k
  nlinarith

/-- The Epstein summand is antitone in `σ` (the lattice has `|k| ≥ 1`). -/
theorem epsteinTerm_antitone {σ τ : ℝ} (h : σ ≤ τ) (k : Fin 3 → ℤ) :
    epsteinTerm τ k ≤ epsteinTerm σ k := by
  unfold epsteinTerm
  split_ifs with hk
  · exact le_rfl
  · have : (1 : ℝ) ≤ (normSqZ k : ℝ) := by exact_mod_cast one_le_normSqZ hk
    exact Real.rpow_le_rpow_of_exponent_le this (by linarith)

/-! ## Shell decomposition -/

/-- `ℤ³` as the disjoint union of its sup-norm shells. -/
def shellEquiv : (Σ n : ℕ, {k // k ∈ shell n}) ≃ (Fin 3 → ℤ) :=
  (Equiv.sigmaCongrRight fun n =>
    Equiv.subtypeEquivRight fun k => mem_shell k n).trans
    (Equiv.sigmaFiberEquiv supNorm)

@[simp] theorem shellEquiv_apply (x : Σ n : ℕ, {k // k ∈ shell n}) :
    shellEquiv x = x.2.1 := rfl

/-- The shell sum `S_n(σ) = Σ_{‖k‖_∞ = n} |k|^{-2σ}`. -/
def shellSum (σ : ℝ) (n : ℕ) : ℝ := ∑ k ∈ shell n, epsteinTerm σ k

theorem summable_iff_shellSum (σ : ℝ) :
    Summable (epsteinTerm σ) ↔ Summable (shellSum σ) := by
  rw [← shellEquiv.summable_iff,
    summable_sigma_of_nonneg (f := epsteinTerm σ ∘ shellEquiv)
      (fun x => epsteinTerm_nonneg σ _)]
  have hfin : ∀ n, Summable fun y : {k // k ∈ shell n} =>
      (epsteinTerm σ ∘ shellEquiv) ⟨n, y⟩ := fun _ => Summable.of_finite
  have heq : ∀ n, (∑' y : {k // k ∈ shell n},
      (epsteinTerm σ ∘ shellEquiv) ⟨n, y⟩) = shellSum σ n := fun n => by
    simp only [Function.comp_apply, shellEquiv_apply]
    exact Finset.tsum_subtype (shell n) (epsteinTerm σ)
  simp only [heq]
  exact ⟨fun h => h.2, fun h => ⟨hfin, h⟩⟩

theorem epsteinZeta_eq_tsum_shellSum {σ : ℝ}
    (h : Summable (epsteinTerm σ)) :
    epsteinZeta σ = ∑' n, shellSum σ n := by
  unfold epsteinZeta
  rw [← shellEquiv.tsum_eq]
  have hs : Summable (epsteinTerm σ ∘ shellEquiv) :=
    shellEquiv.summable_iff.2 h
  refine (Summable.tsum_sigma' (f := epsteinTerm σ ∘ shellEquiv) (fun _ =>
    Summable.of_finite) hs).trans ?_
  refine tsum_congr fun n => ?_
  simp only [Function.comp_apply, shellEquiv_apply]
  exact Finset.tsum_subtype (shell n) (epsteinTerm σ)

/-- The explicit shell majorant `a(n) = (24 n² + 2) (n²)^{-σ}`, `a(0) = 0`. -/
def shellMajorant (σ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (24 * (n : ℝ) ^ 2 + 2) * ((n : ℝ) ^ 2) ^ (-σ)

theorem shellSum_zero (σ : ℝ) : shellSum σ 0 = 0 := by
  simp [shellSum, shell_zero, epsteinTerm]

/-- Upper shell bound `S_n ≤ (24n²+2)(n²)^{-σ}` for `σ ≥ 0`. -/
theorem shellSum_le {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) :
    shellSum σ n ≤ shellMajorant σ n := by
  rcases n with _ | n
  · simp [shellSum_zero, shellMajorant]
  · have hbound : ∀ k ∈ shell (n + 1), epsteinTerm σ k ≤
        (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-σ) := by
      intro k hk
      have hs := (mem_shell k _).1 hk
      have hk0 : k ≠ 0 := by
        intro h; rw [← supNorm_eq_zero_iff] at h; omega
      simp only [epsteinTerm, hk0, if_false]
      have hle : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (normSqZ k : ℝ) := by
        have := sq_supNorm_le_normSqZ k
        rw [hs] at this
        exact_mod_cast this
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    calc shellSum σ (n + 1)
        ≤ ∑ _k ∈ shell (n + 1), (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-σ) :=
          Finset.sum_le_sum hbound
      _ = shellMajorant σ (n + 1) := by
          rw [Finset.sum_const, card_shell_succ, nsmul_eq_mul, shellMajorant,
            if_neg (Nat.succ_ne_zero n)]
          push_cast
          ring

/-- Lower shell bound `3^{-σ}(24n²+2)(n²)^{-σ} ≤ S_n` for `σ ≥ 0`. -/
theorem le_shellSum {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) :
    (3 : ℝ) ^ (-σ) * shellMajorant σ n ≤ shellSum σ n := by
  rcases n with _ | n
  · simp [shellSum_zero, shellMajorant]
  · have hbound : ∀ k ∈ shell (n + 1),
        (3 : ℝ) ^ (-σ) * (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-σ) ≤ epsteinTerm σ k := by
      intro k hk
      have hs := (mem_shell k _).1 hk
      have hk0 : k ≠ 0 := by
        intro h; rw [← supNorm_eq_zero_iff] at h; omega
      simp only [epsteinTerm, hk0, if_false]
      have hle : (normSqZ k : ℝ) ≤ 3 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        have := normSqZ_le_three_sq_supNorm k
        rw [hs] at this
        exact_mod_cast this
      have hpos : (0 : ℝ) < normSqZ k := by
        exact_mod_cast one_le_normSqZ hk0
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
    calc (3 : ℝ) ^ (-σ) * shellMajorant σ (n + 1)
        = ∑ _k ∈ shell (n + 1),
            (3 : ℝ) ^ (-σ) * (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-σ) := by
          rw [Finset.sum_const, card_shell_succ, nsmul_eq_mul, shellMajorant,
            if_neg (Nat.succ_ne_zero n)]
          push_cast
          ring
      _ ≤ shellSum σ (n + 1) := Finset.sum_le_sum hbound

theorem shellMajorant_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ shellMajorant σ n := by
  unfold shellMajorant
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)

/-- `(n²)^{-σ} = n^{-2σ}`. -/
theorem sq_rpow_neg (n : ℕ) (σ : ℝ) :
    ((n : ℝ) ^ 2) ^ (-σ) = (n : ℝ) ^ (-(2 * σ)) := by
  rw [show ((n : ℝ) ^ 2) = (n : ℝ) ^ (2 : ℝ) by norm_cast,
    ← Real.rpow_mul (Nat.cast_nonneg n)]
  ring_nf

/-- For `n ≥ 1`, the majorant is `24 n^{-(2σ-2)} + 2 n^{-2σ}`. -/
theorem shellMajorant_succ (σ : ℝ) (n : ℕ) :
    shellMajorant σ (n + 1) =
      24 * ((n + 1 : ℕ) : ℝ) ^ (-(2 * σ - 2)) +
        2 * ((n + 1 : ℕ) : ℝ) ^ (-(2 * σ)) := by
  rw [shellMajorant, if_neg (Nat.succ_ne_zero n), sq_rpow_neg]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h2 : ((n + 1 : ℕ) : ℝ) ^ (-(2 * σ - 2)) =
      ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (-(2 * σ)) := by
    rw [show -(2 * σ - 2) = (2 : ℝ) + -(2 * σ) by ring,
      Real.rpow_add hpos]
    norm_cast
  rw [h2]
  ring

theorem summable_shellMajorant_iff {σ : ℝ} :
    Summable (shellMajorant σ) ↔ 3 / 2 < σ := by
  rw [← summable_nat_add_iff 1]
  simp only [shellMajorant_succ]
  have hA : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(2 * σ - 2))) ↔
      3 / 2 < σ := by
    rw [summable_nat_add_iff 1 (f := fun n : ℕ => (n : ℝ) ^ (-(2 * σ - 2))),
      Real.summable_nat_rpow]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    refine hA.1 ?_
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (h.mul_left (1 / 24))
    have : 0 ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ (-(2 * σ)) := by positivity
    linarith
  · intro h
    have hB : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(2 * σ))) := by
      rw [summable_nat_add_iff 1 (f := fun n : ℕ => (n : ℝ) ^ (-(2 * σ))),
        Real.summable_nat_rpow]
      linarith
    exact ((hA.2 h).mul_left 24).add (hB.mul_left 2)

/-- **Exact convergence threshold**: `Z(σ) = Σ' |k|^{-2σ}` converges if
and only if `σ > 3/2`. -/
theorem summable_epsteinTerm_iff (σ : ℝ) :
    Summable (epsteinTerm σ) ↔ 3 / 2 < σ := by
  rcases le_or_gt 0 σ with hσ | hσ
  · rw [summable_iff_shellSum, ← summable_shellMajorant_iff (σ := σ)]
    constructor
    · intro h
      have h3 : (0 : ℝ) < (3 : ℝ) ^ (-σ) := by positivity
      have := (h.mul_left ((3 : ℝ) ^ (-σ))⁻¹)
      refine Summable.of_nonneg_of_le (shellMajorant_nonneg σ) (fun n => ?_)
        this
      have hl := mul_le_mul_of_nonneg_left (le_shellSum hσ n)
        (inv_nonneg.2 h3.le)
      rwa [← mul_assoc, inv_mul_cancel₀ h3.ne', one_mul] at hl
    · intro h
      exact Summable.of_nonneg_of_le
        (fun n => Finset.sum_nonneg fun k _ => epsteinTerm_nonneg σ k)
        (shellSum_le hσ) h
  · constructor
    · intro h
      have h0 : Summable (epsteinTerm 0) :=
        Summable.of_nonneg_of_le (epsteinTerm_nonneg 0)
          (epsteinTerm_antitone hσ.le) h
      have := ((summable_iff_shellSum 0).trans
        (Iff.intro (fun h => Summable.of_nonneg_of_le (shellMajorant_nonneg 0)
          (fun n => by simpa using le_shellSum le_rfl n) h)
          (fun h => Summable.of_nonneg_of_le
            (fun n => Finset.sum_nonneg fun k _ => epsteinTerm_nonneg 0 k)
            (shellSum_le le_rfl) h))).1 h0
      have := summable_shellMajorant_iff.1 this
      linarith
    · intro h; linarith

theorem tsum_shellMajorant {σ : ℝ} (hσ : 3 / 2 < σ) :
    ∑' n, shellMajorant σ n =
      24 * zetaSeries (2 * σ - 2) + 2 * zetaSeries (2 * σ) := by
  have hcongr : shellMajorant σ = fun n : ℕ =>
      24 * (n : ℝ) ^ (-(2 * σ - 2)) + 2 * (n : ℝ) ^ (-(2 * σ)) := by
    funext n
    rcases n with _ | n
    · simp [shellMajorant, Real.zero_rpow (by linarith : -(2 * σ - 2) ≠ 0),
        Real.zero_rpow (by linarith : (2 - 2 * σ) ≠ 0),
        Real.zero_rpow (by linarith : -(2 * σ) ≠ 0)]
    · exact shellMajorant_succ σ n
  have hA : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 * σ - 2))) :=
    Real.summable_nat_rpow.2 (by linarith)
  have hB : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 * σ))) :=
    Real.summable_nat_rpow.2 (by linarith)
  rw [hcongr, Summable.tsum_add (hA.mul_left 24) (hB.mul_left 2),
    tsum_mul_left, tsum_mul_left, zetaSeries, zetaSeries]

/-- **Upper bound** `Z(σ) ≤ 24 R(2σ-2) + 2 R(2σ)` for `σ > 3/2`. -/
theorem epsteinZeta_le {σ : ℝ} (hσ : 3 / 2 < σ) :
    epsteinZeta σ ≤ 24 * zetaSeries (2 * σ - 2) + 2 * zetaSeries (2 * σ) := by
  have h0 : (0 : ℝ) ≤ σ := by linarith
  have hs := (summable_epsteinTerm_iff σ).2 hσ
  have hm := summable_shellMajorant_iff.2 hσ
  rw [epsteinZeta_eq_tsum_shellSum hs, ← tsum_shellMajorant hσ]
  exact Summable.tsum_le_tsum (shellSum_le h0)
    ((summable_iff_shellSum σ).1 hs) hm

/-- **Lower bound** `3^{-σ}(24 R(2σ-2) + 2 R(2σ)) ≤ Z(σ)` for `σ > 3/2`. -/
theorem le_epsteinZeta {σ : ℝ} (hσ : 3 / 2 < σ) :
    (3 : ℝ) ^ (-σ) * (24 * zetaSeries (2 * σ - 2) + 2 * zetaSeries (2 * σ)) ≤
      epsteinZeta σ := by
  have h0 : (0 : ℝ) ≤ σ := by linarith
  have hs := (summable_epsteinTerm_iff σ).2 hσ
  have hm := summable_shellMajorant_iff.2 hσ
  rw [epsteinZeta_eq_tsum_shellSum hs, ← tsum_shellMajorant hσ,
    ← tsum_mul_left]
  exact Summable.tsum_le_tsum (le_shellSum h0) (hm.mul_left _)
    ((summable_iff_shellSum σ).1 hs)

theorem zetaSeries_two : zetaSeries 2 = Real.pi ^ 2 / 6 := by
  rw [zetaSeries, ← hasSum_zeta_two.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
  norm_cast

theorem zetaSeries_four : zetaSeries 4 = Real.pi ^ 4 / 90 := by
  rw [zetaSeries, ← hasSum_zeta_four.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
  norm_cast

/-- **Two-sided closed-form bracket at `σ = 2`**:
`(4π² + π⁴/45)/9 ≤ Z(2) = Σ' |k|^{-4} ≤ 4π² + π⁴/45`. -/
theorem epsteinZeta_two_bounds :
    (4 * Real.pi ^ 2 + Real.pi ^ 4 / 45) / 9 ≤ epsteinZeta 2 ∧
      epsteinZeta 2 ≤ 4 * Real.pi ^ 2 + Real.pi ^ 4 / 45 := by
  have hu := epsteinZeta_le (σ := 2) (by norm_num)
  have hl := le_epsteinZeta (σ := 2) (by norm_num)
  have h2 : (2 : ℝ) * 2 - 2 = 2 := by norm_num
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h2, h4, zetaSeries_two, zetaSeries_four] at hu hl
  have h3 : (3 : ℝ) ^ (-(2 : ℝ)) = 1 / 9 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  rw [h3] at hl
  constructor
  · linarith
  · linarith

/-! ## Zeta forcing -/

/-- The `Hʳ` summand `|k|^{2r} |f_k|²` of a forcing amplitude `f`. -/
def sobolevTerm (r : ℝ) (f : (Fin 3 → ℤ) → ℝ) (k : Fin 3 → ℤ) : ℝ :=
  if k = 0 then 0 else ((normSqZ k : ℕ) : ℝ) ^ r * f k ^ 2

/-- **Zeta forcing in `Hʳ`.**  If `|f_k| = |k|^{-s}` for every `k ≠ 0`, the
`Hʳ` summands are exactly the Epstein summands at `σ = s - r`; hence the
squared `Hʳ` norm is `Z(s - r)`, finite **iff** `s - r > 3/2`. -/
theorem forcing_Hr_norm_sq (s r : ℝ) (f : (Fin 3 → ℤ) → ℝ)
    (hf : ∀ k, k ≠ 0 → |f k| = ((normSqZ k : ℕ) : ℝ) ^ (-s / 2)) :
    sobolevTerm r f = epsteinTerm (s - r) ∧
      (Summable (sobolevTerm r f) ↔ 3 / 2 < s - r) := by
  have heq : sobolevTerm r f = epsteinTerm (s - r) := by
    funext k
    unfold sobolevTerm epsteinTerm
    split_ifs with hk
    · rfl
    · have hpos : (0 : ℝ) < (normSqZ k : ℝ) := by
        exact_mod_cast one_le_normSqZ hk
      rw [← sq_abs, hf k hk, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
        ← Real.rpow_add hpos]
      congr 1
      push_cast
      ring
  exact ⟨heq, by rw [heq]; exact summable_epsteinTerm_iff _⟩

/-! ## Sharp two-sided norm constants and attainment witnesses -/

/-- Axis lattice witness `(n, 0, 0)` attaining `|k|² = ‖k‖_∞²`. -/
def axisWitness (n : ℕ) : Fin 3 → ℤ := ![(n : ℤ), 0, 0]

/-- Corner lattice witness `(n, n, n)` attaining `|k|² = 3 ‖k‖_∞²`. -/
def cornerWitness (n : ℕ) : Fin 3 → ℤ := ![(n : ℤ), (n : ℤ), (n : ℤ)]

theorem supNorm_axisWitness (n : ℕ) : supNorm (axisWitness n) = n := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [axisWitness]
  · have h := natAbs_le_supNorm (axisWitness n) 0
    simpa [axisWitness] using h

theorem normSqZ_axisWitness (n : ℕ) : normSqZ (axisWitness n) = n ^ 2 := by
  simp [normSqZ, axisWitness, Fin.sum_univ_three]

theorem supNorm_cornerWitness (n : ℕ) : supNorm (cornerWitness n) = n := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [cornerWitness]
  · have h := natAbs_le_supNorm (cornerWitness n) 0
    simpa [cornerWitness] using h

theorem normSqZ_cornerWitness (n : ℕ) : normSqZ (cornerWitness n) = 3 * n ^ 2 := by
  simp [normSqZ, cornerWitness, Fin.sum_univ_three]
  ring

theorem axisWitness_mem_shell (n : ℕ) : axisWitness n ∈ shell n :=
  (mem_shell _ _).2 (supNorm_axisWitness n)

theorem cornerWitness_mem_shell (n : ℕ) : cornerWitness n ∈ shell n :=
  (mem_shell _ _).2 (supNorm_cornerWitness n)

/-- The lower Euclidean-to-sup-norm ratio constant `1` is optimal (greatest). -/
theorem normSqZ_lower_constant_isGreatest :
    IsGreatest {c : ℝ | ∀ k : Fin 3 → ℤ, c * (supNorm k : ℝ) ^ 2 ≤ (normSqZ k : ℝ)} 1 := by
  refine ⟨?_, ?_⟩
  · intro k
    rw [one_mul]
    exact_mod_cast sq_supNorm_le_normSqZ k
  · intro c hc
    have h := hc (axisWitness 1)
    rw [supNorm_axisWitness, normSqZ_axisWitness] at h
    norm_num at h
    exact h

/-- The upper Euclidean-to-sup-norm ratio constant `3` is optimal (least). -/
theorem normSqZ_upper_constant_isLeast :
    IsLeast {C : ℝ | ∀ k : Fin 3 → ℤ, (normSqZ k : ℝ) ≤ C * (supNorm k : ℝ) ^ 2} 3 := by
  refine ⟨?_, ?_⟩
  · intro k
    exact_mod_cast normSqZ_le_three_sq_supNorm k
  · intro C hC
    have h := hC (cornerWitness 1)
    rw [supNorm_cornerWitness, normSqZ_cornerWitness] at h
    norm_num at h
    exact h

/-- On shell `n + 1`, the axis witness attains the per-mode upper bound `(n+1)^{-2σ}`. -/
theorem epsteinTerm_axisWitness (σ : ℝ) (n : ℕ) :
    epsteinTerm σ (axisWitness (n + 1)) = (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-σ) := by
  have hne : axisWitness (n + 1) ≠ 0 := by
    intro h
    have := congr_fun h 0
    simp [axisWitness] at this
  simp [epsteinTerm, hne, normSqZ_axisWitness]

/-- On shell `n + 1`, the corner witness attains the per-mode lower bound `3^{-σ}(n+1)^{-2σ}`. -/
theorem epsteinTerm_cornerWitness (σ : ℝ) (n : ℕ) :
    epsteinTerm σ (cornerWitness (n + 1)) =
      (3 : ℝ) ^ (-σ) * (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-σ) := by
  have hne : cornerWitness (n + 1) ≠ 0 := by
    intro h
    have := congr_fun h 0
    simp [cornerWitness] at this
  simp only [epsteinTerm, hne, if_false, normSqZ_cornerWitness, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_pow]
  rw [Real.mul_rpow (by norm_num) (by positivity)]

/-! ## Exact shell-1 stratification (`26 = 6 + 12 + 8`) and sharpened Epstein bracket -/

private def box1Vec (A : Finset (Fin 3)) (s : A → Bool) : Fin 3 → ℤ :=
  fun i => if h : i ∈ A then (if s ⟨i, h⟩ then 1 else -1) else 0

private def box1Equiv :
    (Σ A : Finset (Fin 3), (A → Bool)) ≃ {k : Fin 3 → ℤ // k ∈ boxZ 1} where
  toFun x := ⟨box1Vec x.1 x.2, by
    rw [mem_boxZ]
    refine Finset.sup_le fun i _ => ?_
    unfold box1Vec
    split_ifs <;> decide⟩
  invFun k := ⟨Finset.univ.filter fun i => k.1 i ≠ 0, fun i => decide (k.1 i.1 = 1)⟩
  left_inv := by
    rintro ⟨A, s⟩
    have hA : (Finset.univ.filter fun i => box1Vec A s i ≠ 0) = A := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, box1Vec]
      by_cases hi : i ∈ A
      · simp only [dif_pos hi, hi, iff_true]
        cases s ⟨i, hi⟩ <;> decide
      · simp [dif_neg hi, hi]
    refine Sigma.ext hA (heq_of_eqRec_eq ?_ rfl)
    funext ⟨i, hi⟩
    have hmem : i ∈ Finset.univ.filter fun j => box1Vec A s j ≠ 0 := hA.symm ▸ hi
    simp only [eqRec_heq_iff_heq]
    -- Direct coordinate equality after transporting along `hA`
    have heval : box1Vec A s i = if s ⟨i, hi⟩ then 1 else -1 := dif_pos hi
    cases hs : s ⟨i, hi⟩
    · simp [heval, hs]
    · simp [heval, hs]
  right_inv := by
    rintro ⟨k, hk⟩
    ext i
    have hle : (k i).natAbs ≤ 1 := le_trans (natAbs_le_supNorm k i) ((mem_boxZ k 1).1 hk)
    dsimp [box1Vec]
    by_cases h0 : k i = 0
    · simp [h0]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_pos h0]
      by_cases h1 : k i = 1
      · simp [h1]
      · have hm1 : k i = -1 := by omega
        simp [hm1]

private theorem normSqZ_box1Vec (A : Finset (Fin 3)) (s : A → Bool) :
    normSqZ (box1Vec A s) = A.card := by
  unfold normSqZ box1Vec
  have hterm : ∀ i : Fin 3,
      ((if h : i ∈ A then (if s ⟨i, h⟩ then (1 : ℤ) else -1) else 0).natAbs ^ 2) =
        if i ∈ A then 1 else 0 := by
    intro i
    by_cases hi : i ∈ A
    · simp only [dif_pos hi, if_pos hi]
      cases s ⟨i, hi⟩ <;> decide
    · simp [dif_neg hi, hi]
  simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem box1Vec_eq_zero_iff (A : Finset (Fin 3)) (s : A → Bool) :
    box1Vec A s = 0 ↔ A = ∅ := by
  constructor
  · intro h
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    have h0 := congr_fun h i
    simp only [box1Vec, dif_pos hi, Pi.zero_apply] at h0
    cases s ⟨i, hi⟩ <;> simp at h0
  · intro h
    subst h
    funext i
    simp [box1Vec]

/-- **Exact shell-1 evaluation**: `shell 1` splits into 6 axis modes (`|k|² = 1`),
12 edge-midpoint modes (`|k|² = 2`), and 8 corner modes (`|k|² = 3`), giving
`S₁(σ) = 6 + 12 · 2^{-σ} + 8 · 3^{-σ}` for every `σ : ℝ`. -/
theorem shellSum_one (σ : ℝ) :
    shellSum σ 1 = 6 + 12 * (2 : ℝ) ^ (-σ) + 8 * (3 : ℝ) ^ (-σ) := by
  have hbox : ∑ k ∈ boxZ 1, epsteinTerm σ k = shellSum σ 1 := by
    have hsub : boxZ 0 ⊆ boxZ 1 := fun k hk => by rw [mem_boxZ] at hk ⊢; omega
    have h1 : boxZ 1 = shell 1 ∪ boxZ 0 := by
      rw [shell_succ 0, Finset.sdiff_union_of_subset hsub]
    have hdisj : Disjoint (shell 1) (boxZ 0) := by
      rw [shell_succ 0]
      exact Finset.sdiff_disjoint
    have h0 : ∑ k ∈ boxZ 0, epsteinTerm σ k = 0 := by
      have : boxZ 0 = {0} := by
        ext k; simp [mem_boxZ, supNorm_eq_zero_iff]
      simp [this, epsteinTerm]
    rw [h1, Finset.sum_union hdisj, h0, add_zero, shellSum]
  rw [← hbox]
  have hsum : (∑ k ∈ boxZ 1, epsteinTerm σ k) =
      ∑ x : {k : Fin 3 → ℤ // k ∈ boxZ 1}, epsteinTerm σ x.1 :=
    (Finset.sum_coe_sort (boxZ 1) (epsteinTerm σ)).symm
  rw [hsum, ← Fintype.sum_equiv box1Equiv (fun x => epsteinTerm σ (box1Vec x.1 x.2))
    (fun k => epsteinTerm σ k.1) (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  have hinner : ∀ A : Finset (Fin 3),
      (∑ s : A → Bool, epsteinTerm σ (box1Vec A s)) =
        if A = ∅ then 0 else (2 : ℝ) ^ A.card * (A.card : ℝ) ^ (-σ) := by
    intro A
    by_cases hA : A = ∅
    · subst hA
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [epsteinTerm, box1Vec_eq_zero_iff]
    · have hconst : ∀ s : A → Bool,
          epsteinTerm σ (box1Vec A s) = (A.card : ℝ) ^ (-σ) := by
        intro s
        have hne : box1Vec A s ≠ 0 := by rwa [box1Vec_eq_zero_iff]
        simp [epsteinTerm, hne, normSqZ_box1Vec]
      simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe, nsmul_eq_mul, if_neg hA]
      push_cast
      rfl
  simp_rw [hinner]
  have hfib : (∑ A : Finset (Fin 3),
        if A = ∅ then (0 : ℝ) else (2 : ℝ) ^ A.card * (A.card : ℝ) ^ (-σ)) =
      ∑ r ∈ Finset.Icc 1 3,
        ∑ A ∈ (Finset.univ : Finset (Finset (Fin 3))).filter (fun A => A.card = r),
          (2 : ℝ) ^ r * (r : ℝ) ^ (-σ) := by
    have hsplit := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Finset (Fin 3))))
      (t := Finset.Icc 0 3)
      (g := Finset.card)
      (f := fun A : Finset (Fin 3) =>
        if A = ∅ then (0 : ℝ) else (2 : ℝ) ^ A.card * (A.card : ℝ) ^ (-σ))
      (fun A _ => Finset.mem_Icc.2 ⟨Nat.zero_le _, by
        calc A.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ A
          _ = 3 := by simp⟩)
    rw [← hsplit]
    have h01 : Finset.Icc 0 3 = insert 0 (Finset.Icc 1 3) := by decide
    rw [h01, Finset.sum_insert (by decide)]
    have hzero : ∑ A ∈ (Finset.univ : Finset (Finset (Fin 3))).filter (fun A => A.card = 0),
        (if A = ∅ then (0 : ℝ) else (2 : ℝ) ^ A.card * (A.card : ℝ) ^ (-σ)) = 0 := by
      refine Finset.sum_eq_zero fun A hA => ?_
      have hc : A.card = 0 := (Finset.mem_filter.1 hA).2
      rw [if_pos (Finset.card_eq_zero.1 hc)]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr0 : r ≠ 0 := by
      have := (Finset.mem_Icc.1 hr).1; omega
    refine Finset.sum_congr rfl fun A hA => ?_
    have hc : A.card = r := (Finset.mem_filter.1 hA).2
    have hAne : A ≠ ∅ := by
      intro h; subst h; simp at hc; exact hr0 hc.symm
    rw [if_neg hAne, hc]
  rw [hfib]
  have hcard : ∀ r, ((Finset.univ : Finset (Finset (Fin 3))).filter
      (fun A => A.card = r)).card = Nat.choose 3 r := by
    intro r
    have heq : (Finset.univ : Finset (Finset (Fin 3))).filter (fun A => A.card = r) =
        Finset.powersetCard r (Finset.univ : Finset (Fin 3)) := by
      ext A; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.sum_const, hcard, nsmul_eq_mul]
  have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num
  ring

/-- **Sharpened two-sided Epstein bracket** (peeling off `shell 1` exactly):
for `σ > 3/2`,
`S₁(σ) + 3^{-σ}(24(R(2σ-2)-1) + 2(R(2σ)-1)) ≤ Z(σ) ≤ S₁(σ) + 24(R(2σ-2)-1) + 2(R(2σ)-1)`,
where `S₁(σ) = 6 + 12 · 2^{-σ} + 8 · 3^{-σ}`. -/
theorem epsteinZeta_sharpened_bounds {σ : ℝ} (hσ : 3 / 2 < σ) :
    (6 + 12 * (2 : ℝ) ^ (-σ) + 8 * (3 : ℝ) ^ (-σ)) +
        (3 : ℝ) ^ (-σ) *
          (24 * (zetaSeries (2 * σ - 2) - 1) + 2 * (zetaSeries (2 * σ) - 1)) ≤
      epsteinZeta σ ∧
    epsteinZeta σ ≤
      (6 + 12 * (2 : ℝ) ^ (-σ) + 8 * (3 : ℝ) ^ (-σ)) +
        (24 * (zetaSeries (2 * σ - 2) - 1) + 2 * (zetaSeries (2 * σ) - 1)) := by
  have h0 : (0 : ℝ) ≤ σ := by linarith
  have hs := (summable_epsteinTerm_iff σ).2 hσ
  have hss := (summable_iff_shellSum σ).1 hs
  have hm := summable_shellMajorant_iff.2 hσ
  have hsplit_s : epsteinZeta σ = shellSum σ 1 + ∑' n, shellSum σ (n + 2) := by
    rw [epsteinZeta_eq_tsum_shellSum hs, ← hss.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, shellSum_zero]
  have hsplit_m : ∑' n, shellMajorant σ (n + 2) =
      24 * (zetaSeries (2 * σ - 2) - 1) + 2 * (zetaSeries (2 * σ) - 1) := by
    have hsum := hm.sum_add_tsum_nat_add 2
    rw [tsum_shellMajorant hσ] at hsum
    have h2 : ∑ i ∈ Finset.range 2, shellMajorant σ i = 26 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, shellMajorant,
        ↓reduceIte, Nat.one_ne_zero, Nat.cast_one, one_pow, Real.one_rpow, mul_one]
      norm_num
    linarith
  have hss2 : Summable (fun n => shellSum σ (n + 2)) :=
    (summable_nat_add_iff 2).2 hss
  have hm2 : Summable (fun n => shellMajorant σ (n + 2)) :=
    (summable_nat_add_iff 2).2 hm
  rw [hsplit_s, shellSum_one, ← hsplit_m]
  constructor
  · have hle : (3 : ℝ) ^ (-σ) * (∑' n, shellMajorant σ (n + 2)) ≤
        ∑' n, shellSum σ (n + 2) := by
      rw [← tsum_mul_left]
      exact Summable.tsum_le_tsum (fun n => le_shellSum h0 (n + 2)) (hm2.mul_left _) hss2
    linarith
  · have hle : (∑' n, shellSum σ (n + 2)) ≤ ∑' n, shellMajorant σ (n + 2) :=
      Summable.tsum_le_tsum (fun n => shellSum_le h0 (n + 2)) hss2 hm2
    linarith

/-- **Sharpened closed-form two-sided bracket at `σ = 2`**:
`(4π² + π⁴/45 + 63)/9 ≤ Z(2) ≤ 4π² + π⁴/45 - 145/9`,
tightening the coarse bracket `[4.63, 41.64]` to `[11.63, 25.53]` (2.66× narrower). -/
theorem epsteinZeta_two_sharpened_bounds :
    (4 * Real.pi ^ 2 + Real.pi ^ 4 / 45 + 63) / 9 ≤ epsteinZeta 2 ∧
      epsteinZeta 2 ≤ 4 * Real.pi ^ 2 + Real.pi ^ 4 / 45 - 145 / 9 := by
  obtain ⟨hl, hu⟩ := epsteinZeta_sharpened_bounds (σ := 2) (by norm_num)
  have h2 : (2 : ℝ) * 2 - 2 = 2 := by norm_num
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  have hp2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  have hp3 : (3 : ℝ) ^ (-(2 : ℝ)) = 1 / 9 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  rw [h2, h4, zetaSeries_two, zetaSeries_four, hp2, hp3] at hl hu
  constructor <;> linarith

/-- Strict improvement of `epsteinZeta_two_sharpened_bounds` over `epsteinZeta_two_bounds`
on both sides simultaneously. -/
theorem epsteinZeta_two_sharpened_strictly_tighter :
    (4 * Real.pi ^ 2 + Real.pi ^ 4 / 45) / 9 <
        (4 * Real.pi ^ 2 + Real.pi ^ 4 / 45 + 63) / 9 ∧
      4 * Real.pi ^ 2 + Real.pi ^ 4 / 45 - 145 / 9 <
        4 * Real.pi ^ 2 + Real.pi ^ 4 / 45 := by
  constructor <;> linarith

/-! ## GCD / coprime primitive-vector factorization (`Z_cubic(σ) = R(2σ) · Z_prim(σ)`) -/

/-- The coordinate GCD `gcd(|k₀|, |k₁|, |k₂|)` of a lattice vector `k ∈ ℤ³`. -/
def vecGcd (k : Fin 3 → ℤ) : ℕ :=
  Nat.gcd (k 0).natAbs (Nat.gcd (k 1).natAbs (k 2).natAbs)

/-- A lattice vector `k ∈ ℤ³` is **primitive** if `gcd(|k₀|, |k₁|, |k₂|) = 1`. -/
def IsPrimitive (k : Fin 3 → ℤ) : Prop := vecGcd k = 1

instance (k : Fin 3 → ℤ) : Decidable (IsPrimitive k) :=
  inferInstanceAs (Decidable (vecGcd k = 1))

/-- Positive natural scalar multiplication on `ℤ³`. -/
def scaleZ (d : ℕ) (k : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => (d : ℤ) * k i

theorem vecGcd_dvd (k : Fin 3 → ℤ) (i : Fin 3) : vecGcd k ∣ (k i).natAbs := by
  fin_cases i
  · exact Nat.gcd_dvd_left _ _
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

theorem dvd_vecGcd_iff (d : ℕ) (k : Fin 3 → ℤ) :
    d ∣ vecGcd k ↔ ∀ i : Fin 3, d ∣ (k i).natAbs := by
  constructor
  · intro hd i
    exact dvd_trans hd (vecGcd_dvd k i)
  · intro h
    exact Nat.dvd_gcd (h 0) (Nat.dvd_gcd (h 1) (h 2))

theorem vecGcd_eq_zero_iff (k : Fin 3 → ℤ) : vecGcd k = 0 ↔ k = 0 := by
  constructor
  · intro h
    funext i
    have hd := vecGcd_dvd k i
    rw [h, zero_dvd_iff, Int.natAbs_eq_zero] at hd
    exact hd
  · intro h
    subst h
    simp [vecGcd]

theorem vecGcd_pos_of_ne_zero {k : Fin 3 → ℤ} (hk : k ≠ 0) : 0 < vecGcd k :=
  Nat.pos_of_ne_zero fun h => hk ((vecGcd_eq_zero_iff k).1 h)

theorem ne_zero_of_isPrimitive {k : Fin 3 → ℤ} (hk : IsPrimitive k) : k ≠ 0 := by
  intro h
  rw [← vecGcd_eq_zero_iff] at h
  unfold IsPrimitive at hk
  omega

theorem vecGcd_scaleZ (d : ℕ) (k : Fin 3 → ℤ) :
    vecGcd (scaleZ d k) = d * vecGcd k := by
  simp only [vecGcd, scaleZ, Int.natAbs_mul, Int.natAbs_natCast]
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left]

theorem supNorm_scaleZ (d : ℕ) (k : Fin 3 → ℤ) :
    supNorm (scaleZ d k) = d * supNorm k := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    simp only [scaleZ, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left d (natAbs_le_supNorm k i)
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
      Finset.univ_nonempty (fun i => (k i).natAbs)
    rw [hi]
    have h := natAbs_le_supNorm (scaleZ d k) i
    simpa [scaleZ, Int.natAbs_mul, Int.natAbs_natCast] using h

theorem normSqZ_scaleZ (d : ℕ) (k : Fin 3 → ℤ) :
    normSqZ (scaleZ d k) = d ^ 2 * normSqZ k := by
  simp only [normSqZ, scaleZ, Int.natAbs_mul, Int.natAbs_natCast, mul_pow,
    Finset.mul_sum]

theorem epsteinTerm_scaleZ {d : ℕ} (hd : 0 < d) (σ : ℝ) (k : Fin 3 → ℤ) :
    epsteinTerm σ (scaleZ d k) = (d : ℝ) ^ (-(2 * σ)) * epsteinTerm σ k := by
  unfold epsteinTerm
  by_cases hk : k = 0
  · subst hk
    have hsc : scaleZ d 0 = 0 := by funext i; simp [scaleZ]
    simp [hsc]
  · have hsc : scaleZ d k ≠ 0 := by
      intro h
      have h0 : vecGcd (scaleZ d k) = 0 := (vecGcd_eq_zero_iff _).2 h
      rw [vecGcd_scaleZ] at h0
      have hg := vecGcd_pos_of_ne_zero hk
      nlinarith
    simp only [hk, hsc, if_false, normSqZ_scaleZ, Nat.cast_mul, Nat.cast_pow]
    rw [Real.mul_rpow (by positivity) (by positivity), sq_rpow_neg]

/-- The primitive direction `k / vecGcd k` of a nonzero lattice vector `k`. -/
def primitivePart (k : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => k i / (vecGcd k : ℤ)

theorem scaleZ_primitivePart {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    scaleZ (vecGcd k) (primitivePart k) = k := by
  funext i
  simp only [scaleZ, primitivePart]
  have hd : (vecGcd k : ℤ) ∣ k i := Int.natCast_dvd.2 (vecGcd_dvd k i)
  exact Int.mul_ediv_cancel' hd

theorem isPrimitive_primitivePart {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    IsPrimitive (primitivePart k) := by
  unfold IsPrimitive
  have h := vecGcd_scaleZ (vecGcd k) (primitivePart k)
  rw [scaleZ_primitivePart hk] at h
  have hpos := vecGcd_pos_of_ne_zero hk
  exact Nat.eq_of_mul_eq_mul_left hpos (by omega)

theorem scaleZ_ne_zero {d : ℕ} (hd : 0 < d) {p : Fin 3 → ℤ} (hp : p ≠ 0) :
    scaleZ d p ≠ 0 := by
  intro h
  have h0 : vecGcd (scaleZ d p) = 0 := (vecGcd_eq_zero_iff _).2 h
  rw [vecGcd_scaleZ] at h0
  have hg := vecGcd_pos_of_ne_zero hp
  nlinarith

/-- **Unique primitive factorization**: every nonzero `k ∈ ℤ³` factors uniquely as
`k = d · p` with `d ∈ ℕ+` and `p` primitive (`vecGcd p = 1`). -/
def primitiveEquiv :
    (ℕ+ × {p : Fin 3 → ℤ // IsPrimitive p}) ≃ {k : Fin 3 → ℤ // k ≠ 0} where
  toFun x := ⟨scaleZ x.1.1 x.2.1, scaleZ_ne_zero x.1.2 (ne_zero_of_isPrimitive x.2.2)⟩
  invFun k := ⟨⟨vecGcd k.1, vecGcd_pos_of_ne_zero k.2⟩,
    ⟨primitivePart k.1, isPrimitive_primitivePart k.2⟩⟩
  left_inv := by
    rintro ⟨⟨d, hd⟩, ⟨p, hp⟩⟩
    have hg : vecGcd (scaleZ d p) = d := by
      rw [vecGcd_scaleZ, hp, mul_one]
    ext
    · exact hg
    · simp only [primitivePart, hg, scaleZ]
      have hd0 : (d : ℤ) ≠ 0 := by positivity
      exact Int.mul_ediv_cancel_left _ hd0
  right_inv := by
    rintro ⟨k, hk⟩
    ext i
    exact congr_fun (scaleZ_primitivePart hk) i

/-- Primitive vectors on sup-norm shell `n`. -/
def primitiveShell (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (shell n).filter fun k => IsPrimitive k

/-- Primitive vectors in `boxZ N`. -/
def primitiveBox (N : ℕ) : Finset (Fin 3 → ℤ) :=
  (boxZ N).filter fun k => IsPrimitive k

/-- The primitive shell sum `P_n(σ) = Σ_{‖p‖_∞ = n, gcd(p) = 1} |p|^{-2σ}`. -/
def primitiveShellSum (σ : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ primitiveShell n, epsteinTerm σ p

/-- The primitive cubic-lattice Epstein zeta function `Z_prim(σ) = Σ'_{gcd(p) = 1} |p|^{-2σ}`. -/
def epsteinPrimitiveZeta (σ : ℝ) : ℝ :=
  ∑' k : Fin 3 → ℤ, if IsPrimitive k then epsteinTerm σ k else 0

/-- **Finite-shell Dirichlet convolution**: for every shell `n ≥ 1`,
`S_n(σ) = Σ_{d ∣ n} d^{-2σ} P_{n/d}(σ)`. -/
theorem shellSum_eq_sum_divisors_primitiveShellSum (σ : ℝ) {n : ℕ} (hn : 0 < n) :
    shellSum σ n = ∑ d ∈ n.divisors, (d : ℝ) ^ (-(2 * σ)) * primitiveShellSum σ (n / d) := by
  unfold shellSum
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := shell n) (t := n.divisors) (g := vecGcd) (f := epsteinTerm σ)
    (fun k hk => by
      have hs : supNorm k = n := (mem_shell k n).1 hk
      have hk0 : k ≠ 0 := by intro h; rw [← supNorm_eq_zero_iff] at h; omega
      refine Nat.mem_divisors.2 ⟨?_, hn.ne'⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
        Finset.univ_nonempty (fun i => (k i).natAbs)
      rw [← hs, hi]
      exact vecGcd_dvd k i)
  rw [← hfib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  rw [primitiveShellSum, Finset.mul_sum]
  refine Finset.sum_bij' (fun k _ => primitivePart k) (fun p _ => scaleZ d p) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hkm := (Finset.mem_filter.1 hk).1
    have hkg : vecGcd k = d := (Finset.mem_filter.1 hk).2
    have hks : supNorm k = n := (mem_shell k n).1 hkm
    have hk0 : k ≠ 0 := by intro h; rw [← supNorm_eq_zero_iff] at h; omega
    refine Finset.mem_filter.2 ⟨(mem_shell _ _).2 ?_, isPrimitive_primitivePart hk0⟩
    have hsup := supNorm_scaleZ (vecGcd k) (primitivePart k)
    rw [scaleZ_primitivePart hk0, hks, hkg] at hsup
    exact Nat.eq_div_of_mul_eq_right hd_pos.ne' hsup.symm
  · intro p hp
    have hpm := (Finset.mem_filter.1 hp).1
    have hpp : IsPrimitive p := (Finset.mem_filter.1 hp).2
    have hps : supNorm p = n / d := (mem_shell p _).1 hpm
    refine Finset.mem_filter.2 ⟨(mem_shell _ _).2 ?_, ?_⟩
    · rw [supNorm_scaleZ, hps, Nat.mul_div_cancel' hd_dvd]
    · rw [vecGcd_scaleZ, hpp, mul_one]
  · intro k hk
    have hkm := (Finset.mem_filter.1 hk).1
    have hkg : vecGcd k = d := (Finset.mem_filter.1 hk).2
    have hks : supNorm k = n := (mem_shell k n).1 hkm
    have hk0 : k ≠ 0 := by intro h; rw [← supNorm_eq_zero_iff] at h; omega
    rw [← hkg]
    exact scaleZ_primitivePart hk0
  · intro p hp
    have hpp : IsPrimitive p := (Finset.mem_filter.1 hp).2
    have hg : vecGcd (scaleZ d p) = d := by rw [vecGcd_scaleZ, hpp, mul_one]
    funext i
    simp only [primitivePart, hg, scaleZ]
    have hd0 : (d : ℤ) ≠ 0 := by positivity
    exact Int.mul_ediv_cancel_left _ hd0
  · intro k hk
    have hkm := (Finset.mem_filter.1 hk).1
    have hkg : vecGcd k = d := (Finset.mem_filter.1 hk).2
    have hks : supNorm k = n := (mem_shell k n).1 hkm
    have hk0 : k ≠ 0 := by intro h; rw [← supNorm_eq_zero_iff] at h; omega
    conv_lhs => rw [← scaleZ_primitivePart hk0, hkg]
    exact epsteinTerm_scaleZ hd_pos σ (primitivePart k)

/-- **Finite-box primitive factorization**:
`Σ_{k ∈ boxZ N} |k|^{-2σ} = Σ_{d=1}^N d^{-2σ} Σ_{p ∈ primitiveBox (N/d)} |p|^{-2σ}`. -/
theorem boxSum_eq_sum_primitiveBox (σ : ℝ) (N : ℕ) :
    (∑ k ∈ boxZ N, epsteinTerm σ k) =
      ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(2 * σ)) *
        ∑ p ∈ primitiveBox (N / d), epsteinTerm σ p := by
  have hzero : (∑ k ∈ boxZ N, epsteinTerm σ k) =
      ∑ k ∈ (boxZ N).erase 0, epsteinTerm σ k := by
    have h0 : (0 : Fin 3 → ℤ) ∈ boxZ N := by rw [mem_boxZ]; simp [supNorm]
    rw [← Finset.add_sum_erase _ _ h0]
    simp [epsteinTerm]
  rw [hzero]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (boxZ N).erase 0) (t := Finset.Icc 1 N) (g := vecGcd) (f := epsteinTerm σ)
    (fun k hk => by
      have hk0 : k ≠ 0 := (Finset.mem_erase.1 hk).1
      have hkle : supNorm k ≤ N := (mem_boxZ k N).1 (Finset.mem_erase.1 hk).2
      refine Finset.mem_Icc.2 ⟨vecGcd_pos_of_ne_zero hk0, ?_⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
        Finset.univ_nonempty (fun i => (k i).natAbs)
      have hpos_sup : 0 < (k i).natAbs := by
        rw [← hi]
        exact Nat.pos_of_ne_zero fun h => hk0 ((supNorm_eq_zero_iff k).1 h)
      exact le_trans (Nat.le_of_dvd hpos_sup (vecGcd_dvd k i)) (hi ▸ hkle))
  rw [← hfib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : 0 < d := (Finset.mem_Icc.1 hd).1
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun k _ => primitivePart k) (fun p _ => scaleZ d p) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hke := (Finset.mem_filter.1 hk).1
    have hkg : vecGcd k = d := (Finset.mem_filter.1 hk).2
    have hk0 : k ≠ 0 := (Finset.mem_erase.1 hke).1
    have hkle : supNorm k ≤ N := (mem_boxZ k N).1 (Finset.mem_erase.1 hke).2
    refine Finset.mem_filter.2 ⟨(mem_boxZ _ _).2 ?_, isPrimitive_primitivePart hk0⟩
    have hsup := supNorm_scaleZ (vecGcd k) (primitivePart k)
    rw [scaleZ_primitivePart hk0, hkg] at hsup
    rw [Nat.le_div_iff_mul_le hd_pos, mul_comm, ← hsup]
    exact hkle
  · intro p hp
    have hpm := (Finset.mem_filter.1 hp).1
    have hpp : IsPrimitive p := (Finset.mem_filter.1 hp).2
    have hple : supNorm p ≤ N / d := (mem_boxZ p _).1 hpm
    refine Finset.mem_filter.2 ⟨Finset.mem_erase.2
      ⟨scaleZ_ne_zero hd_pos (ne_zero_of_isPrimitive hpp), (mem_boxZ _ _).2 ?_⟩, ?_⟩
    · rw [supNorm_scaleZ]
      calc d * supNorm p ≤ d * (N / d) := Nat.mul_le_mul_left d hple
        _ ≤ N := Nat.mul_div_le N d
    · rw [vecGcd_scaleZ, hpp, mul_one]
  · intro k hk
    have hke := (Finset.mem_filter.1 hk).1
    have hkg : vecGcd k = d := (Finset.mem_filter.1 hk).2
    have hk0 : k ≠ 0 := (Finset.mem_erase.1 hke).1
    rw [← hkg]
    exact scaleZ_primitivePart hk0
  · intro p hp
    have hpp : IsPrimitive p := (Finset.mem_filter.1 hp).2
    have hg : vecGcd (scaleZ d p) = d := by rw [vecGcd_scaleZ, hpp, mul_one]
    funext i
    simp only [primitivePart, hg, scaleZ]
    have hd0 : (d : ℤ) ≠ 0 := by positivity
    exact Int.mul_ediv_cancel_left _ hd0
  · intro k hk
    have hke := (Finset.mem_filter.1 hk).1
    have hkg : vecGcd k = d := (Finset.mem_filter.1 hk).2
    have hk0 : k ≠ 0 := (Finset.mem_erase.1 hke).1
    conv_lhs => rw [← scaleZ_primitivePart hk0, hkg]
    exact epsteinTerm_scaleZ hd_pos σ (primitivePart k)

/-- **Two-sided finite-shell primitive factorization sandwich**:
`Σ_{k ∈ boxZ N} |k|^{-2σ} ≤ (Σ_{d=1}^N d^{-2σ}) · (Σ_{p ∈ primBox N} |p|^{-2σ}) ≤ Σ_{k ∈ boxZ (N²)} |k|^{-2σ}`,
with **exact equality on both sides attained at `N = 1`**. -/
theorem box_epstein_primitive_sandwich (σ : ℝ) (N : ℕ) :
    (∑ k ∈ boxZ N, epsteinTerm σ k) ≤
      (∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(2 * σ))) *
        (∑ p ∈ primitiveBox N, epsteinTerm σ p) ∧
    (∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(2 * σ))) *
        (∑ p ∈ primitiveBox N, epsteinTerm σ p) ≤
      ∑ k ∈ boxZ (N * N), epsteinTerm σ k := by
  constructor
  · rw [boxSum_eq_sum_primitiveBox σ N, Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    have hsub : primitiveBox (N / d) ⊆ primitiveBox N := by
      intro p hp
      refine Finset.mem_filter.2 ⟨(mem_boxZ _ _).2 ?_, (Finset.mem_filter.1 hp).2⟩
      exact le_trans ((mem_boxZ _ _).1 (Finset.mem_filter.1 hp).1) (Nat.div_le_self N d)
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => epsteinTerm_nonneg σ p)
      (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  · rw [boxSum_eq_sum_primitiveBox σ (N * N), Finset.sum_mul]
    have hIcc : Finset.Icc 1 N ⊆ Finset.Icc 1 (N * N) := by
      intro d hd
      have h1 := (Finset.mem_Icc.1 hd).1
      have h2 := (Finset.mem_Icc.1 hd).2
      exact Finset.mem_Icc.2 ⟨h1, le_trans h2 (Nat.le_mul_self N)⟩
    calc (∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(2 * σ)) *
            ∑ p ∈ primitiveBox N, epsteinTerm σ p)
        ≤ ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-(2 * σ)) *
            ∑ p ∈ primitiveBox ((N * N) / d), epsteinTerm σ p := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_pos : 0 < d := (Finset.mem_Icc.1 hd).1
          have hd_le : d ≤ N := (Finset.mem_Icc.1 hd).2
          have hsub : primitiveBox N ⊆ primitiveBox ((N * N) / d) := by
            intro p hp
            refine Finset.mem_filter.2 ⟨(mem_boxZ _ _).2 ?_, (Finset.mem_filter.1 hp).2⟩
            have hle : N ≤ (N * N) / d := by
              rw [Nat.le_div_iff_mul_le hd_pos]
              exact Nat.mul_le_mul_left N hd_le
            exact le_trans ((mem_boxZ _ _).1 (Finset.mem_filter.1 hp).1) hle
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => epsteinTerm_nonneg σ p)
            (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      _ ≤ ∑ d ∈ Finset.Icc 1 (N * N), (d : ℝ) ^ (-(2 * σ)) *
            ∑ p ∈ primitiveBox ((N * N) / d), epsteinTerm σ p := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hIcc fun d _ _ => ?_
          exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
            (Finset.sum_nonneg fun p _ => epsteinTerm_nonneg σ p)

/-- Attainment witness for `box_epstein_primitive_sandwich`: at `N = 1`, both inequalities
are exact equalities. -/
theorem box_epstein_primitive_sandwich_attained_one (σ : ℝ) :
    (∑ k ∈ boxZ 1, epsteinTerm σ k) =
      (∑ d ∈ Finset.Icc 1 1, (d : ℝ) ^ (-(2 * σ))) *
        (∑ p ∈ primitiveBox 1, epsteinTerm σ p) ∧
    (∑ d ∈ Finset.Icc 1 1, (d : ℝ) ^ (-(2 * σ))) *
        (∑ p ∈ primitiveBox 1, epsteinTerm σ p) =
      ∑ k ∈ boxZ (1 * 1), epsteinTerm σ k := by
  have ⟨hl, hu⟩ := box_epstein_primitive_sandwich σ 1
  simp only [Nat.mul_one] at hu ⊢
  exact ⟨le_antisymm hl hu, (le_antisymm hl hu).symm⟩

/-- **Exact infinite-series primitive factorization**: for every `σ > 3/2`,
`Z(σ) = R(2σ) · Z_prim(σ)`. -/
theorem epsteinZeta_eq_zetaSeries_mul_primitive {σ : ℝ} (hσ : 3 / 2 < σ) :
    epsteinZeta σ = zetaSeries (2 * σ) * epsteinPrimitiveZeta σ := by
  have hs : Summable (epsteinTerm σ) := (summable_epsteinTerm_iff σ).2 hσ
  have hz : Summable (fun d : ℕ+ => ((d : ℕ) : ℝ) ^ (-(2 * σ))) := by
    have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 * σ))) :=
      Real.summable_nat_rpow.2 (by linarith)
    exact hnat.comp_injective Subtype.val_injective
  have hp : Summable (fun p : {k : Fin 3 → ℤ // IsPrimitive k} => epsteinTerm σ p.1) :=
    hs.comp_injective Subtype.val_injective
  have hprod : Summable (fun x : ℕ+ × {k : Fin 3 → ℤ // IsPrimitive k} =>
      ((x.1 : ℕ) : ℝ) ^ (-(2 * σ)) * epsteinTerm σ x.2.1) :=
    Summable.mul_of_nonneg hz hp (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun _ => epsteinTerm_nonneg σ _)
  have hZ : epsteinZeta σ = ∑' k : {k : Fin 3 → ℤ // k ≠ 0}, epsteinTerm σ k.1 := by
    unfold epsteinZeta
    rw [← tsum_subtype_eq_of_support_subset (s := {k : Fin 3 → ℤ | k ≠ 0})]
    intro k hk
    simp only [Function.mem_support, Set.mem_setOf_eq] at hk ⊢
    intro h0
    subst h0
    exact hk (by simp [epsteinTerm])
  have hprim : epsteinPrimitiveZeta σ =
      ∑' p : {k : Fin 3 → ℤ // IsPrimitive k}, epsteinTerm σ p.1 := by
    unfold epsteinPrimitiveZeta
    rw [← tsum_subtype_eq_of_support_subset (s := {k : Fin 3 → ℤ | IsPrimitive k})
      (f := fun k => if IsPrimitive k then epsteinTerm σ k else 0)]
    · refine tsum_congr fun p => by simp [p.2]
    · intro k hk
      simp only [Function.mem_support, Set.mem_setOf_eq] at hk ⊢
      by_contra hnot
      exact hk (by simp [hnot])
  have hzeta : zetaSeries (2 * σ) = ∑' d : ℕ+, ((d : ℕ) : ℝ) ^ (-(2 * σ)) := by
    unfold zetaSeries
    have h0 : ((0 : ℕ) : ℝ) ^ (-(2 * σ)) = 0 := by
      simp [Real.zero_rpow (by linarith : -(2 * σ) ≠ 0)]
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | 0 < n})]
    · rfl
    · intro n hn
      simp only [Function.mem_support, Set.mem_setOf_eq] at hn ⊢
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact absurd h0 hn
      · exact hpos
  rw [hZ, hzeta, hprim, ← primitiveEquiv.tsum_eq]
  have hcongr : (fun x : ℕ+ × {p : Fin 3 → ℤ // IsPrimitive p} =>
      epsteinTerm σ (primitiveEquiv x).1) =
      (fun x => ((x.1 : ℕ) : ℝ) ^ (-(2 * σ)) * epsteinTerm σ x.2.1) := by
    funext ⟨d, p⟩
    exact epsteinTerm_scaleZ d.2 σ p.1
  rw [hcongr, tsum_mul_tsum hz hp hprod]

end Navier.ZetaForcing
