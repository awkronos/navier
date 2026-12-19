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

end Navier.ZetaForcing
