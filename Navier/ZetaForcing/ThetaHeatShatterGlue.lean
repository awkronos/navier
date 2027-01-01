import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Navier.ZetaForcing.EpsteinZeta

/-!
# Cubic-lattice theta-heat tail sandwich and arbitrary-modulus shatter/peel/chart/glue

This module sharpens the cubic-lattice Epstein-zeta / theta-heat forcing layer of
`Navier.ZetaForcing` with two-sided bounds, exact attainment witnesses, and
arbitrary-modulus lattice decompositions:

1. **Two-sided `gaussianThetaTail` sandwich, sharp constant `2`, and decay ratio → 1**:
   - `jacobiTheta3 t = gaussianThetaTrunc t N + gaussianThetaTail t N` (`t > 0`)
   - `gaussianThetaTailLo t N ≤ gaussianThetaTail t N ≤ gaussianThetaTailHi t N`, where
     `gaussianThetaTailLo t N = 2 e^{-π t (N+1)²}` and
     `gaussianThetaTailHi t N = 2 e^{-π t (N+1)²} / (1 - e^{-π t (2N+3)})`.
   - `tendsto_gaussianThetaTailRatio_atTop`: `gaussianThetaTail t N / gaussianThetaTailLo t N → 1`
     as `N → ∞` (for every `t > 0`), and also as `t → ∞` for fixed `N`.
   - `gaussianThetaTail_lower_constant_isGreatest` / `gaussianThetaTail_upper_constant_isLeast`:
     the constant `2` is optimal on **both** sides.
   - `jacobiTheta3_modular`: Poisson modular inversion `θ₃(1/t) = √t · θ₃(t)` via Mathlib's
     Gaussian Poisson summation, plus the `t = 1` optimal-switch two-sided bracket.
   - `cubicTheta3_eq_tsum_normSqZ` & `cubicTheta3_modular`: exact 3D cubic-lattice heat trace
     `θ₃(t)³ = Σ'_{k ∈ ℤ³} exp(-π t |k|²)` and `θ₃(1/t)³ = t^{3/2} θ₃(t)³`.

2. **Arbitrary-modulus `M ≥ 1` lattice shattering, peeling, charting, and gluing**
   (zero mod-8 restriction):
   - `modChart M : (Fin 3 → ℤ) → (Fin 3 → ZMod M)` shatters any finite mode set `S` into `M³`
     residue fibers with exact gluing conservation (`glue_sum_fibers`, `shatter_card_eq`) and
     exact uniform equidistribution `q³` per chart on `[0, qM)³` (`card_residueFiber_periodBox`).
   - `modChart_eq_zero_iff_dvd_vecGcd`: exact bridge between zero-residue charts and coordinate
     GCD (`modChart M k = 0 ↔ M ∣ vecGcd k`).
   - `zeroFiberEpstein_eq` & `peeledEpstein_eq`: for every `M ≥ 1` and `σ > 3/2`,
     `Z_zero(M, σ) = M^{-2σ} Z(σ)` and `Z_peeled(M, σ) = (1 - M^{-2σ}) Z(σ)`, with sharp
     two-sided fraction bounds `0 ≤ 1 - M^{-2σ} < 1` (attained at `M = 1`, approaching `1` as
     `M → ∞`).
   - Shell-level peeling (`peeledShellSum`): whenever `¬ M ∣ n`, 100% of `shell n` survives
     (`peeledShellSum M σ n = shellSum σ n`, attaining ratio `1`); whenever `n = M * m`,
     `peeledShellSum M σ (M * m) = shellSum σ (M * m) - M^{-2σ} shellSum σ m`.
   - CRT multi-modulus charting & gluing (`crtChartEquiv`, `crt_glue_sum_fibers`) for any
     coprime `M₁, M₂ ≥ 1`, witnessed concretely for non-mod-8 moduli `M = 3, 5, 7, 15`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Filter Topology

namespace Navier.ZetaForcing

/-! ## 1. Jacobi theta, two-sided `gaussianThetaTail` sandwich, and ratio → 1 -/

/-- The 1D Jacobi theta nullvalue `θ₃(t) = Σ'_{n ∈ ℤ} exp(-π t n²)`. -/
def jacobiTheta3 (t : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-Real.pi * t * (n : ℝ) ^ 2)

/-- The `N`-th symmetric truncation `1 + 2 Σ_{m=0}^{N-1} exp(-π t (m+1)²)` of `θ₃(t)`. -/
def gaussianThetaTrunc (t : ℝ) (N : ℕ) : ℝ :=
  1 + 2 * ∑ m ∈ Finset.range N, Real.exp (-Real.pi * t * ((m : ℝ) + 1) ^ 2)

/-- The exact symmetric tail `2 Σ'_{m ≥ 0} exp(-π t (m + N + 1)²)` of `θ₃(t)`. -/
def gaussianThetaTail (t : ℝ) (N : ℕ) : ℝ :=
  2 * ∑' m : ℕ, Real.exp (-Real.pi * t * ((m : ℝ) + (N : ℝ) + 1) ^ 2)

/-- Sharp lower tail witness: the leading unpaired mode pair `2 exp(-π t (N+1)²)`. -/
def gaussianThetaTailLo (t : ℝ) (N : ℕ) : ℝ :=
  2 * Real.exp (-Real.pi * t * ((N : ℝ) + 1) ^ 2)

/-- Sharp upper tail witness: geometric envelope `2 exp(-π t (N+1)²) / (1 - exp(-π t (2N+3)))`. -/
def gaussianThetaTailHi (t : ℝ) (N : ℕ) : ℝ :=
  2 * Real.exp (-Real.pi * t * ((N : ℝ) + 1) ^ 2) /
    (1 - Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3)))

/-- The dimensionless tail ratio `gaussianThetaTail t N / gaussianThetaTailLo t N`. -/
def gaussianThetaTailRatio (t : ℝ) (N : ℕ) : ℝ :=
  gaussianThetaTail t N / gaussianThetaTailLo t N

theorem exp_neg_pi_mul_lt_one {t : ℝ} (ht : 0 < t) :
    Real.exp (-Real.pi * t) < 1 := by
  rw [Real.exp_lt_one_iff]
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

theorem gaussianThetaTail_summable {t : ℝ} (ht : 0 < t) (N : ℕ) :
    Summable fun m : ℕ => Real.exp (-Real.pi * t * ((m : ℝ) + (N : ℝ) + 1) ^ 2) := by
  set q : ℝ := Real.exp (-Real.pi * t) with hq
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := exp_neg_pi_mul_lt_one ht
  have hle : ∀ m : ℕ, Real.exp (-Real.pi * t * ((m : ℝ) + (N : ℝ) + 1) ^ 2) ≤
      q ^ (m + N + 1) := by
    intro m
    have harg : -Real.pi * t * ((m : ℝ) + (N : ℝ) + 1) ^ 2 =
        (((m + N + 1 : ℕ) ^ 2 : ℕ) : ℝ) * (-Real.pi * t) := by
      push_cast; ring
    rw [harg, Real.exp_nat_mul, ← hq]
    exact pow_le_pow_of_le_one hq0 hq1.le (by rw [pow_two]; exact Nat.le_mul_self _)
  have hmg : Summable fun m : ℕ => q ^ (m + N + 1) := by
    have := (summable_geometric_of_lt_one hq0 hq1).mul_left (q ^ (N + 1))
    refine this.congr fun m => ?_
    show q ^ (N + 1) * q ^ m = q ^ (m + N + 1)
    rw [← pow_add]
    congr 1
    omega
  exact Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hle hmg

private theorem jacobiTheta3_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => Real.exp (-Real.pi * t * (n : ℝ) ^ 2))
      (1 + 2 * ∑' m : ℕ, Real.exp (-Real.pi * t * ((m : ℝ) + 1) ^ 2)) := by
  have hnat : Summable fun m : ℕ => Real.exp (-Real.pi * t * ((m : ℝ) + 1) ^ 2) := by
    simpa using gaussianThetaTail_summable ht 0
  set S : ℝ := ∑' m : ℕ, Real.exp (-Real.pi * t * ((m : ℝ) + 1) ^ 2)
  have h0 : HasSum (fun n : ℤ => if n = 0 then Real.exp (-Real.pi * t * (n : ℝ) ^ 2) else 0) 1 := by
    have heq : (fun n : ℤ => if n = 0 then Real.exp (-Real.pi * t * (n : ℝ) ^ 2) else 0) =
        fun n : ℤ => if n = 0 then (1 : ℝ) else 0 := by
      funext n
      by_cases hn : n = 0 <;> simp [hn]
    rw [heq]
    exact hasSum_ite_eq (0 : ℤ) (1 : ℝ)
  have hpos : HasSum
      (fun n : ℤ => if (0 : ℤ) < n then Real.exp (-Real.pi * t * (n : ℝ) ^ 2) else 0) S := by
    let g : ℕ → ℤ := fun m => ((m + 1 : ℕ) : ℤ)
    have hginj : Function.Injective g := fun a b h => by dsimp [g] at h; omega
    have hrange : ∀ n : ℤ, n ∉ Set.range g →
        (if (0 : ℤ) < n then Real.exp (-Real.pi * t * (n : ℝ) ^ 2) else 0) = 0 := by
      intro n hn
      have hle : ¬ (0 : ℤ) < n := by
        intro hgt
        apply hn
        refine ⟨n.toNat - 1, ?_⟩
        dsimp [g]
        omega
      simp [hle]
    rw [← Function.Injective.hasSum_iff hginj hrange]
    refine hnat.hasSum.congr_fun fun m => ?_
    change (if (0 : ℤ) < g m then Real.exp (-Real.pi * t * (g m : ℝ) ^ 2) else 0) =
      Real.exp (-Real.pi * t * ((m : ℝ) + 1) ^ 2)
    have hgt : (0 : ℤ) < g m := by dsimp [g]; omega
    rw [if_pos hgt]
    dsimp [g]
    congr 1; push_cast; ring
  have hneg : HasSum
      (fun n : ℤ => if n < (0 : ℤ) then Real.exp (-Real.pi * t * (n : ℝ) ^ 2) else 0) S := by
    let g : ℕ → ℤ := fun m => -((m + 1 : ℕ) : ℤ)
    have hginj : Function.Injective g := fun a b h => by dsimp [g] at h; omega
    have hrange : ∀ n : ℤ, n ∉ Set.range g →
        (if n < (0 : ℤ) then Real.exp (-Real.pi * t * (n : ℝ) ^ 2) else 0) = 0 := by
      intro n hn
      have hge : ¬ n < (0 : ℤ) := by
        intro hlt
        apply hn
        refine ⟨n.natAbs - 1, ?_⟩
        dsimp [g]
        have hnat_eq : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)
        have hpos : 1 ≤ n.natAbs := by omega
        omega
      simp [hge]
    rw [← Function.Injective.hasSum_iff hginj hrange]
    refine hnat.hasSum.congr_fun fun m => ?_
    change (if g m < (0 : ℤ) then Real.exp (-Real.pi * t * (g m : ℝ) ^ 2) else 0) =
      Real.exp (-Real.pi * t * ((m : ℝ) + 1) ^ 2)
    have hlt : g m < (0 : ℤ) := by dsimp [g]; omega
    rw [if_pos hlt]
    dsimp [g]
    congr 1; push_cast; ring
  have hadd := h0.add (hpos.add hneg)
  have hsum_eq : (1 : ℝ) + (S + S) = 1 + 2 * S := by ring
  rw [hsum_eq] at hadd
  refine hadd.congr_fun fun n => ?_
  rcases lt_trichotomy n (0 : ℤ) with hlt | rfl | hgt
  · have hne : n ≠ 0 := ne_of_lt hlt
    have hng : ¬ (0 : ℤ) < n := not_lt.2 (le_of_lt hlt)
    simp [hlt, hne, hng]
  · simp
  · have hne : n ≠ 0 := ne_of_gt hgt
    have hnl : ¬ n < (0 : ℤ) := not_lt.2 (le_of_lt hgt)
    simp [hgt, hne, hnl]

theorem jacobiTheta3_summable {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ => Real.exp (-Real.pi * t * (n : ℝ) ^ 2) :=
  (jacobiTheta3_hasSum ht).summable

theorem jacobiTheta3_eq_one_add_two_tsum {t : ℝ} (ht : 0 < t) :
    jacobiTheta3 t = 1 + 2 * ∑' m : ℕ, Real.exp (-Real.pi * t * ((m : ℝ) + 1) ^ 2) :=
  (jacobiTheta3_hasSum ht).tsum_eq

/-- Exact decomposition `θ₃(t) = gaussianThetaTrunc t N + gaussianThetaTail t N`. -/
theorem jacobiTheta3_eq_trunc_add_tail {t : ℝ} (ht : 0 < t) (N : ℕ) :
    jacobiTheta3 t = gaussianThetaTrunc t N + gaussianThetaTail t N := by
  have hs : Summable fun m : ℕ => Real.exp (-Real.pi * t * ((m : ℝ) + 1) ^ 2) := by
    simpa using gaussianThetaTail_summable ht 0
  rw [jacobiTheta3_eq_one_add_two_tsum ht, gaussianThetaTrunc, gaussianThetaTail]
  have hsplit := hs.sum_add_tsum_nat_add N
  have hshift : (∑' m : ℕ, Real.exp (-Real.pi * t * (((m + N : ℕ) : ℝ) + 1) ^ 2)) =
      ∑' m : ℕ, Real.exp (-Real.pi * t * ((m : ℝ) + (N : ℝ) + 1) ^ 2) := by
    refine tsum_congr fun m => ?_
    push_cast; ring_nf
  rw [hshift] at hsplit
  linarith

theorem sq_shift_ge_linear (N m : ℕ) :
    ((N : ℝ) + 1) ^ 2 + (2 * (N : ℝ) + 3) * (m : ℝ) ≤ ((m : ℝ) + (N : ℝ) + 1) ^ 2 := by
  have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [pow_two]
    exact_mod_cast Nat.le_mul_self m
  nlinarith

theorem gaussianThetaTail_term_le_geom {t : ℝ} (ht : 0 < t) (N m : ℕ) :
    Real.exp (-Real.pi * t * ((m : ℝ) + (N : ℝ) + 1) ^ 2) ≤
      Real.exp (-Real.pi * t * ((N : ℝ) + 1) ^ 2) *
        (Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3))) ^ m := by
  have hpi : -Real.pi * t ≤ 0 := by nlinarith [Real.pi_pos, ht]
  have h1 : Real.exp (-Real.pi * t * ((m : ℝ) + (N : ℝ) + 1) ^ 2) ≤
      Real.exp (-Real.pi * t * (((N : ℝ) + 1) ^ 2 + (2 * (N : ℝ) + 3) * m)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (sq_shift_ge_linear N m) hpi)
  have h3 : Real.exp (-Real.pi * t * ((2 * (N : ℝ) + 3) * m)) =
      (Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3))) ^ m := by
    have harg : -Real.pi * t * ((2 * (N : ℝ) + 3) * m) =
        ((m : ℕ) : ℝ) * (-Real.pi * t * (2 * (N : ℝ) + 3)) := by ring
    rw [harg, Real.exp_nat_mul]
  calc Real.exp (-Real.pi * t * ((m : ℝ) + (N : ℝ) + 1) ^ 2)
      ≤ Real.exp (-Real.pi * t * (((N : ℝ) + 1) ^ 2 + (2 * (N : ℝ) + 3) * m)) := h1
    _ = Real.exp (-Real.pi * t * ((N : ℝ) + 1) ^ 2) *
          Real.exp (-Real.pi * t * ((2 * (N : ℝ) + 3) * m)) := by rw [mul_add, Real.exp_add]
    _ = Real.exp (-Real.pi * t * ((N : ℝ) + 1) ^ 2) *
          (Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3))) ^ m := by rw [h3]

/-- **Two-sided sharp `gaussianThetaTail` sandwich**:
`2 e^{-π t (N+1)²} ≤ gaussianThetaTail t N ≤ 2 e^{-π t (N+1)²} / (1 - e^{-π t (2N+3)})`. -/
theorem gaussianThetaTail_sandwich {t : ℝ} (ht : 0 < t) (N : ℕ) :
    gaussianThetaTailLo t N ≤ gaussianThetaTail t N ∧
      gaussianThetaTail t N ≤ gaussianThetaTailHi t N := by
  have hs := gaussianThetaTail_summable ht N
  constructor
  · have h0 := hs.le_tsum 0 (fun _ _ => Real.exp_nonneg _)
    have hz : (((0 : ℕ) : ℝ) + (N : ℝ) + 1) ^ 2 = ((N : ℝ) + 1) ^ 2 := by ring
    unfold gaussianThetaTailLo gaussianThetaTail
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa [hz] using h0
  · set r : ℝ := Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3)) with hr
    set c : ℝ := Real.exp (-Real.pi * t * ((N : ℝ) + 1) ^ 2) with hc
    have hr0 : 0 ≤ r := Real.exp_nonneg _
    have hr1 : r < 1 := by
      rw [hr, Real.exp_lt_one_iff]
      have hpos : (0 : ℝ) < Real.pi * t * (2 * (N : ℝ) + 3) := by positivity
      linarith
    have hsum : (∑' m : ℕ, Real.exp (-Real.pi * t * ((m : ℝ) + (N : ℝ) + 1) ^ 2)) ≤
        c * (1 - r)⁻¹ := by
      calc (∑' m : ℕ, Real.exp (-Real.pi * t * ((m : ℝ) + (N : ℝ) + 1) ^ 2))
          ≤ ∑' m : ℕ, c * r ^ m :=
            hs.tsum_le_tsum (fun m => by rw [hc, hr]; exact gaussianThetaTail_term_le_geom ht N m)
              ((summable_geometric_of_lt_one hr0 hr1).mul_left c)
        _ = c * ∑' m : ℕ, r ^ m := (summable_geometric_of_lt_one hr0 hr1).tsum_mul_left c
        _ = c * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hr1]
    rw [gaussianThetaTail, gaussianThetaTailHi, ← hc, ← hr, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (by norm_num)

theorem gaussianThetaTailLo_pos (t : ℝ) (N : ℕ) : 0 < gaussianThetaTailLo t N := by
  unfold gaussianThetaTailLo
  positivity

/-- Two-sided sandwich on the tail decay ratio `gaussianThetaTail t N / gaussianThetaTailLo t N`. -/
theorem gaussianThetaTailRatio_bounds {t : ℝ} (ht : 0 < t) (N : ℕ) :
    1 ≤ gaussianThetaTailRatio t N ∧
      gaussianThetaTailRatio t N ≤
        (1 - Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3)))⁻¹ := by
  obtain ⟨hlo, hhi⟩ := gaussianThetaTail_sandwich ht N
  have hpos := gaussianThetaTailLo_pos t N
  unfold gaussianThetaTailRatio
  constructor
  · exact (one_le_div hpos).2 hlo
  · rw [div_le_iff₀ hpos]
    have heq : (1 - Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3)))⁻¹ *
        gaussianThetaTailLo t N = gaussianThetaTailHi t N := by
      unfold gaussianThetaTailLo gaussianThetaTailHi
      ring
    rw [heq]
    exact hhi

/-- **Geometric tail decay ratio → 1 as `N → ∞`**: for every `t > 0`,
`gaussianThetaTail t N / gaussianThetaTailLo t N → 1`. -/
theorem tendsto_gaussianThetaTailRatio_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (gaussianThetaTailRatio t) atTop (nhds 1) := by
  have hexp : Tendsto (fun N : ℕ => Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3))) atTop (nhds 0) := by
    have hlin : Tendsto (fun N : ℕ => -Real.pi * t * (2 * (N : ℝ) + 3)) atTop atBot := by
      have h1 : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun N : ℕ => 2 * (N : ℝ) + 3) atTop atTop :=
        (h1.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
      have hneg : -Real.pi * t < 0 := by nlinarith [Real.pi_pos, ht]
      exact Tendsto.const_mul_atTop_of_neg hneg h2
    exact Real.tendsto_exp_atBot.comp hlin
  have hinv : Tendsto (fun N : ℕ => (1 - Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3)))⁻¹)
      atTop (nhds 1) := by
    have hsub : Tendsto (fun N : ℕ => 1 - Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3)))
        atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hexp
    simpa using hsub.inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
    (fun N => (gaussianThetaTailRatio_bounds ht N).1)
    (fun N => (gaussianThetaTailRatio_bounds ht N).2)

/-- **Geometric tail decay ratio → 1 as `t → ∞`**: for every fixed cutoff `N`. -/
theorem tendsto_gaussianThetaTailRatio_t_atTop (N : ℕ) :
    Tendsto (fun t : ℝ => gaussianThetaTailRatio t N) atTop (nhds 1) := by
  have hexp : Tendsto (fun t : ℝ => Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3))) atTop (nhds 0) := by
    have hlin : Tendsto (fun t : ℝ => -Real.pi * t * (2 * (N : ℝ) + 3)) atTop atBot := by
      have hneg : -(Real.pi * (2 * (N : ℝ) + 3)) < 0 := by
        have : 0 < Real.pi * (2 * (N : ℝ) + 3) := by positivity
        linarith
      have h1 : Tendsto (fun t : ℝ => -(Real.pi * (2 * (N : ℝ) + 3)) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg hneg tendsto_id
      refine h1.congr fun t => by ring
    exact Real.tendsto_exp_atBot.comp hlin
  have hinv : Tendsto (fun t : ℝ => (1 - Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3)))⁻¹)
      atTop (nhds 1) := by
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hexp
    simpa using hsub.inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (gaussianThetaTailRatio_bounds ht N).1)
    (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (gaussianThetaTailRatio_bounds ht N).2)

/-- **Sharp lower constant `2` (exact greatest constant)** for `gaussianThetaTail`. -/
theorem gaussianThetaTail_lower_constant_isGreatest {t : ℝ} (ht : 0 < t) :
    IsGreatest
      {c : ℝ | ∀ N : ℕ, c * Real.exp (-Real.pi * t * ((N : ℝ) + 1) ^ 2) ≤ gaussianThetaTail t N}
      2 := by
  refine ⟨fun N => (gaussianThetaTail_sandwich ht N).1, ?_⟩
  intro c hc
  by_contra hgt
  push Not at hgt
  have hlim := tendsto_gaussianThetaTailRatio_atTop ht
  have hev := hlim.eventually (gt_mem_nhds (show (1 : ℝ) < c / 2 by linarith))
  obtain ⟨N, hN⟩ := hev.exists
  have hbound := hc N
  have hexp_pos : 0 < Real.exp (-Real.pi * t * ((N : ℝ) + 1) ^ 2) := Real.exp_pos _
  have hrat : c / 2 ≤ gaussianThetaTailRatio t N := by
    unfold gaussianThetaTailRatio gaussianThetaTailLo
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  linarith

/-- **Sharp upper constant `2` (exact least constant)** for the geometric envelope of
`gaussianThetaTail`. -/
theorem gaussianThetaTail_upper_constant_isLeast {t : ℝ} (ht : 0 < t) :
    IsLeast
      {C : ℝ | ∀ N : ℕ,
        gaussianThetaTail t N ≤
          C * Real.exp (-Real.pi * t * ((N : ℝ) + 1) ^ 2) /
            (1 - Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3)))}
      2 := by
  refine ⟨fun N => (gaussianThetaTail_sandwich ht N).2, ?_⟩
  intro C hC
  by_contra hlt
  push Not at hlt
  have hexp : Tendsto (fun N : ℕ => Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3))) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => 2 * (N : ℝ) + 3) atTop atTop :=
      (h1.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
    have hneg : -Real.pi * t < 0 := by nlinarith [Real.pi_pos, ht]
    exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hneg h2)
  have hsub : Tendsto (fun N : ℕ => 1 - Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3)))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hexp
  have hev := hsub.eventually (lt_mem_nhds (show C / 2 < 1 by linarith))
  obtain ⟨N, hN⟩ := hev.exists
  have hr_lt_one : Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : (0 : ℝ) < Real.pi * t * (2 * (N : ℝ) + 3) := by positivity
    linarith
  have hden_pos : 0 < 1 - Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3)) := by linarith
  have h1 := (gaussianThetaTail_sandwich ht N).1
  have h2 := hC N
  have hcomb : 2 * Real.exp (-Real.pi * t * ((N : ℝ) + 1) ^ 2) ≤
      C * Real.exp (-Real.pi * t * ((N : ℝ) + 1) ^ 2) /
        (1 - Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3))) := le_trans h1 h2
  have hexp_pos : 0 < Real.exp (-Real.pi * t * ((N : ℝ) + 1) ^ 2) := Real.exp_pos _
  rw [le_div_iff₀ hden_pos] at hcomb
  have h2le : 2 * (1 - Real.exp (-Real.pi * t * (2 * (N : ℝ) + 3))) ≤ C := by
    nlinarith
  linarith

/-! ## 2. Poisson modular inversion (`t = 1` switch) and 3D cubic-lattice theta -/

/-- **Poisson modular inversion**: `θ₃(1/t) = √t · θ₃(t)` for every `t > 0`. -/
theorem jacobiTheta3_modular {t : ℝ} (ht : 0 < t) :
    jacobiTheta3 (1 / t) = Real.sqrt t * jacobiTheta3 t := by
  have h := Real.tsum_exp_neg_mul_int_sq (inv_pos.mpr ht)
  rw [inv_eq_one_div] at h
  have h2 : (∑' n : ℤ, Real.exp (-Real.pi / (1 / t) * (n : ℝ) ^ 2)) = jacobiTheta3 t := by
    refine tsum_congr fun n => ?_
    have hc : -Real.pi / (1 / t) = -Real.pi * t := by field_simp
    rw [hc]
  have h3 : (1 : ℝ) / (1 / t) ^ (1 / 2 : ℝ) = Real.sqrt t := by
    have hs : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr ht
    rw [Real.div_rpow (by norm_num) ht.le, Real.one_rpow, ← Real.sqrt_eq_rpow]
    field_simp
  conv_lhs => unfold jacobiTheta3
  rw [h, h2, h3]

/-- **Two-sided modular bracket** at arbitrary cutoff `N` (matching the `t = 1` switch in
`epstein_zeta_cubic.py` / `jacobi_theta3_batch`). -/
theorem jacobiTheta3_modular_bracket {t : ℝ} (ht : 0 < t) (N : ℕ) :
    Real.sqrt t * (gaussianThetaTrunc t N + gaussianThetaTailLo t N) ≤ jacobiTheta3 (1 / t) ∧
      jacobiTheta3 (1 / t) ≤ Real.sqrt t * (gaussianThetaTrunc t N + gaussianThetaTailHi t N) := by
  rw [jacobiTheta3_modular ht, jacobiTheta3_eq_trunc_add_tail ht N]
  obtain ⟨hlo, hhi⟩ := gaussianThetaTail_sandwich ht N
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg t)
  · exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg t)

/-- The 3D cubic-lattice theta / heat trace `Θ_{ℤ³}(t) = θ₃(t)³`. -/
def cubicTheta3 (t : ℝ) : ℝ := jacobiTheta3 t ^ 3

private theorem tendsto_iccInt_atTop :
    Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro S
  refine ⟨S.sup Int.natAbs, fun N hN z hz => ?_⟩
  have hle : z.natAbs ≤ N := le_trans (Finset.le_sup (f := Int.natAbs) hz) hN
  refine Finset.mem_Icc.2 ?_
  omega

private theorem tendsto_boxZ_atTop' :
    Tendsto boxZ atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro S
  refine ⟨S.sup supNorm, fun N hN k hk => ?_⟩
  exact (mem_boxZ k N).2 (le_trans (Finset.le_sup (f := supNorm) hk) hN)

/-- **Exact 3D cubic-lattice heat trace identity**:
`θ₃(t)³ = Σ'_{k ∈ ℤ³} exp(-π t |k|²)` for every `t > 0`. -/
theorem cubicTheta3_eq_tsum_normSqZ {t : ℝ} (ht : 0 < t) :
    cubicTheta3 t = ∑' k : Fin 3 → ℤ, Real.exp (-Real.pi * t * (normSqZ k : ℝ)) := by
  have hs1 : Summable fun n : ℤ => Real.exp (-Real.pi * t * (n : ℝ) ^ 2) :=
    jacobiTheta3_summable ht
  have hbox_eq : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) ^ 3 =
        ∑ k ∈ boxZ N, Real.exp (-Real.pi * t * (normSqZ k : ℝ)) := by
    intro N
    set I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    set g : ℤ → ℝ := fun n => Real.exp (-Real.pi * t * (n : ℝ) ^ 2)
    have hcube : (∑ n ∈ I, g n) ^ 3 =
        ∑ x ∈ I ×ˢ (I ×ˢ I), g x.1 * (g x.2.1 * g x.2.2) := by
      rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul_sum]
      simp_rw [Finset.sum_product, Finset.mul_sum]
    rw [hcube]
    refine Finset.sum_bij'
      (fun x _ => ![x.1, x.2.1, x.2.2])
      (fun k _ => (k 0, (k 1, k 2)))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have h0 : x.1 ∈ I := (Finset.mem_product.1 hx).1
      have h1 : x.2.1 ∈ I := (Finset.mem_product.1 (Finset.mem_product.1 hx).2).1
      have h2 : x.2.2 ∈ I := (Finset.mem_product.1 (Finset.mem_product.1 hx).2).2
      rw [boxZ, Fintype.mem_piFinset]
      intro i
      fin_cases i <;> assumption
    · intro k hk
      rw [boxZ, Fintype.mem_piFinset] at hk
      exact Finset.mem_product.2 ⟨hk 0, Finset.mem_product.2 ⟨hk 1, hk 2⟩⟩
    · intro x _
      rcases x with ⟨a, b, c⟩
      rfl
    · intro k _
      funext i
      fin_cases i <;> rfl
    · intro x _
      simp only [g, normSqZ, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.cast_add, Nat.cast_pow,
        Nat.cast_natAbs, Int.cast_abs, sq_abs]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
  have hs3 : Summable fun k : Fin 3 → ℤ => Real.exp (-Real.pi * t * (normSqZ k : ℝ)) := by
    refine summable_of_sum_le (fun _ => Real.exp_nonneg _) (c := cubicTheta3 t) fun S => ?_
    set N : ℕ := S.sup supNorm
    have hsub : S ⊆ boxZ N := fun k hk =>
      (mem_boxZ k N).2 (Finset.le_sup (f := supNorm) hk)
    calc (∑ k ∈ S, Real.exp (-Real.pi * t * (normSqZ k : ℝ)))
        ≤ ∑ k ∈ boxZ N, Real.exp (-Real.pi * t * (normSqZ k : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.exp_nonneg _
      _ = (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) ^ 3 :=
          (hbox_eq N).symm
      _ ≤ (jacobiTheta3 t) ^ 3 := by
          refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) ?_ 3
          exact hs1.sum_le_tsum _ fun _ _ => Real.exp_nonneg _
      _ = cubicTheta3 t := rfl
  have hlim1 : Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) ^ 3)
      atTop (nhds (cubicTheta3 t)) :=
    (hs1.hasSum.comp tendsto_iccInt_atTop).pow 3
  have hlim3 : Tendsto
      (fun N : ℕ => ∑ k ∈ boxZ N, Real.exp (-Real.pi * t * (normSqZ k : ℝ)))
      atTop (nhds (∑' k : Fin 3 → ℤ, Real.exp (-Real.pi * t * (normSqZ k : ℝ)))) :=
    hs3.hasSum.comp tendsto_boxZ_atTop'
  exact tendsto_nhds_unique (hlim1.congr hbox_eq) hlim3

/-- **3D cubic-lattice Poisson modular law**: `θ₃(1/t)³ = t^{3/2} θ₃(t)³` for `t > 0`. -/
theorem cubicTheta3_modular {t : ℝ} (ht : 0 < t) :
    cubicTheta3 (1 / t) = t ^ (3 / 2 : ℝ) * cubicTheta3 t := by
  unfold cubicTheta3
  rw [jacobiTheta3_modular ht, mul_pow]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  norm_num

/-- Two-sided finite-truncation sandwich on the 3D cubic heat trace `θ₃(t)³`. -/
theorem cubicTheta3_trunc_sandwich {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (gaussianThetaTrunc t N + gaussianThetaTailLo t N) ^ 3 ≤ cubicTheta3 t ∧
      cubicTheta3 t ≤ (gaussianThetaTrunc t N + gaussianThetaTailHi t N) ^ 3 := by
  unfold cubicTheta3
  rw [jacobiTheta3_eq_trunc_add_tail ht N]
  obtain ⟨hlo, hhi⟩ := gaussianThetaTail_sandwich ht N
  have htr : 0 ≤ gaussianThetaTrunc t N := by
    unfold gaussianThetaTrunc
    have hsum : 0 ≤ ∑ m ∈ Finset.range N, Real.exp (-Real.pi * t * ((m : ℝ) + 1) ^ 2) :=
      Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
    linarith
  have hlo0 : 0 ≤ gaussianThetaTrunc t N + gaussianThetaTailLo t N := by
    linarith [gaussianThetaTailLo_pos t N]
  have ht0 : 0 ≤ gaussianThetaTrunc t N + gaussianThetaTail t N := by linarith
  constructor
  · exact pow_le_pow_left₀ hlo0 (by linarith) 3
  · exact pow_le_pow_left₀ ht0 (by linarith) 3

/-! ## 3. Arbitrary-modulus `M ≥ 1` lattice shatter / peel / chart / glue (zero mod-8 restriction) -/

/-- The canonical residue chart `ℤ³ → (ZMod M)³` for an arbitrary modulus `M ≥ 1`. -/
def modChart (M : ℕ) (k : Fin 3 → ℤ) : Fin 3 → ZMod M :=
  fun i => (k i : ZMod M)

/-- The `r`-th residue fiber of a finite mode set `S ⊆ ℤ³` under `modChart M`. -/
def residueFiber (M : ℕ) (S : Finset (Fin 3 → ℤ)) (r : Fin 3 → ZMod M) :
    Finset (Fin 3 → ℤ) :=
  S.filter fun k => modChart M k = r

/-- **Exact gluing conservation** over arbitrary modulus `M ≥ 1` (`[NeZero M]`):
summing any weight `f` over `S` equals the sum over all `M³` residue charts. -/
theorem glue_sum_fibers {M : ℕ} [NeZero M] {α : Type*} [AddCommMonoid α]
    (S : Finset (Fin 3 → ℤ)) (f : (Fin 3 → ℤ) → α) :
    ∑ k ∈ S, f k = ∑ r : Fin 3 → ZMod M, ∑ k ∈ residueFiber M S r, f k := by
  exact (Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := modChart M)
    (fun _ _ => Finset.mem_univ _) f).symm

/-- **Exact shattering cardinality conservation** over arbitrary modulus `M ≥ 1`. -/
theorem shatter_card_eq {M : ℕ} [NeZero M] (S : Finset (Fin 3 → ℤ)) :
    S.card = ∑ r : Fin 3 → ZMod M, (residueFiber M S r).card := by
  simpa using glue_sum_fibers (M := M) S (fun _ => (1 : ℕ))

/-- The period-aligned lattice cube `[0, q · M)³ ⊆ ℤ³`. -/
def periodBox (q M : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Ico (0 : ℤ) ((q * M : ℕ) : ℤ)

private theorem card_ico_mod_fiber {M : ℕ} [NeZero M] (q : ℕ) (r : ZMod M) :
    ((Finset.Ico (0 : ℤ) ((q * M : ℕ) : ℤ)).filter fun z : ℤ => (z : ZMod M) = r).card = q := by
  have hM : 0 < M := NeZero.pos M
  have hrlt : r.val < M := ZMod.val_lt r
  conv_rhs => rw [← Finset.card_range q]
  refine Finset.card_bij'
    (s := (Finset.Ico (0 : ℤ) ((q * M : ℕ) : ℤ)).filter fun z : ℤ => (z : ZMod M) = r)
    (t := Finset.range q)
    (fun z _ => z.toNat / M)
    (fun j _ => ((j * M + r.val : ℕ) : ℤ))
    ?_ ?_ ?_ ?_
  · intro z hz
    have hmem := Finset.mem_Ico.1 (Finset.mem_filter.1 hz).1
    have hlt : z.toNat < q * M := by omega
    exact Finset.mem_range.2 (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
  · intro j hj
    have hjlt : j < q := Finset.mem_range.1 hj
    refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by positivity, ?_⟩, ?_⟩
    · have h1 : j * M + r.val < q * M := by
        calc j * M + r.val < j * M + M := by omega
          _ = (j + 1) * M := by ring
          _ ≤ q * M := Nat.mul_le_mul_right M hjlt
      exact_mod_cast h1
    · push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
  · intro z hz
    have hmem := Finset.mem_Ico.1 (Finset.mem_filter.1 hz).1
    have hmod : (z : ZMod M) = r := (Finset.mem_filter.1 hz).2
    have hzn : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hmem.1
    have hval : (z.toNat : ZMod M) = r := by
      have : ((z.toNat : ℤ) : ZMod M) = r := by rwa [hzn]
      rwa [Int.cast_natCast] at this
    have hrem : z.toNat % M = r.val := by
      rw [← hval, ZMod.val_natCast]
    have hdiv : z.toNat / M * M + r.val = z.toNat := by
      rw [← hrem, mul_comm]
      exact Nat.div_add_mod z.toNat M
    rw [hdiv, hzn]
  · intro j _
    rw [Int.toNat_natCast, mul_comm j M, Nat.mul_add_div hM, Nat.div_eq_of_lt hrlt, add_zero]

/-- **Exact uniform equidistribution on `[0, qM)³`** for every modulus `M ≥ 1`:
every single one of the `M³` residue charts contains **exactly `q³`** lattice points. -/
theorem card_residueFiber_periodBox {M : ℕ} [NeZero M] (q : ℕ) (r : Fin 3 → ZMod M) :
    (residueFiber M (periodBox q M) r).card = q ^ 3 := by
  have heq : residueFiber M (periodBox q M) r =
      Fintype.piFinset fun i : Fin 3 =>
        (Finset.Ico (0 : ℤ) ((q * M : ℕ) : ℤ)).filter fun z : ℤ => (z : ZMod M) = r i := by
    ext k
    simp only [residueFiber, periodBox, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hk, hr⟩ i
      exact ⟨hk i, congr_fun hr i⟩
    · intro h
      exact ⟨fun i => (h i).1, funext fun i => (h i).2⟩
  rw [heq, Fintype.card_piFinset]
  simp only [card_ico_mod_fiber, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Zero-residue chart ↔ divisibility by `M`** in every coordinate. -/
theorem modChart_eq_zero_iff (M : ℕ) (k : Fin 3 → ℤ) :
    modChart M k = 0 ↔ ∀ i : Fin 3, (M : ℤ) ∣ k i := by
  constructor
  · intro h i
    have hi : (k i : ZMod M) = 0 := congr_fun h i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k i) M).1 hi
  · intro h
    funext i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k i) M).2 (h i)

/-- **Exact bridge between residue charting and coordinate GCD**:
`modChart M k = 0 ↔ M ∣ vecGcd k` for every `M : ℕ` and `k ∈ ℤ³`. -/
theorem modChart_eq_zero_iff_dvd_vecGcd (M : ℕ) (k : Fin 3 → ℤ) :
    modChart M k = 0 ↔ M ∣ vecGcd k := by
  rw [modChart_eq_zero_iff, dvd_vecGcd_iff]
  refine forall_congr' fun i => ?_
  exact Int.natCast_dvd

/-- The zero-residue sublattice Epstein sum `Σ'_{k ≡ 0 (mod M)} |k|^{-2σ}`. -/
def zeroFiberEpstein (M : ℕ) (σ : ℝ) : ℝ :=
  ∑' k : Fin 3 → ℤ, if modChart M k = 0 then epsteinTerm σ k else 0

/-- The peeled (non-zero residue) Epstein sum `Σ'_{k ≢ 0 (mod M)} |k|^{-2σ}`. -/
def peeledEpstein (M : ℕ) (σ : ℝ) : ℝ :=
  ∑' k : Fin 3 → ℤ, if modChart M k ≠ 0 then epsteinTerm σ k else 0

/-- Exact partition of `epsteinZeta σ` into zero-residue sublattice and peeled complement. -/
theorem epsteinZeta_eq_zeroFiber_add_peeled (M : ℕ) {σ : ℝ} (hσ : 3 / 2 < σ) :
    epsteinZeta σ = zeroFiberEpstein M σ + peeledEpstein M σ := by
  have hs := (summable_epsteinTerm_iff σ).2 hσ
  have hz : Summable fun k : Fin 3 → ℤ => if modChart M k = 0 then epsteinTerm σ k else 0 :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact epsteinTerm_nonneg σ k; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact epsteinTerm_nonneg σ k]) hs
  have hp : Summable fun k : Fin 3 → ℤ => if modChart M k ≠ 0 then epsteinTerm σ k else 0 :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact epsteinTerm_nonneg σ k; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact epsteinTerm_nonneg σ k]) hs
  unfold epsteinZeta zeroFiberEpstein peeledEpstein
  rw [← hz.tsum_add hp]
  refine tsum_congr fun k => ?_
  by_cases h : modChart M k = 0 <;> simp [h]

/-- **Exact zero-residue sublattice scaling law** for every `M ≥ 1` and `σ > 3/2`:
`Z_zero(M, σ) = M^{-2σ} Z(σ)`. -/
theorem zeroFiberEpstein_eq {M : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 3 / 2 < σ) :
    zeroFiberEpstein M σ = (M : ℝ) ^ (-(2 * σ)) * epsteinZeta σ := by
  have hs := (summable_epsteinTerm_iff σ).2 hσ
  have hz : Summable fun k : Fin 3 → ℤ => if modChart M k = 0 then epsteinTerm σ k else 0 :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact epsteinTerm_nonneg σ k; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact epsteinTerm_nonneg σ k]) hs
  have hfin : ∀ N : ℕ,
      (∑ k ∈ boxZ (M * N), if modChart M k = 0 then epsteinTerm σ k else 0) =
        (M : ℝ) ^ (-(2 * σ)) * ∑ u ∈ boxZ N, epsteinTerm σ u := by
    intro N
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij'
      (fun k _ => fun i => k i / (M : ℤ))
      (fun u _ => scaleZ M u)
      ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hkb : supNorm k ≤ M * N := (mem_boxZ k _).1 (Finset.mem_filter.1 hk).1
      have hk0 : modChart M k = 0 := (Finset.mem_filter.1 hk).2
      have hsc : scaleZ M (fun i => k i / (M : ℤ)) = k := by
        funext i
        exact Int.mul_ediv_cancel' ((modChart_eq_zero_iff M k).1 hk0 i)
      refine (mem_boxZ _ _).2 ?_
      have hsup := supNorm_scaleZ M (fun i => k i / (M : ℤ))
      rw [hsc] at hsup
      exact Nat.le_of_mul_le_mul_left (hsup.symm ▸ hkb) hM
    · intro u hu
      have hub : supNorm u ≤ N := (mem_boxZ u N).1 hu
      refine Finset.mem_filter.2 ⟨(mem_boxZ _ _).2 ?_, ?_⟩
      · rw [supNorm_scaleZ]
        exact Nat.mul_le_mul_left M hub
      · exact (modChart_eq_zero_iff M _).2 fun i => ⟨u i, rfl⟩
    · intro k hk
      have hk0 : modChart M k = 0 := (Finset.mem_filter.1 hk).2
      funext i
      exact Int.mul_ediv_cancel' ((modChart_eq_zero_iff M k).1 hk0 i)
    · intro u _
      funext i
      have hM0 : (M : ℤ) ≠ 0 := by omega
      exact Int.mul_ediv_cancel_left (u i) hM0
    · intro k hk
      have hk0 : modChart M k = 0 := (Finset.mem_filter.1 hk).2
      have hsc : scaleZ M (fun i => k i / (M : ℤ)) = k := by
        funext i
        exact Int.mul_ediv_cancel' ((modChart_eq_zero_iff M k).1 hk0 i)
      conv_lhs => rw [← hsc]
      exact epsteinTerm_scaleZ hM σ (fun i => k i / (M : ℤ))
  have hmul_atTop : Tendsto (fun N : ℕ => M * N) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b => ⟨b, fun N hN => le_trans hN (Nat.le_mul_of_pos_left N hM)⟩
  have hlimL : Tendsto
      (fun N : ℕ => ∑ k ∈ boxZ (M * N), if modChart M k = 0 then epsteinTerm σ k else 0)
      atTop (nhds (zeroFiberEpstein M σ)) :=
    hz.hasSum.comp (tendsto_boxZ_atTop'.comp hmul_atTop)
  have hlimR : Tendsto
      (fun N : ℕ => (M : ℝ) ^ (-(2 * σ)) * ∑ u ∈ boxZ N, epsteinTerm σ u)
      atTop (nhds ((M : ℝ) ^ (-(2 * σ)) * epsteinZeta σ)) :=
    (hs.hasSum.comp tendsto_boxZ_atTop').const_mul ((M : ℝ) ^ (-(2 * σ)))
  exact tendsto_nhds_unique (hlimL.congr hfin) hlimR

/-- **Exact local Euler peeling law** for every modulus `M ≥ 1` and `σ > 3/2`:
`Z_peeled(M, σ) = (1 - M^{-2σ}) Z(σ)`. -/
theorem peeledEpstein_eq {M : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 3 / 2 < σ) :
    peeledEpstein M σ = (1 - (M : ℝ) ^ (-(2 * σ))) * epsteinZeta σ := by
  have hpart := epsteinZeta_eq_zeroFiber_add_peeled M hσ
  rw [zeroFiberEpstein_eq hM hσ] at hpart
  linarith

/-- Sharp two-sided bounds on the peeled Euler factor `1 - M^{-2σ}` for arbitrary `M ≥ 1`,
with lower endpoint `0` attained at `M = 1` and upper endpoint `1` approached as `M → ∞`. -/
theorem peeledFactor_bounds {M : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ 1 - (M : ℝ) ^ (-(2 * σ)) ∧ 1 - (M : ℝ) ^ (-(2 * σ)) < 1 := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hle1 : (M : ℝ) ^ (-(2 * σ)) ≤ 1 := by
    calc (M : ℝ) ^ (-(2 * σ)) ≤ (M : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have hpos : 0 < (M : ℝ) ^ (-(2 * σ)) := Real.rpow_pos_of_pos hMpos _
  constructor <;> linarith

theorem peeledEpstein_one {σ : ℝ} (hσ : 3 / 2 < σ) : peeledEpstein 1 σ = 0 := by
  rw [peeledEpstein_eq le_rfl hσ]
  simp

theorem tendsto_peeledFactor_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun M : ℕ => 1 - (M : ℝ) ^ (-(2 * σ))) atTop (nhds 1) := by
  have h0 : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(2 * σ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 2 * σ)).comp tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds (x := (1 : ℝ)).sub h0

/-! ## 4. Shell-level peeling and attainment of both ratio endpoints `0` and `1` -/

/-- The modulus-`M` peeled shell sum `Σ_{k ∈ shell n, k ≢ 0 (mod M)} |k|^{-2σ}`. -/
def peeledShellSum (M : ℕ) (σ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ (shell n).filter fun k => modChart M k ≠ 0, epsteinTerm σ k

/-- Whenever `M ∤ n`, the zero-residue fiber of `shell n` is **empty**. -/
theorem residueFiber_shell_zero_empty {M n : ℕ} (hndvd : ¬ M ∣ n) :
    residueFiber M (shell n) 0 = ∅ := by
  ext k
  simp only [residueFiber, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hk h0
  apply hndvd
  have hs : supNorm k = n := (mem_shell k n).1 hk
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
    Finset.univ_nonempty (fun i => (k i).natAbs)
  change supNorm k = (k i).natAbs at hi
  rw [← hs, hi]
  exact Int.natCast_dvd.1 ((modChart_eq_zero_iff M k).1 h0 i)

/-- **Upper ratio `1` attainment on shells**: whenever `M ∤ n`, 100% of `shell n` survives
peeling (`peeledShellSum M σ n = shellSum σ n`). -/
theorem peeledShellSum_eq_shellSum_of_not_dvd {M n : ℕ} (hndvd : ¬ M ∣ n) (σ : ℝ) :
    peeledShellSum M σ n = shellSum σ n := by
  unfold peeledShellSum shellSum
  have heq : ((shell n).filter fun k => modChart M k ≠ 0) = shell n := by
    ext k
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hk h0
    have hmem : k ∈ residueFiber M (shell n) 0 := Finset.mem_filter.2 ⟨hk, h0⟩
    rw [residueFiber_shell_zero_empty hndvd] at hmem
    exact absurd hmem (Finset.notMem_empty k)
  rw [heq]

/-- **Lower ratio `0` attainment on shells**: at `M = 1`, every mode is `0 mod 1`. -/
theorem peeledShellSum_one (σ : ℝ) (n : ℕ) : peeledShellSum 1 σ n = 0 := by
  unfold peeledShellSum
  refine Finset.sum_eq_zero fun k hk => ?_
  have hne : modChart 1 k ≠ 0 := (Finset.mem_filter.1 hk).2
  exfalso
  apply hne
  exact (modChart_eq_zero_iff 1 k).2 fun i => one_dvd _

/-- **Exact shell peeling recurrence on `M`-multiples**:
for every `M ≥ 1` and `m : ℕ`,
`peeledShellSum M σ (M * m) = shellSum σ (M * m) - M^{-2σ} · shellSum σ m`. -/
theorem peeledShellSum_mul {M : ℕ} (hM : 1 ≤ M) (σ : ℝ) (m : ℕ) :
    peeledShellSum M σ (M * m) =
      shellSum σ (M * m) - (M : ℝ) ^ (-(2 * σ)) * shellSum σ m := by
  have hpart : shellSum σ (M * m) =
      (∑ k ∈ residueFiber M (shell (M * m)) 0, epsteinTerm σ k) +
        peeledShellSum M σ (M * m) := by
    unfold shellSum residueFiber peeledShellSum
    exact (Finset.sum_filter_add_sum_filter_not (shell (M * m))
      (fun k => modChart M k = 0) (epsteinTerm σ)).symm
  have hzero : (∑ k ∈ residueFiber M (shell (M * m)) 0, epsteinTerm σ k) =
      (M : ℝ) ^ (-(2 * σ)) * shellSum σ m := by
    rw [shellSum, Finset.mul_sum]
    refine Finset.sum_bij'
      (fun k _ => fun i => k i / (M : ℤ))
      (fun u _ => scaleZ M u)
      ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hkm : supNorm k = M * m := (mem_shell k _).1 (Finset.mem_filter.1 hk).1
      have hk0 : modChart M k = 0 := (Finset.mem_filter.1 hk).2
      have hsc : scaleZ M (fun i => k i / (M : ℤ)) = k := by
        funext i
        exact Int.mul_ediv_cancel' ((modChart_eq_zero_iff M k).1 hk0 i)
      refine (mem_shell _ _).2 ?_
      have hsup := supNorm_scaleZ M (fun i => k i / (M : ℤ))
      rw [hsc, hkm] at hsup
      exact Nat.eq_of_mul_eq_mul_left hM hsup.symm
    · intro u hu
      have hus : supNorm u = m := (mem_shell u m).1 hu
      refine Finset.mem_filter.2 ⟨(mem_shell _ _).2 ?_, ?_⟩
      · rw [supNorm_scaleZ, hus]
      · exact (modChart_eq_zero_iff M _).2 fun i => ⟨u i, rfl⟩
    · intro k hk
      have hk0 : modChart M k = 0 := (Finset.mem_filter.1 hk).2
      funext i
      exact Int.mul_ediv_cancel' ((modChart_eq_zero_iff M k).1 hk0 i)
    · intro u _
      funext i
      have hM0 : (M : ℤ) ≠ 0 := by omega
      exact Int.mul_ediv_cancel_left (u i) hM0
    · intro k hk
      have hk0 : modChart M k = 0 := (Finset.mem_filter.1 hk).2
      have hsc : scaleZ M (fun i => k i / (M : ℤ)) = k := by
        funext i
        exact Int.mul_ediv_cancel' ((modChart_eq_zero_iff M k).1 hk0 i)
      conv_lhs => rw [← hsc]
      exact epsteinTerm_scaleZ hM σ (fun i => k i / (M : ℤ))
  linarith

/-! ## 5. CRT multi-modulus charting & gluing + explicit non-mod-8 witnesses -/

/-- **CRT multi-modulus chart equivalence** for any coprime `M₁, M₂ ≥ 1` (zero mod-8
restriction): `(Fin 3 → ZMod (M₁ * M₂)) ≃ (Fin 3 → ZMod M₁) × (Fin 3 → ZMod M₂)`. -/
def crtChartEquiv {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂) :
    (Fin 3 → ZMod (M₁ * M₂)) ≃ (Fin 3 → ZMod M₁) × (Fin 3 → ZMod M₂) where
  toFun r := (fun i => (ZMod.chineseRemainder hcop (r i)).1,
              fun i => (ZMod.chineseRemainder hcop (r i)).2)
  invFun p := fun i => (ZMod.chineseRemainder hcop).symm (p.1 i, p.2 i)
  left_inv r := by
    funext i
    exact (ZMod.chineseRemainder hcop).symm_apply_apply (r i)
  right_inv p := Prod.ext
    (funext fun i => congrArg Prod.fst ((ZMod.chineseRemainder hcop).apply_symm_apply (p.1 i, p.2 i)))
    (funext fun i => congrArg Prod.snd ((ZMod.chineseRemainder hcop).apply_symm_apply (p.1 i, p.2 i)))

/-- **CRT multi-modulus gluing**: gluing over `(M₁ * M₂)³` charts is exact iterated gluing
over `M₁³` charts and `M₂³` charts. -/
theorem crt_glue_sum_fibers {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (hcop : Nat.Coprime M₁ M₂) {α : Type*} [AddCommMonoid α]
    (S : Finset (Fin 3 → ℤ)) (f : (Fin 3 → ℤ) → α) :
    ∑ k ∈ S, f k =
      ∑ r₁ : Fin 3 → ZMod M₁, ∑ r₂ : Fin 3 → ZMod M₂,
        ∑ k ∈ residueFiber (M₁ * M₂) S ((crtChartEquiv hcop).symm (r₁, r₂)), f k := by
  have : NeZero (M₁ * M₂) := ⟨mul_ne_zero (NeZero.ne M₁) (NeZero.ne M₂)⟩
  rw [glue_sum_fibers (M := M₁ * M₂) S f]
  rw [← Fintype.sum_equiv (crtChartEquiv hcop).symm
    (fun p : (Fin 3 → ZMod M₁) × (Fin 3 → ZMod M₂) =>
      ∑ k ∈ residueFiber (M₁ * M₂) S ((crtChartEquiv hcop).symm p), f k)
    (fun r : Fin 3 → ZMod (M₁ * M₂) => ∑ k ∈ residueFiber (M₁ * M₂) S r, f k)
    (fun _ => rfl)]
  exact Fintype.sum_prod_type _

/-- **Explicit non-mod-8 witnesses** (`M = 3, 5, 7`, and CRT composite `15 = 3 * 5`):
demonstrates zero mod-8 restriction across shattering, equidistribution, peeling, and CRT gluing. -/
theorem non_mod8_shatter_peel_witnesses {σ : ℝ} (hσ : 3 / 2 < σ) :
    peeledEpstein 3 σ = (1 - (3 : ℝ) ^ (-(2 * σ))) * epsteinZeta σ ∧
    peeledEpstein 5 σ = (1 - (5 : ℝ) ^ (-(2 * σ))) * epsteinZeta σ ∧
    peeledEpstein 7 σ = (1 - (7 : ℝ) ^ (-(2 * σ))) * epsteinZeta σ ∧
    peeledEpstein 15 σ = (1 - (15 : ℝ) ^ (-(2 * σ))) * epsteinZeta σ ∧
    peeledShellSum 3 σ 1 = shellSum σ 1 ∧
    peeledShellSum 5 σ 1 = shellSum σ 1 ∧
    (∀ r : Fin 3 → ZMod 3, (residueFiber 3 (periodBox 2 3) r).card = 8) ∧
    (∀ r : Fin 3 → ZMod 5, (residueFiber 5 (periodBox 2 5) r).card = 8) := by
  refine ⟨peeledEpstein_eq (by decide) hσ,
    peeledEpstein_eq (by decide) hσ,
    peeledEpstein_eq (by decide) hσ,
    peeledEpstein_eq (by decide) hσ,
    peeledShellSum_eq_shellSum_of_not_dvd (by decide) σ,
    peeledShellSum_eq_shellSum_of_not_dvd (by decide) σ,
    fun r => by simpa using card_residueFiber_periodBox (M := 3) 2 r,
    fun r => by simpa using card_residueFiber_periodBox (M := 5) 2 r⟩

end Navier.ZetaForcing
