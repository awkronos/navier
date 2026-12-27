import Navier.Analysis.PeriodicEnstrophyControl

/-!
# The regularity conductor: a computable ratio-sup criterion on the Galerkin tower

Lane REGCOND-1213.  The exact unit-cell enstrophy identity of
`Navier.Analysis.PeriodicEnstrophyControl` (`unitCellEnstrophy_hasDerivAt`)

```
Z'(t) = S(t) − ν · D(t)          -- Z = enstrophy, S = stretching, D = dissipation
```

makes the **conductor** the natural scale-free functional: on one level of the
Galerkin tower the three quantities are explicit polynomials in the mode
coordinates (`Z, D` quadratic, `S` cubic), so the optimal constant

```
C_k = sup { S(x) / D(x)^(3/4) | energy(x) = 1 }   (floored at 0)
```

is a finite-dimensional ratio-sup — attained, hence computable — and it bounds
stretching along every trajectory of that level:

```
S(x) ≤ C_k · energy(x)^(3/4) · dissipation(x)^(3/4).
```

The criterion (`subcriticalConductor_uniformBound`) is the absorbed Young
inequality plus a barrier argument: if `S ≤ C·Z^(3/4)·D^(3/4)`, `D ≥ poi·Z`, and
the **subcriticality gap**

```
C⁴ · Z(0)²  <  ν⁴ · poi
```

holds, then along the trajectory `Z' ≤ −(ν·poi/4)·Z + (C⁴/(4ν³))·Z³ < 0` at any
first crossing of a barrier level `B` with `Z(0) < B` and `C⁴B² < ν⁴·poi`; the
threshold `R = ν²·√poi / C²` is never reached, so `Z(t) ≤ Z(0)` on `[0, T]`.
Level-uniform bounds on `C_k`, `poi_k`, `Z_k(0)` give a level-uniform enstrophy
bound over the whole tower (`uniformBound_of_conductor_uniformBound`).

## The dichotomy (estate-side)

`C = 0` — equivalently `S ≤ 0` along the level: shear-type, two-dimensional and
Beltrami-symmetry families — removes the gap condition entirely (`0 < ν⁴·poi` is
automatic for `ν, poi > 0`), so those families carry a regularity certificate at
every level for arbitrary data size (`regularFamily_of_conductorZero`).  This is
the regularity-side dual of the exclusion machinery: large co-exact
`‖P(u×ω)‖` is *necessary* to be a blow-up witness (the HODGENS-1213 direction);
a small conductor is *sufficient* for regularity — one Hodge quantity, judged
from both sides.

## Residuals — stated honestly

* Nothing here passes `h → 0`.  `Tower` conclusions are finite-dimensional by
  construction; `unitCellEnstrophy_uniformBound` lives on an already-smooth
  periodic trajectory.  Continuum global regularity is NOT claimed; the
  lattice-to-continuum transfer gap is the estate's standing bank residual.
* The conductor hypothesis `hconduct` is an input of the criterion.  It is
  supplied, level by level, by `Tower.conductor_bound` once the level's
  coefficient representation is fixed; its numerical values per family and
  level are certified by `solver/interval_cert/conductor_probe.py`
  (outward-rounded envelopes), not by this file.
* The Poincaré hypothesis `poi·Z ≤ D` on the carrier is likewise explicit; on
  the lattice span it is the mode-by-mode frequency bound with the zero mode
  excluded, and its carrier-side derivation is a named follow-up.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology InnerProductSpace

namespace Navier.Analysis.RegularityConductor

/-! ## Young engine -/

private theorem am_gm2 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * y) ≤ (x + y) / 2 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  nlinarith

/-- The Young step in absorbed form: for `a, b ≥ 0`, `(a³b)^(1/4) ≤ (3a + b)/4`,
matched to `C · Z^(3/4) · D^(3/4)` via `a³b = C⁴Z³D³`. -/
theorem stretching_absorbing_young
    {a b C Z D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hD : 0 ≤ D)
    (hmatch : a ^ 3 * b = C ^ 4 * Z ^ 3 * D ^ 3) :
    C * Z ^ (3 / 4 : ℝ) * D ^ (3 / 4 : ℝ) ≤ (3 * a + b) / 4 := by
  have quarter : ∀ (x : ℝ) (n : ℕ), 0 ≤ x →
      (x ^ n : ℝ) ^ (1 / 4 : ℝ) = x ^ ((n : ℝ) / 4) := by
    intro x n hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    ring
  have h1 : (C ^ 4 * Z ^ 3 * D ^ 3 : ℝ) ^ (1 / 4 : ℝ)
      = C * Z ^ (3 / 4 : ℝ) * D ^ (3 / 4 : ℝ) := by
    have hC4 : (C ^ 4 : ℝ) ^ (1 / 4 : ℝ) = C := by
      rw [quarter C 4 hC, show (((4 : ℕ) : ℝ) / 4) = (1 : ℝ) by norm_num, Real.rpow_one]
    have hZ3 : (Z ^ 3 : ℝ) ^ (1 / 4 : ℝ) = Z ^ (3 / 4 : ℝ) := by
      rw [quarter Z 3 hZ, show (((3 : ℕ) : ℝ) / 4) = (3 / 4 : ℝ) by norm_num]
    have hD3 : (D ^ 3 : ℝ) ^ (1 / 4 : ℝ) = D ^ (3 / 4 : ℝ) := by
      rw [quarter D 3 hD, show (((3 : ℕ) : ℝ) / 4) = (3 / 4 : ℝ) by norm_num]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    rw [hC4, hZ3, hD3]
  have h2 : Real.sqrt (Real.sqrt (a * b) * a) ≤ (Real.sqrt (a * b) + a) / 2 :=
    am_gm2 (Real.sqrt_nonneg _) ha
  have h3 : Real.sqrt (a * b) ≤ (a + b) / 2 := am_gm2 ha hb
  have hkey : Real.sqrt (a * b) * a = Real.sqrt (a ^ 3 * b) := by
    refine Eq.symm ((Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr ?_)
    rw [show Real.sqrt (a * b) * a * (Real.sqrt (a * b) * a) =
        (Real.sqrt (a * b) * Real.sqrt (a * b)) * (a * a) by ring]
    rw [Real.mul_self_sqrt (by positivity)]
    ring
  have h5 : Real.sqrt (Real.sqrt (a * b) * a) = (a ^ 3 * b : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hkey, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    ring_nf
  have h6 : (a ^ 3 * b : ℝ) ^ (1 / 4 : ℝ) ≤ (3 * a + b) / 4 := by
    rw [← h5]
    refine le_trans h2 ?_
    nlinarith
  rw [← h1, ← hmatch]
  exact h6

/-! ## 1. The conductor on one tower level -/

namespace Tower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- One level of the Galerkin tower as finite-dimensional coefficient data:
energy and dissipation quadratic functionals, the cubic stretching functional,
and a Poincaré constant.  Tower projections of the Navier–Stokes operators give
exactly this shape: quadratic/cubic polynomials in the mode coordinates and the
mode-by-mode frequency bound. -/
structure LevelData (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] where
  energy : E → ℝ
  dissipation : E → ℝ
  stretching : E → ℝ
  contEnergy : Continuous energy
  contDissipation : Continuous dissipation
  contStretching : Continuous stretching
  homEnergy : ∀ (r : ℝ) (x : E), energy (r • x) = r ^ 2 * energy x
  homDissipation : ∀ (r : ℝ) (x : E), dissipation (r • x) = r ^ 2 * dissipation x
  homStretching : ∀ (r : ℝ) (x : E), stretching (r • x) = r ^ 3 * stretching x
  posEnergy : ∀ x : E, x ≠ 0 → 0 < energy x
  poincare : ℝ
  poincare_pos : 0 < poincare
  boundDissipation : ∀ x : E, poincare * energy x ≤ dissipation x

/-- The normalized stretching ratio on the energy sphere. -/
def ratio (d : LevelData E) (x : E) : ℝ :=
  d.stretching x / d.dissipation x ^ (3 / 4 : ℝ)

/-- **The regularity conductor** of one tower level: the scale-free ratio-sup
the enstrophy identity controls, floored at `0`. -/
noncomputable def conductor (d : LevelData E) : ℝ :=
  0 ⊔ sSup (ratio d '' {x | d.energy x = 1})

theorem conductor_nonneg (d : LevelData E) : 0 ≤ conductor d := le_sup_left

private theorem zero_laws (d : LevelData E) :
    d.energy 0 = 0 ∧ d.dissipation 0 = 0 ∧ d.stretching 0 = 0 := by
  have h1 : d.energy ((0 : ℝ) • (0 : E)) = (0 : ℝ) ^ 2 * d.energy 0 := d.homEnergy 0 0
  have h2 : d.dissipation ((0 : ℝ) • (0 : E)) = (0 : ℝ) ^ 2 * d.dissipation 0 :=
    d.homDissipation 0 0
  have h3 : d.stretching ((0 : ℝ) • (0 : E)) = (0 : ℝ) ^ 3 * d.stretching 0 :=
    d.homStretching 0 0
  simp only [zero_smul] at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

theorem energy_nonneg (d : LevelData E) (x : E) : 0 ≤ d.energy x := by
  by_cases hx : x = 0
  · subst hx; rw [(zero_laws d).1]
  · exact (d.posEnergy x hx).le

theorem dissipation_nonneg (d : LevelData E) (x : E) : 0 ≤ d.dissipation x :=
  le_trans (mul_nonneg d.poincare_pos.le (energy_nonneg d x)) (d.boundDissipation x)

theorem dissipation_pos (d : LevelData E) {x : E} (hx : x ≠ 0) : 0 < d.dissipation x :=
  lt_of_lt_of_le (mul_pos d.poincare_pos (d.posEnergy x hx)) (d.boundDissipation x)

/-- The energy sphere is nonempty given any nonzero vector. -/
theorem sphere_nonempty (d : LevelData E) {y : E} (hy : y ≠ 0) :
    ∃ x, d.energy x = 1 := by
  use (1 / Real.sqrt (d.energy y)) • y
  have he : 0 < d.energy y := d.posEnergy y hy
  rw [d.homEnergy, div_pow, Real.sq_sqrt he.le]
  field_simp

/-- The minimum of the energy on the unit sphere is positive. -/
theorem sphere_energy_min (d : LevelData E) {y : E} (hy : y ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ w : E, ‖w‖ = 1 → m ≤ d.energy w := by
  have hv : (‖y‖⁻¹ • y : E) ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  obtain ⟨v, hvv, hmin⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMinOn ⟨_, hv⟩ d.contEnergy.continuousOn
  refine ⟨d.energy v, d.posEnergy v (by
    intro h; subst h; simp at hvv), ?_⟩
  intro w hw
  exact isMinOn_iff.mp hmin w (by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
    exact hw)

/-- The energy sphere is compact. -/
theorem sphere_compact (d : LevelData E) {y : E} (hy : y ≠ 0) :
    IsCompact {x | d.energy x = 1} := by
  obtain ⟨m, hm, hmin'⟩ := sphere_energy_min d hy
  refine (Metric.isCompact_iff_isClosed_bounded).mpr
    ⟨isClosed_eq d.contEnergy continuous_const, ?_⟩
  refine Bornology.IsBounded.subset
    (Metric.isBounded_closedBall (x := (0 : E)) (r := (m⁻¹) ^ (1 / 2 : ℝ)))
    (fun x hx => ?_)
  have hx1 : d.energy x = 1 := hx
  have hx0 : x ≠ 0 := by
    intro h; subst h; rw [(zero_laws d).1] at hx1; norm_num at hx1
  have hu : ‖(‖x‖⁻¹ • x : E)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  have hscale : d.energy x = ‖x‖ ^ 2 * d.energy (‖x‖⁻¹ • x) := by
    have hx2 : ‖x‖ • (‖x‖⁻¹ • x) = x := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
    calc d.energy x = d.energy (‖x‖ • (‖x‖⁻¹ • x)) := by rw [hx2]
      _ = ‖x‖ ^ 2 * d.energy (‖x‖⁻¹ • x) := d.homEnergy _ _
  have hle : ‖x‖ ^ 2 * m ≤ 1 := by
    nlinarith [hmin' _ hu, hscale, hx1]
  have hsq : ‖x‖ ^ 2 ≤ m⁻¹ := by
    rw [← one_div m]
    rw [le_div_iff₀ hm]
    nlinarith
  calc dist x 0 = ‖x - (0 : E)‖ := dist_eq_norm _ _
    _ = ‖x‖ := congrArg norm (sub_zero _)
    _ ≤ Real.sqrt (m⁻¹) := by
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      exact hsq
    _ = (m⁻¹) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (m⁻¹)

/-- The ratio is continuous on the energy sphere. -/
theorem ratio_contOn_sphere (d : LevelData E) :
    ContinuousOn (ratio d) {x | d.energy x = 1} := by
  intro x hx
  have hne : x ≠ 0 := by
    intro h
    have h1 : d.energy (0 : E) = 1 := by simpa [h] using hx
    rw [(zero_laws d).1] at h1
    norm_num at h1
  have hpos : 0 < d.dissipation x := dissipation_pos d hne
  have hcd : ContinuousAt (fun y : E => d.dissipation y ^ (3 / 4 : ℝ)) x :=
    (d.contDissipation.continuousAt).rpow_const (Or.inl (ne_of_gt hpos))
  refine ContinuousAt.continuousWithinAt ?_
  exact (d.contStretching.continuousAt).div hcd
    (ne_of_gt (Real.rpow_pos_of_pos hpos _))

theorem ratio_bddAbove (d : LevelData E) {y : E} (hy : y ≠ 0) :
    BddAbove (ratio d '' {x | d.energy x = 1}) := by
  obtain ⟨x, hx⟩ := sphere_nonempty d hy
  obtain ⟨x₀, hx₀, hmax⟩ :=
    (sphere_compact d hy).exists_isMaxOn ⟨x, hx⟩ (ratio_contOn_sphere d)
  refine ⟨ratio d x₀, ?_⟩
  intro w hw
  obtain ⟨z, hz, rfl⟩ := hw
  exact isMaxOn_iff.mp hmax z hz

/-- The conductor is an upper bound for the sphere ratio. -/
theorem ratio_le_conductor (d : LevelData E) {y : E} (hy : y ≠ 0) {x : E}
    (hx : d.energy x = 1) : ratio d x ≤ conductor d := by
  refine le_trans (le_csSup (ratio_bddAbove d hy) ⟨x, hx, rfl⟩) le_sup_right

/-- The conductor sup is **attained** on the energy sphere: the optimal constant
is a maximum, hence a computable object at every level. -/
theorem conductor_attained (d : LevelData E) {y : E} (hy : y ≠ 0) :
    ∃ x, d.energy x = 1 ∧ sSup (ratio d '' {z | d.energy z = 1}) = ratio d x := by
  obtain ⟨x, hx⟩ := sphere_nonempty d hy
  obtain ⟨x₀, hx₀, hmax⟩ :=
    (sphere_compact d hy).exists_isMaxOn ⟨x, hx⟩ (ratio_contOn_sphere d)
  refine ⟨x₀, hx₀, ?_⟩
  have hm : ratio d x₀ ∈ ratio d '' {z | d.energy z = 1} :=
    ⟨x₀, hx₀, rfl⟩
  exact le_antisymm
    (csSup_le ⟨ratio d x₀, hm⟩
      (fun w hw => by obtain ⟨z, hz, rfl⟩ := hw; exact isMaxOn_iff.mp hmax z hz))
    (le_csSup (ratio_bddAbove d hy) hm)

/-- **The conductor bound**: stretching is controlled at every point of the
level by the conductor:
`S(x) ≤ C_k · energy(x)^(3/4) · dissipation(x)^(3/4)`. -/
theorem conductor_bound (d : LevelData E) (x : E) :
    d.stretching x ≤ conductor d * d.energy x ^ (3 / 4 : ℝ) *
      d.dissipation x ^ (3 / 4 : ℝ) := by
  obtain hx | hx := Classical.em (x = 0)
  · subst hx
    rw [(zero_laws d).1, (zero_laws d).2.1, (zero_laws d).2.2]
    simp only [Real.zero_rpow (show (3 / 4 : ℝ) ≠ 0 by norm_num), mul_zero]
    exact le_refl _
  · -- normalize onto the energy sphere
    have he : 0 < d.energy x := d.posEnergy x hx
    have hdy : 0 < d.dissipation x := dissipation_pos d hx
    set e : ℝ := d.energy x with heq
    set r : ℝ := e ^ (-(1 / 2 : ℝ)) with hr
    have hr0 : r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos he _)
    have hr2 : r ^ ((2 : ℕ) : ℝ) = e⁻¹ := by
      rw [hr, ← Real.rpow_mul he.le,
        show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    set y : E := r • x with hydef
    have henergy : d.energy y = 1 := by
      rw [hydef, d.homEnergy, ← Real.rpow_natCast, hr2, ← heq]
      field_simp [he.ne']
    have hstr : d.stretching y = e ^ (-(3 / 2 : ℝ)) * d.stretching x := by
      rw [hydef, d.homStretching, ← Real.rpow_natCast, hr, ← Real.rpow_mul he.le]
      rw [show (((-(1 / 2 : ℝ)) * ((3 : ℕ) : ℝ))) = (-(3 / 2) : ℝ) by norm_num]
    have hdis : d.dissipation y = e⁻¹ * d.dissipation x := by
      rw [hydef, d.homDissipation, ← Real.rpow_natCast, hr2]
    have hdyp : 0 < d.dissipation y := by
      rw [hdis]; exact mul_pos (inv_pos.mpr he) hdy
    have hb := ratio_le_conductor (y := x) (x := y) d hx henergy
    unfold Tower.ratio at hb
    rw [div_le_iff₀ (by positivity), hstr, hdis] at hb
    have hmul : conductor d * (e⁻¹ * d.dissipation x) ^ (3 / 4 : ℝ) *
        e ^ (3 / 2 : ℝ) = conductor d * e ^ (3 / 4 : ℝ) *
        d.dissipation x ^ (3 / 4 : ℝ) := by
      have h1 : (e⁻¹ * d.dissipation x) ^ (3 / 4 : ℝ) = e ^ (-(3 / 4) : ℝ) *
          d.dissipation x ^ (3 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_neg he.le]
      rw [h1]
      have h2 : (-(3 / 4) : ℝ) + (3 / 2 : ℝ) = (3 / 4 : ℝ) := by ring
      calc conductor d * (e ^ (-(3 / 4) : ℝ) * d.dissipation x ^ (3 / 4 : ℝ)) *
            e ^ (3 / 2 : ℝ)
          = conductor d * (e ^ (-(3 / 4) : ℝ) * e ^ (3 / 2 : ℝ)) *
              d.dissipation x ^ (3 / 4 : ℝ) := by ring
        _ = conductor d * e ^ ((-(3 / 4) : ℝ) + (3 / 2 : ℝ)) *
            d.dissipation x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add he]
        _ = _ := by rw [h2]
    calc
      d.stretching x = e ^ (3 / 2 : ℝ) * (e ^ (-(3 / 2 : ℝ)) * d.stretching x) := by
        rw [← mul_assoc, ← Real.rpow_add he,
          (by ring : (3 / 2 : ℝ) + (-(3 / 2) : ℝ) = 0), Real.rpow_zero, one_mul]
      _ ≤ e ^ (3 / 2 : ℝ) * (conductor d * (e⁻¹ * d.dissipation x) ^ (3 / 4 : ℝ)) := by
          gcongr
      _ = conductor d * (e⁻¹ * d.dissipation x) ^ (3 / 4 : ℝ) * e ^ (3 / 2 : ℝ) := by ring
      _ = _ := hmul

/-- A tower level conducts its own coefficient trajectory: the conductor
supplies exactly the `hconduct` hypothesis of the criterion. -/
theorem trajectory_conducts (d : LevelData E) (x : ℝ → E) (t : ℝ) :
    d.stretching (x t) ≤ conductor d * (d.energy (x t)) ^ (3 / 4 : ℝ) *
      (d.dissipation (x t)) ^ (3 / 4 : ℝ) :=
  conductor_bound d (x t)

end Tower

/-! ## 2. The subcritical conductor criterion -/

namespace Criterion

/-- Barrier (fencing) lemma: if `Z` starts strictly below `B`, is continuous on
`[0, T]`, has derivative `rate` on `(0, T]`, and every exact crossing of the
level `B` occurs at a strictly negative rate, then `Z ≤ B` on `[0, T]`. -/
private theorem not_exceed
    {Z : ℝ → ℝ} {T B : ℝ} (hT : 0 < T) (hZc : ContinuousOn Z (Icc 0 T))
    (hZ0 : Z 0 < B) (rate : ℝ → ℝ)
    (hderiv : ∀ t ∈ Ioc 0 T, HasDerivAt Z (rate t) t)
    (hcross : ∀ t ∈ Ioc 0 T, Z t = B → rate t < 0) :
    ∀ t ∈ Icc 0 T, Z t ≤ B := by
  intro t ht
  obtain ht0 | ht0 := Classical.em (t = 0)
  · subst ht0; linarith
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_refl 0, hT.le⟩
  have hcont : Tendsto Z (𝓝[Icc (0 : ℝ) T] 0) (𝓝 (Z 0)) :=
    hZc.continuousWithinAt h01
  obtain ⟨η, hη, hall⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp hcont) _ (by linarith : (0 : ℝ) < (B - Z 0) / 2)
  set δ : ℝ := min (t / 2) (η / 2) with hδdef
  have hδpos : 0 < δ := lt_min (half_pos ht') (half_pos hη)
  have hδt : δ ≤ t := le_trans (min_le_left _ _) (half_le_self ht'.le)
  have hδT : δ ≤ T := le_trans hδt ht.2
  have hδη : δ ≤ η / 2 := by
    rw [hδdef]
    exact min_le_right (t / 2) (η / 2)
  have hδmem : δ ∈ Icc (0 : ℝ) T := ⟨hδpos.le, hδT⟩
  have hZδ : Z δ < B := by
    have hd2 : dist δ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδpos]
      linarith [hδη, hη]
    have h := hall hδmem hd2
    rw [Real.dist_eq] at h
    linarith [abs_lt.mp h]
  refine image_le_of_deriv_right_lt_deriv_boundary (f := Z) (f' := rate)
    (a := δ) (b := T) ?_ ?_
    (le_of_lt hZδ) (fun x => hasDerivAt_const x B) ?_ ?_
  · exact hZc.mono (Set.Icc_subset_Icc (le_of_lt hδpos) (le_refl T))
  · intro x hx
    exact (hderiv x ⟨by linarith [hδpos, hx.1], hx.2.le⟩).hasDerivWithinAt
  · intro x hx hx'
    exact hcross x ⟨by linarith [hδpos, hx.1], hx.2.le⟩ hx'
  · exact ⟨hδt, ht.2⟩

/-- **Subcritical conductor criterion.**  Along a trajectory of the exact
enstrophy identity, the absorbed bound `S ≤ C·Z^(3/4)·D^(3/4)`, the Poincaré
bound `D ≥ poi·Z` and the subcriticality gap `C⁴·Z(0)² < ν⁴·poi` give the
uniform in-time bound `Z(t) ≤ Z(0)` on `[0, T]`.  The threshold `R` with
`C⁴·R² = ν⁴·poi` is never reached. -/
theorem subcriticalConductor_uniformBound
    {Z D S : ℝ → ℝ} {T ν C poincare : ℝ}
    (hT : 0 < T) (hν : 0 < ν) (hC : 0 ≤ C) (hpoi : 0 < poincare)
    (hZc : ContinuousOn Z (Icc 0 T))
    (hderiv : ∀ t ∈ Ioc 0 T, HasDerivAt Z (S t - ν * D t) t)
    (hZnonneg : ∀ t ∈ Icc 0 T, 0 ≤ Z t)
    (hDnonneg : ∀ t ∈ Ioc 0 T, 0 ≤ D t)
    (hconduct : ∀ t ∈ Ioc 0 T, S t ≤ C * Z t ^ (3 / 4 : ℝ) * D t ^ (3 / 4 : ℝ))
    (hpoincare : ∀ t ∈ Ioc 0 T, poincare * Z t ≤ D t)
    (hgap : C ^ 4 * Z 0 ^ 2 < ν ^ 4 * poincare) :
    ∀ t ∈ Icc 0 T, Z t ≤ Z 0 := by
  have hZ0n : 0 ≤ Z 0 := hZnonneg 0 ⟨le_refl 0, hT.le⟩
  have hν4 : 0 < ν ^ 4 := pow_pos hν 4
  -- admissible barriers: any level above `Z 0` that respects the gap
  have hbar : ∀ b : ℝ, Z 0 < b → C ^ 4 * b ^ 2 < ν ^ 4 * poincare →
      ∀ t ∈ Icc 0 T, Z t ≤ b := by
    intro b hb0 hbg t ht
    refine not_exceed hT hZc hb0 (fun t => S t - ν * D t) hderiv ?_ t ht
    intro t ht hZtB
    have hZt : 0 ≤ Z t := hZnonneg t ⟨le_of_lt ht.1, ht.2⟩
    have hDt : 0 ≤ D t := hDnonneg t ht
    have hY : C * Z t ^ (3 / 4 : ℝ) * D t ^ (3 / 4 : ℝ) ≤
        (3 * (ν * D t) + C ^ 4 * Z t ^ 3 / ν ^ 3) / 4 :=
      stretching_absorbing_young (mul_nonneg hν.le hDt) (by positivity) hC hZt hDt
        (by field_simp [hν.ne'])
    have hS : S t ≤ (3 / 4 : ℝ) * ν * D t + C ^ 4 * Z t ^ 3 / (4 * ν ^ 3) := by
      rw [show (3 * (ν * D t) + C ^ 4 * Z t ^ 3 / ν ^ 3) / 4 =
          (3 / 4 : ℝ) * ν * D t + C ^ 4 * Z t ^ 3 / (4 * ν ^ 3) by
        field_simp [hν.ne']] at hY
      linarith [hconduct t ht, hY]
    have hrate : S t - ν * D t ≤
        (Z t / (4 * ν ^ 3)) * (C ^ 4 * Z t ^ 2 - ν ^ 4 * poincare) := by
      have hp := hpoincare t ht
      have h1 : S t - ν * D t ≤ -(ν / 4) * D t + C ^ 4 * Z t ^ 3 / (4 * ν ^ 3) := by
        nlinarith [hS]
      have h2 : -(ν / 4) * D t ≤ -(poincare * ν / 4) * Z t := by nlinarith
      have h3 : -(poincare * ν / 4) * Z t + C ^ 4 * Z t ^ 3 / (4 * ν ^ 3) =
          (Z t / (4 * ν ^ 3)) * (C ^ 4 * Z t ^ 2 - ν ^ 4 * poincare) := by
        field_simp [hν.ne']; ring
      nlinarith
    have hpos : 0 < b := lt_of_le_of_lt hZ0n hb0
    rw [hZtB] at hrate
    refine lt_of_le_of_lt hrate ?_
    refine mul_neg_of_pos_of_neg ?_ ?_
    · exact div_pos hpos (by positivity)
    · nlinarith [hbg]
  intro t ht
  by_contra h
  have hgt : Z 0 < Z t := lt_of_not_ge h
  obtain hC0 | hC0 := Classical.em (C = 0)
  · -- vanishing conductor: the midpoint barrier is admissible
    have h := hbar ((Z 0 + Z t) / 2) (by linarith)
      (by rw [hC0]; norm_num; exact mul_pos hν4 hpoi) t ht
    nlinarith
  · have hCpos : 0 < C := lt_of_le_of_ne hC (fun he => hC0 he.symm)
    set R : ℝ := ν ^ 2 * Real.sqrt poincare / C ^ 2 with hRdef
    have hRpos : 0 < R := by
      rw [hRdef]
      exact div_pos (mul_pos (pow_pos hν 2) (Real.sqrt_pos.mpr hpoi)) (pow_pos hCpos 2)
    have hZR : Z 0 < R := by
      refine lt_of_not_ge (fun hge => ?_)
      have hge' : ν ^ 2 * Real.sqrt poincare ≤ C ^ 2 * Z 0 := by
        rw [hRdef, div_le_iff₀ (pow_pos hCpos 2)] at hge
        nlinarith
      have hsq : (ν ^ 2 * Real.sqrt poincare) ^ 2 = ν ^ 4 * poincare := by
        rw [mul_pow, Real.sq_sqrt hpoi.le]; ring
      have hge2 : (ν ^ 2 * Real.sqrt poincare) ^ 2 ≤ (C ^ 2 * Z 0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge' 2
      have hexp : (C ^ 2 * Z 0) ^ 2 = C ^ 4 * Z 0 ^ 2 := by ring
      linarith [hgap, hsq, hge2, hexp]
    have hCR : C ^ 4 * R ^ 2 = ν ^ 4 * poincare := by
      have hA : R * C ^ 2 = ν ^ 2 * Real.sqrt poincare := by
        rw [hRdef, div_mul_cancel₀ _ (pow_ne_zero 2 hCpos.ne')]
      calc C ^ 4 * R ^ 2 = (R * C ^ 2) ^ 2 := by ring
        _ = (ν ^ 2 * Real.sqrt poincare) ^ 2 := by rw [hA]
        _ = ν ^ 4 * poincare := by
          rw [mul_pow, Real.sq_sqrt hpoi.le]
          ring
    set b : ℝ := (Z 0 + min (Z t) R) / 2 with hbdef
    have hb0 : Z 0 < b := by
      have hm : Z 0 < min (Z t) R := lt_min hgt hZR
      linarith
    have hbr : b < R := by
      rw [hbdef]
      nlinarith [min_le_right (Z t) R, hZR]
    have hbg : C ^ 4 * b ^ 2 < ν ^ 4 * poincare := by
      rw [← hCR]
      have hb2 : b ^ 2 < R ^ 2 := by gcongr; nlinarith [hb0]
      nlinarith [hb2, pow_pos hCpos 4]
    have hh := hbar b hb0 hbg t ht
    rw [hbdef] at hh
    linarith [min_le_left (Z t) R, hgt, hh]

/-- Level-uniform form: one gap condition on the datum bound `Zmax` bounds the
enstrophy of **every** level by `Zmax`, uniformly in time. -/
theorem uniformBound_of_conductor_uniformBound
    {ι : Type*} {Z D S : ι → ℝ → ℝ} {T ν C poincare Zmax : ℝ}
    (hT : 0 < T) (hν : 0 < ν) (hC : 0 ≤ C) (hpoi : 0 < poincare) (hZmax : 0 ≤ Zmax)
    (hZc : ∀ i, ContinuousOn (Z i) (Icc 0 T))
    (hderiv : ∀ i, ∀ t ∈ Ioc 0 T, HasDerivAt (Z i) (S i t - ν * D i t) t)
    (hZnonneg : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ Z i t)
    (hDnonneg : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ D i t)
    (hconduct : ∀ i, ∀ t ∈ Ioc 0 T,
        S i t ≤ C * Z i t ^ (3 / 4 : ℝ) * D i t ^ (3 / 4 : ℝ))
    (hpoincare : ∀ i, ∀ t ∈ Ioc 0 T, poincare * Z i t ≤ D i t)
    (hdata : ∀ i, Z i 0 ≤ Zmax)
    (hgap : C ^ 4 * Zmax ^ 2 < ν ^ 4 * poincare) :
    ∀ i, ∀ t ∈ Icc 0 T, Z i t ≤ Zmax := by
  intro i t ht
  have hgi : C ^ 4 * Z i 0 ^ 2 < ν ^ 4 * poincare := by
    have h0 : 0 ≤ Z i 0 := hZnonneg i 0 ⟨le_refl 0, hT.le⟩
    have hsq : Z i 0 ^ 2 ≤ Zmax ^ 2 := by nlinarith [h0, hdata i, hZmax]
    nlinarith [pow_nonneg hC 4]
  exact le_trans (subcriticalConductor_uniformBound hT hν hC hpoi (hZc i) (hderiv i)
      (hZnonneg i) (hDnonneg i) (hconduct i) (hpoincare i) hgi t ht) (hdata i)

end Criterion

/-! ## 3. Carrier instantiation on the periodic enstrophy identity -/

open Navier.Analysis.PeriodicEnstrophyControl

/-- The unit-cell enstrophy is continuous on closed time intervals
(including `t = 0`), from the proved half-space smoothness of vorticity. -/
theorem unitCellEnstrophy_continuousOn
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p) {T : ℝ} :
    ContinuousOn (unitCellEnstrophy u) (Icc 0 T) := by
  have hew := Navier.Analysis.EuclideanPDETransport.euclideanVelocity_smoothOnNonnegativeTime
    (vorticity_smoothOnNonnegativeTime hsol)
  have hsub :
      Set.Icc 0 T ×ˢ (Set.univ : Set Navier.Analysis.EuclideanPDETransport.ESpace) ⊆
        Set.Ici 0 ×ˢ Set.univ :=
    Set.prod_mono (fun _ ht => ht.1) Set.Subset.rfl
  have hF : ContinuousOn (fun z :
      ℝ × Navier.Analysis.EuclideanPDETransport.ESpace =>
      ‖euclideanVorticity u z‖ ^ 2)
      (Set.Icc 0 T ×ˢ (Set.univ : Set Navier.Analysis.EuclideanPDETransport.ESpace)) :=
    ((hew.mono hsub).continuousOn.norm).pow 2
  have hc := Navier.Construction.PeriodicIntegration.cubeIntegral_continuousOn_Icc hF
  have hfun : (fun t => unitCellEnstrophy u t) =
      fun t => (1 / 2 : ℝ) * Navier.Construction.PeriodicIntegration.cubeIntegral
        (fun x => ‖euclideanVorticity u (t, x)‖ ^ 2) := by
    funext t
    simp only [unitCellEnstrophy, euclideanVorticity,
      Navier.Construction.PeriodicUniqueness.energy, Pi.sub_apply, Pi.zero_apply,
      sub_zero]
  have hc2 : ContinuousOn
      (fun t => (1 / 2 : ℝ) * Navier.Construction.PeriodicIntegration.cubeIntegral
        (fun x => ‖euclideanVorticity u (t, x)‖ ^ 2)) (Icc 0 T) :=
    continuousOn_const.mul hc
  have goalform : ContinuousOn (fun t => unitCellEnstrophy u t) (Icc 0 T) :=
    hfun ▸ hc2
  exact goalform

/-- **Conductor criterion on the periodic carrier.**  For an actual smooth
unforced periodic solution (`IsPeriodicClassicalSolution`), the exact enstrophy
identity plus a conductor bound and a Poincaré bound, under the subcriticality
gap `C⁴·Z(0)² < ν⁴·poi`, give a uniform-in-time enstrophy bound on `[0, T]`:
the trajectory never reaches the threshold `R = ν²√poi / C²`, so its enstrophy
never exceeds its initial value.

Residual (disclosed, not claimed): the `h → 0` transfer from the tower to the
continuum solution, and the carrier-side derivation of the Poincaré bound from
zero-mode exclusion, are the named follow-ups. -/
theorem unitCellEnstrophy_uniformBound
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {T C poincare : ℝ} (hT : 0 < T) (hν : 0 < ν) (hC : 0 ≤ C) (hpoi : 0 < poincare)
    (hconduct : ∀ t ∈ Ioc 0 T, unitCellVortexStretching u t ≤
        C * unitCellEnstrophy u t ^ (3 / 4 : ℝ) *
          unitCellVorticityDissipation u t ^ (3 / 4 : ℝ))
    (hpoincare : ∀ t ∈ Ioc 0 T,
        poincare * unitCellEnstrophy u t ≤ unitCellVorticityDissipation u t)
    (hgap : C ^ 4 * unitCellEnstrophy u 0 ^ 2 < ν ^ 4 * poincare) :
    ∀ t ∈ Icc 0 T, unitCellEnstrophy u t ≤ unitCellEnstrophy u 0 :=
  Criterion.subcriticalConductor_uniformBound (Z := unitCellEnstrophy u)
    (D := unitCellVorticityDissipation u) (S := unitCellVortexStretching u)
    hT hν hC hpoi (unitCellEnstrophy_continuousOn hsol)
    (fun _t ht => unitCellEnstrophy_hasDerivAt hsol ht.1)
    (fun t _ => unitCellEnstrophy_nonneg u t)
    (fun t _ => unitCellVorticityDissipation_nonneg u t) hconduct hpoincare hgap

/-- **Zero-conductor families are regular with a certificate.**  If the signed
stretching is nonpositive along the trajectory (`S ≤ 0`: shear-type,
two-dimensional and Beltrami-symmetry families), the conductor is `0`, the gap
condition is automatic for any datum size, and enstrophy stays bounded by its
initial value on every `[0, T]`. -/
theorem regularFamily_of_conductorZero
    {ν : ℝ} {u₀ : VelocityField} {u : VelocityEvolution} {p : PressureEvolution}
    (hsol : IsPeriodicClassicalSolution ν zeroForce u₀ u p)
    {T poincare : ℝ} (hT : 0 < T) (hν : 0 < ν) (hpoi : 0 < poincare)
    (hSnonpos : ∀ t ∈ Ioc 0 T, unitCellVortexStretching u t ≤ 0)
    (hpoincare : ∀ t ∈ Ioc 0 T,
        poincare * unitCellEnstrophy u t ≤ unitCellVorticityDissipation u t) :
    ∀ t ∈ Icc 0 T, unitCellEnstrophy u t ≤ unitCellEnstrophy u 0 :=
  unitCellEnstrophy_uniformBound (C := 0) hsol hT hν (by norm_num) hpoi
    (fun _t ht => (hSnonpos _t ht).trans (le_of_eq (by simp only [zero_mul])))
    hpoincare
    (by
      have hz : (0 : ℝ) ^ 4 * unitCellEnstrophy u 0 ^ 2 = 0 := by ring
      rw [hz]
      exact mul_pos (pow_pos hν 4) hpoi)

end Navier.Analysis.RegularityConductor
