import Navier.ZetaForcing.TriadCancellation

/-!
# Enstrophy: exact cancellation in 2D, the surviving stretching term in 3D

The enstrophy transfer of the Galerkin convective term is the pairing of
`N_S(u)(k)` with `|k|² u_{-k}`, i.e. `⟨(u·∇)u, -Δu⟩` in Fourier variables.

* `enstrophy_cancellation_2d`: on `T²`, for every symmetric finite truncation
  and every divergence-free field written through its stream amplitude
  (`u_k = a_k k^⊥`), the enstrophy transfer vanishes exactly.  This is the
  cancellation behind global regularity of 2D Navier-Stokes.
* `enstrophy_transfer_symmetrized`: on `T³` the same triad symmetry only
  reduces the transfer to the antisymmetrized form
  `Ω(u) = (i/2) Σ_{p+q+r=0} (u_p·q)(u_q·u_r)(|r|² - |q|²)`.
  This is the Fourier form of the vortex-stretching term
  `⟨(ω·∇)u, ω⟩`; the identification with the physical-space stretching
  integral is standard vector calculus and is not formalized here.
* `enstrophy_transfer_3d_ne_zero`: that term does not vanish: an explicit
  six-mode, divergence-free, conjugate-symmetric field on `T³`
  (`u_{-k} = conj u_k`) has transfer `Ω = 4`.

Nothing here bounds `Ω` or concludes anything about 3D regularity.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Navier.ZetaForcing

open Navier.Analysis.ComplexLerayProjection

/-- A sum over a finite set is zero when an involution of the set negates
the summand. -/
theorem sum_eq_zero_of_antiInvolution {X : Type*} (T : Finset X) (σ : X → X)
    (hT : ∀ x ∈ T, σ x ∈ T) (hinv : ∀ x ∈ T, σ (σ x) = x)
    (G : X → ℂ) (hG : ∀ x ∈ T, G (σ x) = -G x) :
    (∑ x ∈ T, G x) = 0 := by
  have h : (∑ x ∈ T, G x) = ∑ x ∈ T, G (σ x) :=
    Finset.sum_nbij' σ σ hT hT hinv hinv (fun x hx => by rw [hinv x hx])
  have h2 : (2 : ℂ) * (∑ x ∈ T, G x) = 0 := by
    have : (∑ x ∈ T, G (σ x)) = -(∑ x ∈ T, G x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hG
    rw [two_mul]
    nth_rewrite 2 [h]
    rw [this, add_neg_cancel]
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ## Two dimensions -/

/-- Fourier modes of `T²`. -/
abbrev Mode2 := Fin 2 → ℤ

/-- The divergence-free velocity coefficient `a_k k^⊥`, `k^⊥ = (-k₁, k₀)`. -/
def vel2 (a : Mode2 → ℂ) (k : Mode2) : Fin 2 → ℂ :=
  ![-(k 1 : ℂ) * a k, (k 0 : ℂ) * a k]

/-- `z · k` in 2D. -/
def kdot2 (z : Fin 2 → ℂ) (k : Mode2) : ℂ := ∑ i, z i * (k i : ℂ)

/-- Bilinear pairing in 2D. -/
def bdot2 (z w : Fin 2 → ℂ) : ℂ := ∑ i, z i * w i

/-- `|k|²` in 2D, as a complex number. -/
def normSq2 (k : Mode2) : ℂ := (k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2

/-- Truncated 2D convective coefficient. -/
def convN2 (S : Finset Mode2) (U : Mode2 → Fin 2 → ℂ) (k : Mode2) :
    Fin 2 → ℂ :=
  ∑ q ∈ S, if k - q ∈ S then (Complex.I * kdot2 (U (k - q)) q) • U q else 0

theorem vel2_divFree (a : Mode2 → ℂ) (k : Mode2) : kdot2 (vel2 a k) k = 0 := by
  simp [kdot2, vel2, Fin.sum_univ_two]; ring

/-- 2D triad pairs `(p, q)` with `p + q` retained. -/
def tri2 (S : Finset Mode2) : Finset (Mode2 × Mode2) :=
  (S ×ˢ S).filter fun x => x.1 + x.2 ∈ S

theorem sum_tri2 (S : Finset Mode2) (F : Mode2 → Mode2 → ℂ) :
    (∑ p ∈ S, ∑ q ∈ S, if p + q ∈ S then F p q else 0) =
      ∑ x ∈ tri2 S, F x.1 x.2 := by
  rw [tri2, Finset.sum_filter, Finset.sum_product]

/-- The scalar triad weight of the 2D enstrophy transfer. -/
def W2 (a : Mode2 → ℂ) (p q : Mode2) : ℂ :=
  let r := -(p + q)
  a p * a q * a r * ((p 0 : ℂ) * q 1 - (p 1 : ℂ) * q 0) *
    ((q 0 : ℂ) * r 0 + (q 1 : ℂ) * r 1) * normSq2 r

/-- **Enstrophy cancellation on `T²`**: for every symmetric finite
truncation and every stream amplitude `a`,
`Σ_{k ∈ S} N_S(u)(k) · |k|² u_{-k} = 0` with `u_k = a_k k^⊥`. -/
theorem enstrophy_cancellation_2d {S : Finset Mode2}
    (hS : ∀ k ∈ S, -k ∈ S) (a : Mode2 → ℂ) :
    (∑ k ∈ S, bdot2 (convN2 S (vel2 a) k) (normSq2 k • vel2 a (-k))) = 0 := by
  -- expand into a triad sum
  have hexp : ∀ k, bdot2 (convN2 S (vel2 a) k) (normSq2 k • vel2 a (-k)) =
      ∑ q ∈ S, if k - q ∈ S then
        Complex.I * W2 a (k - q) q else 0 := by
    intro k
    simp only [convN2, bdot2, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, W2, kdot2,
        vel2, normSq2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.neg_apply, Pi.sub_apply, sub_add_cancel, neg_neg]
      push_cast
      ring
    · simp
  simp_rw [hexp]
  rw [sum_triad_reindex S (fun p q => Complex.I * W2 a p q), sum_tri2]
  -- split the weight using `2 q·r = |p|² - |q|² - |r|²`
  have hsplit : ∀ p q : Mode2, Complex.I * W2 a p q =
      (Complex.I / 2) *
        (a p * a q * a (-(p + q)) * ((p 0 : ℂ) * q 1 - (p 1 : ℂ) * q 0) *
          (normSq2 p * normSq2 (-(p + q)))) -
      (Complex.I / 2) *
        (a p * a q * a (-(p + q)) * ((p 0 : ℂ) * q 1 - (p 1 : ℂ) * q 0) *
          (normSq2 q * normSq2 (-(p + q)))) -
      (Complex.I / 2) *
        (a p * a q * a (-(p + q)) * ((p 0 : ℂ) * q 1 - (p 1 : ℂ) * q 0) *
          (normSq2 (-(p + q)) * normSq2 (-(p + q)))) := by
    intro p q
    simp only [W2, normSq2, Pi.neg_apply, Pi.add_apply]
    push_cast
    ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have memT : ∀ x ∈ tri2 S, x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 + x.2 ∈ S := by
    intro x hx
    simp only [tri2, Finset.mem_filter, Finset.mem_product] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have mkT : ∀ x : Mode2 × Mode2, x.1 ∈ S → x.2 ∈ S → x.1 + x.2 ∈ S →
      x ∈ tri2 S := by
    intro x h1 h2 h3
    simp only [tri2, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨h1, h2⟩, h3⟩
  -- (p ↔ r): the `|p|²|r|²` piece
  have A2 : (∑ x ∈ tri2 S, (Complex.I / 2) *
      (a x.1 * a x.2 * a (-(x.1 + x.2)) *
        ((x.1 0 : ℂ) * x.2 1 - (x.1 1 : ℂ) * x.2 0) *
        (normSq2 x.1 * normSq2 (-(x.1 + x.2))))) = 0 := by
    refine sum_eq_zero_of_antiInvolution _ (fun x => (-(x.1 + x.2), x.2))
      ?_ ?_ _ ?_
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := memT x hx
      refine mkT _ (hS _ h3) h2 ?_
      simpa using hS _ h1
    · intro x _; ext <;> simp
    · intro x _
      simp only [neg_add_rev, neg_neg, normSq2, Pi.add_apply, Pi.neg_apply,
        add_neg_cancel_right]
      push_cast
      ring_nf
  -- (q ↔ r): the `|q|²|r|²` piece
  have A3 : (∑ x ∈ tri2 S, (Complex.I / 2) *
      (a x.1 * a x.2 * a (-(x.1 + x.2)) *
        ((x.1 0 : ℂ) * x.2 1 - (x.1 1 : ℂ) * x.2 0) *
        (normSq2 x.2 * normSq2 (-(x.1 + x.2))))) = 0 := by
    refine sum_eq_zero_of_antiInvolution _ (fun x => (x.1, -(x.1 + x.2)))
      ?_ ?_ _ ?_
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := memT x hx
      refine mkT _ h1 (hS _ h3) ?_
      simpa using hS _ h2
    · intro x _; ext <;> simp
    · intro x _
      simp only [neg_add_rev, neg_neg, normSq2, Pi.add_apply, Pi.neg_apply,
        add_neg_cancel_left]
      push_cast
      ring_nf
  -- (p ↔ q): the `|r|⁴` piece
  have A1 : (∑ x ∈ tri2 S, (Complex.I / 2) *
      (a x.1 * a x.2 * a (-(x.1 + x.2)) *
        ((x.1 0 : ℂ) * x.2 1 - (x.1 1 : ℂ) * x.2 0) *
        (normSq2 (-(x.1 + x.2)) * normSq2 (-(x.1 + x.2))))) = 0 := by
    refine sum_eq_zero_of_antiInvolution _ (fun x => (x.2, x.1)) ?_ ?_ _ ?_
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := memT x hx
      exact mkT _ h2 h1 (by simpa [add_comm] using h3)
    · intro x _; rfl
    · intro x _
      simp only [add_comm x.2 x.1]
      ring
  rw [A1, A2, A3]
  ring

/-! ## Three dimensions -/

/-- 3D enstrophy transfer `Σ_{k ∈ S} N_S(u)(k) · |k|² u_{-k}`. -/
def enstrophyTransfer (S : Finset Mode) (u : Coeffs) : ℂ :=
  ∑ k ∈ S, bdot (convN S u k) (normSq3 k • u (-k))

/-- **The 3D failure term, written out.**  For a symmetric truncation and a
divergence-free field, the enstrophy transfer is exactly the antisymmetrized
triad sum `(i/2) Σ_{p+q+r=0} (u_p·q)(u_q·u_r)(|r|² - |q|²)`.  In 2D the extra
stream-function structure kills it (`enstrophy_cancellation_2d`); in 3D it
survives (`enstrophy_transfer_3d_ne_zero`). -/
theorem enstrophy_transfer_symmetrized {S : Finset Mode} (hS : Symmetric S)
    (u : Coeffs) (hu : DivFreeOn S u) :
    enstrophyTransfer S u =
      ∑ p ∈ S, ∑ q ∈ S, if p + q ∈ S then
        (Complex.I / 2) * (kdot (u p) q * bdot (u q) (u (-(p + q))) *
          (normSq3 (-(p + q)) - normSq3 q)) else 0 := by
  have hexp : ∀ k, bdot (convN S u k) (normSq3 k • u (-k)) =
      ∑ q ∈ S, if k - q ∈ S then Complex.I *
        (kdot (u (k - q)) q * bdot (u q) (u (-((k - q) + q))) *
          normSq3 (-((k - q) + q))) else 0 := by
    intro k
    simp only [convN, bdot, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · rw [sub_add_cancel, normSq3_neg]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · simp
  unfold enstrophyTransfer
  simp_rw [hexp]
  rw [sum_triad_reindex S (fun p q => Complex.I *
    (kdot (u p) q * bdot (u q) (u (-(p + q))) * normSq3 (-(p + q))))]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 := hu p hp
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  set T := S.filter (fun q => p + q ∈ S) with hT
  set X : Mode → ℂ := fun q => bdot (u q) (u (-(p + q))) with hX
  -- swap `q ↔ r`
  have hswap : (∑ q ∈ T, Complex.I * (kdot (u p) q * X q *
      normSq3 (-(p + q)))) =
      ∑ q ∈ T, -(Complex.I * (kdot (u p) q * X q * normSq3 q)) := by
    refine Finset.sum_nbij' (fun q => -(p + q)) (fun q => -(p + q))
      ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [hT, Finset.mem_filter] at hq ⊢
      refine ⟨hS _ hq.2, ?_⟩
      rw [show p + -(p + q) = -q by abel]; exact hS _ hq.1
    · intro q hq
      simp only [hT, Finset.mem_filter] at hq ⊢
      refine ⟨hS _ hq.2, ?_⟩
      rw [show p + -(p + q) = -q by abel]; exact hS _ hq.1
    · intro q _; simp
    · intro q _; simp
    · intro q _
      simp only [hX]
      rw [show -(p + -(p + q)) = q by abel, bdot_comm (u (-(p + q))) (u q),
        kdot_neg, kdot_add, hp0]
      ring
  have : (∑ q ∈ T, Complex.I * (kdot (u p) q * X q * normSq3 (-(p + q)))) =
      ∑ q ∈ T, (Complex.I / 2) *
        (kdot (u p) q * X q * (normSq3 (-(p + q)) - normSq3 q)) := by
    have h2 : (∑ q ∈ T, (Complex.I / 2) *
        (kdot (u p) q * X q * (normSq3 (-(p + q)) - normSq3 q))) =
        (1 / 2 : ℂ) * ((∑ q ∈ T, Complex.I * (kdot (u p) q * X q *
          normSq3 (-(p + q)))) +
          ∑ q ∈ T, -(Complex.I * (kdot (u p) q * X q * normSq3 q))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [h2, ← hswap]
    ring
  exact this

/-- The explicit 3D witness: modes `±p, ±q, ±r` with `p = (1,0,0)`,
`q = (0,1,0)`, `r = -(p+q)`. -/
def witnessModes : Finset Mode :=
  {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![-1, -1, 0], ![1, 1, 0]}

/-- Coefficients: `u_{±p} = (0,-1,-1)`, `u_{±q} = (-1,0,-1)`,
`u_{±r} = ±i(-1,1,-1)`; conjugate-symmetric and divergence-free. -/
def witnessField (k : Mode) : ComplexSpace :=
  if k = ![1, 0, 0] ∨ k = ![-1, 0, 0] then ![0, -1, -1]
  else if k = ![0, 1, 0] ∨ k = ![0, -1, 0] then ![-1, 0, -1]
  else if k = ![-1, -1, 0] then ![-Complex.I, Complex.I, -Complex.I]
  else if k = ![1, 1, 0] then ![Complex.I, -Complex.I, Complex.I]
  else 0

theorem witness_symmetric : Symmetric witnessModes := by
  intro k hk
  simp only [witnessModes, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
  rcases hk with h | h | h | h | h | h <;> subst h <;> decide

theorem witness_divFree : DivFreeOn witnessModes witnessField := by
  intro k hk
  simp only [witnessModes, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h | h | h | h | h <;> subst h <;>
    simp [kdot, witnessField, Fin.sum_univ_three]

theorem witness_conj (k : Mode) :
    witnessField (-k) = fun i => (starRingEnd ℂ) (witnessField k i) := by
  by_cases h1 : k = ![1, 0, 0]
  · subst h1; ext i; fin_cases i <;> simp [witnessField] <;> decide
  by_cases h2 : k = ![-1, 0, 0]
  · subst h2; ext i; fin_cases i <;> simp [witnessField] <;> decide
  by_cases h3 : k = ![0, 1, 0]
  · subst h3; ext i; fin_cases i <;> simp [witnessField] <;> decide
  by_cases h4 : k = ![0, -1, 0]
  · subst h4; ext i; fin_cases i <;> simp [witnessField] <;> decide
  by_cases h5 : k = ![-1, -1, 0]
  · subst h5; ext i; fin_cases i <;> simp [witnessField] <;> decide
  by_cases h6 : k = ![1, 1, 0]
  · subst h6; ext i; fin_cases i <;> simp [witnessField] <;> decide
  have hn1 : -k ≠ ![1, 0, 0] := fun h => h2 (by rw [← neg_neg k, h]; decide)
  have hn2 : -k ≠ ![-1, 0, 0] := fun h => h1 (by rw [← neg_neg k, h]; decide)
  have hn3 : -k ≠ ![0, 1, 0] := fun h => h4 (by rw [← neg_neg k, h]; decide)
  have hn4 : -k ≠ ![0, -1, 0] := fun h => h3 (by rw [← neg_neg k, h]; decide)
  have hn5 : -k ≠ ![-1, -1, 0] := fun h => h6 (by rw [← neg_neg k, h]; decide)
  have hn6 : -k ≠ ![1, 1, 0] := fun h => h5 (by rw [← neg_neg k, h]; decide)
  ext i
  simp [witnessField, h1, h2, h3, h4, h5, h6, hn1, hn2, hn3, hn4, hn5, hn6]

/-- **Vortex stretching survives in 3D**: the explicit field has enstrophy
transfer exactly `4`, so the 2D cancellation has no 3D analogue. -/
theorem enstrophy_transfer_3d_eq_four :
    enstrophyTransfer witnessModes witnessField = 4 := by
  simp only [enstrophyTransfer, convN, witnessModes]
  simp [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    witnessField, bdot, kdot, normSq3, Fin.sum_univ_three]
  ring_nf
  simp [Complex.ext_iff]
  norm_num

theorem enstrophy_transfer_3d_ne_zero :
    enstrophyTransfer witnessModes witnessField ≠ 0 := by
  rw [enstrophy_transfer_3d_eq_four]; norm_num

end Navier.ZetaForcing
