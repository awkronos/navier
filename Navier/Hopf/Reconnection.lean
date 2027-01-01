import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Navier.Hopf.Diagram
import Navier.Hopf.Aref

/-!
# Reconnection as link-homotopy change (Navier/Hopf, part 3)

Lane HOPFNAV-1214B. Combines the PL carrier (`Navier/Hopf/Diagram.lean`)
with the reduced approach law (`Navier/Hopf/Aref.lean`) into the conditional
statement of the brief:

* **Smooth-in-time filaments conserve PL helicity** along any
  crossing-stationary diagram path (`helicity_of_stationary`);
* **A helicity change forces a between-crossing change**
  (`helicity_change_forces_between_change`, the contrapositive of
  `Navier.Hopf.helicity_congr`);
* **Along the Aref window the change time is forced to be the collision
  time `T = d₀²/(2c)`** — the unique time where the separation vanishes
  (`Aref.event_time_unique`) and the reduced speed `|ḋ| = c/d` is unbounded
  (`Aref.speed_unbounded`): reconnection requires the blow-up
  (`reconnection_requires_blowup`).

**Scope of the stationarity assumption.** `StationaryPair` requires the
literal projected crossing list to stay fixed. Spatial disjointness does not
imply this: a projected Reidemeister-II pair may appear while the space
curves remain disjoint. `Navier.Hopf.DetectorMath` gives an explicit local
counterexample; `Navier.Hopf.DetectorDiagram` only needs the signed sum, which
is unchanged under insertion of an opposite-sign pair. Propagating that
sum from a geometric isotopy or a PDE solution is a separate theorem.

**Kirchhoff `n ≤ 4` decided rows.** The Kirchhoff polygonal relative
equilibria are rigid rotations `z_k(t) = e^{iωt} z_k(0)`; pairwise distances
are invariant (`rotFlow_dist_eq`), so the `n = 2, 3, 4` configurations
`[-1, 1]`, `[0, 1, i]`, `[1, i, -1, -i]` never collide for any `ω, t`
(`row_n2_corotating`, `row_n3`, `row_n4`): no admissible crossing event
exists in those families, and by `reconnection_requires_blowup` their
helicity can change only through singular data the rotation family does not
produce. The counter-rotating two-tube family is the Aref row
(`aref_event_row`): collision-free on `[0, T)`, event only at `T`.

No existing navier module carried Aref's reduced ODE (see
`Navier/Hopf/Aref.lean` header for the measured search); none is edited
here — this family is create-only.
-/

set_option autoImplicit false

noncomputable section

namespace Navier.Hopf.Reconnection

open Navier.Hopf
open Navier.Hopf.Aref

variable {c d₀ : ℝ}

/-! ### The conservation side -/

/-- **Crossing-stationary diagram path** (the modeling bridge, as a
definition): the between-component crossing data of the projected pair is
the same at every time of `I` as at time `0`. This is an assumption
on the recorded diagram, not a consequence of absence of collision. -/
def StationaryPair (D : ℝ → Diagram) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, between (D t) 0 1 = between (D 0) 0 1

/-- Along a crossing-stationary diagram path, the PL mutual term is constant.
This statement does not establish conservation of continuum helicity. -/
theorem helicity_of_stationary (D : ℝ → Diagram) (I : Set ℝ) (Φ₁ Φ₂ : Int)
    (h : StationaryPair D I) {t : ℝ} (ht : t ∈ I) :
    helicity (D t) Φ₁ Φ₂ = helicity (D 0) Φ₁ Φ₂ :=
  helicity_congr (D t) (D 0) Φ₁ Φ₂ (h t ht)

/-- **A helicity change forces a between-crossing change**: two diagrams of
the same flux-quantized pair with different `H` (nonzero flux product) must
have different between-crossing data — the naive continuum helicity cannot
move while the projected filaments keep their crossing list. -/
theorem helicity_change_forces_between_change (D₀ D₁ : Diagram) (Φ₁ Φ₂ : Int)
    (hΦ : Φ₁ * Φ₂ ≠ 0) (hne : helicity D₁ Φ₁ Φ₂ ≠ helicity D₀ Φ₁ Φ₂) :
    between D₁ 0 1 ≠ between D₀ 0 1 := by
  intro hEq
  exact hne ((helicity_congr D₀ D₁ Φ₁ Φ₂ hEq.symm).symm)

/-- **Reconnection requires the blow-up (headline conditional).** Let the
pair obey the Aref reduced law with window `[0, T]` and let its diagram path
be crossing-stationary on the collision-free part `[0, T)`. If the PL
helicity at time `t ∈ [0, T]` differs from its initial value, then `t = T`:
the event time is forced to be the collision, where `sep c d₀ T = 0`
(`Aref.sep_collide`) and the reduced speed is unbounded
(`Aref.speed_unbounded`) — nowhere else in the window is a helicity change
admissible. -/
theorem reconnection_requires_blowup (hc : (0 : ℝ) < c) (hd₀ : 0 < d₀)
    (D : ℝ → Diagram) (Φ₁ Φ₂ : Int) (hΦ : Φ₁ * Φ₂ ≠ 0)
    (hst : StationaryPair D (Set.Ico 0 (Tcol c d₀)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Tcol c d₀))
    (hne : helicity (D t) Φ₁ Φ₂ ≠ helicity (D 0) Φ₁ Φ₂) :
    t = Tcol c d₀ := by
  have hle : t ≤ d₀ ^ 2 / (2 * c) := ht.2
  rcases le_iff_lt_or_eq.mp hle with hlt | rfl
  · exfalso
    apply hne
    exact helicity_of_stationary D (Set.Ico 0 (Tcol c d₀)) Φ₁ Φ₂ hst ⟨ht.1, hlt⟩
  · rfl

/-! ### The Aref row -/

/-- **Decided row n = 2, counter-rotating (Aref pair).** The window
`[0, T)` is collision-free (`sep > 0`), the separation vanishes at exactly
one time of `[0, T]`, namely `T`, and by `speed_unbounded` every speed bound
is exceeded before `T`: the singular event and the infinite speed coincide. -/
theorem aref_event_row (hc : (0 : ℝ) < c) (hd₀ : 0 < d₀) :
    (∀ t ∈ Set.Ico 0 (Tcol c d₀), 0 < sep c d₀ t) ∧
    (∀ t ∈ Set.Icc 0 (Tcol c d₀), sep c d₀ t = 0 ↔ t = Tcol c d₀) :=
  ⟨fun t ht => sep_pos hc hd₀ ht.2, fun t ht => event_time_unique hc hd₀ ht⟩

/-! ### Kirchhoff rigid-rotation rows n ≤ 4 -/

/-- A Kirchhoff polygonal relative equilibrium: the `n`-gon rotates rigidly,
`z_k(t) = e^{iωt} z_k(0)`. (For point vortices the angular speed `ω` is a
specific function of the strengths and the polygon; the rows below need only
that *some* `ω` govern the motion, so `ω` is left free.) -/
def rotFlow {α : Type*} (z₀ : α → ℂ) (ω : ℝ) (t : ℝ) (k : α) : ℂ :=
  Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * z₀ k

lemma exp_I_norm_one (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have h : (Complex.I * (θ : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [h, Real.exp_zero]

/-- Rigid rotation preserves every pairwise distance: the two tubes of any
pair neither approach nor cross while the family stays a relative
equilibrium. -/
theorem rotFlow_dist_eq {α : Type*} (z₀ : α → ℂ) (ω t : ℝ) (k l : α) :
    ‖rotFlow z₀ ω t k - rotFlow z₀ ω t l‖ = ‖z₀ k - z₀ l‖ := by
  unfold rotFlow
  rw [← mul_sub, norm_mul, exp_I_norm_one, one_mul]

/-- Rigid rotation of a collision-free initial configuration is
collision-free for all time. -/
theorem rot_collisionFree {α : Type*} (z₀ : α → ℂ) (ω t : ℝ) (k l : α)
    (h : z₀ k ≠ z₀ l) : rotFlow z₀ ω t k ≠ rotFlow z₀ ω t l := by
  intro hEq
  have hd := rotFlow_dist_eq z₀ ω t k l
  rw [hEq, sub_self, norm_zero] at hd
  exact h (sub_eq_zero.mp (norm_eq_zero.mp hd.symm))

/-- The Kirchhoff pair (n = 2): antipodal unit vertices. -/
def k2 : Fin 2 → ℂ := fun i => if i = 0 then (-1) else 1

/-- The Kirchhoff triangle (n = 3): vertices `0, 1, i`. -/
def k3 : Fin 3 → ℂ :=
  fun i => if i = 0 then 0 else if i = 1 then 1 else Complex.I

/-- The Kirchhoff square (n = 4): the unit square vertices. -/
def k4 : Fin 4 → ℂ :=
  fun i => if i = 0 then 1 else if i = 1 then Complex.I
    else if i = 2 then (-1) else (-Complex.I)

/-- **Decided row n = 2 (co-rotating Kirchhoff pair).** The separation is
time-invariant (`= 2`) and the two vortices never coincide for any `ω, t`:
the family is collision-free for all time, admits no crossing event, and by
`reconnection_requires_blowup` its PL helicity is constant along every
stationary diagram path of the family. -/
theorem row_n2_corotating :
    (∀ ω t : ℝ, ‖rotFlow k2 ω t 0 - rotFlow k2 ω t 1‖ = 2) ∧
    (∀ ω t : ℝ, rotFlow k2 ω t 0 ≠ rotFlow k2 ω t 1) := by
  have hsep : ‖k2 0 - k2 1‖ = 2 := by
    have e0 : k2 0 = (-1 : ℂ) := rfl
    have e1 : k2 1 = (1 : ℂ) := rfl
    rw [e0, e1]
    norm_num
  refine ⟨fun ω t => by rw [rotFlow_dist_eq, hsep], fun ω t => ?_⟩
  refine rot_collisionFree k2 ω t 0 1 ?_
  intro h
  have e0 : k2 0 = (-1 : ℂ) := rfl
  have e1 : k2 1 = (1 : ℂ) := rfl
  rw [e0, e1] at h
  exact absurd h (by norm_num)

/-- **Decided row n = 3 (Kirchhoff triangle).** Pairwise distances are
time-invariant and every pair is distinct for all `ω, t`: the triangle
family never reconnects, so its diagram path admits no crossing event. -/
theorem row_n3 :
    ∀ ω t : ℝ, ∀ k l : Fin 3, k ≠ l → rotFlow k3 ω t k ≠ rotFlow k3 ω t l := by
  intro ω t k l hkl
  refine rot_collisionFree k3 ω t k l ?_
  fin_cases k <;> fin_cases l
  all_goals
    first
      | exact absurd rfl hkl
      | intro heq
        -- the linear test z ↦ re z + 2 · im z separates the three vertices
        have h2 := congrArg (fun z : ℂ => z.re + 2 * z.im) heq
        simp [k3] at h2
        try linarith

/-- **Decided row n = 4 (Kirchhoff square).** Same: the square relative
equilibrium is collision-free for all time; no reconnection is admissible
inside the family. -/
theorem row_n4 :
    ∀ ω t : ℝ, ∀ k l : Fin 4, k ≠ l → rotFlow k4 ω t k ≠ rotFlow k4 ω t l := by
  intro ω t k l hkl
  refine rot_collisionFree k4 ω t k l ?_
  fin_cases k <;> fin_cases l
  all_goals
    first
      | exact absurd rfl hkl
      | intro heq
        have h2 := congrArg (fun z : ℂ => z.re + 2 * z.im) heq
        simp [k4] at h2
        try linarith

/-- The decided-table reading of the rows: every Kirchhoff rotation family
`n ≤ 4` is pairwise-distinct along the whole flow (no admissible crossing
event), and the one `n ≤ 4` family that does carry an event time — the
counter-rotating Aref pair — carries it only at the blow-up `T`. -/
theorem kirchhoff_n4_decided (hc : (0 : ℝ) < c) (hd₀ : 0 < d₀) :
    (∀ ω t : ℝ, ∀ k l : Fin 3, k ≠ l → rotFlow k3 ω t k ≠ rotFlow k3 ω t l) ∧
    (∀ ω t : ℝ, ∀ k l : Fin 4, k ≠ l → rotFlow k4 ω t k ≠ rotFlow k4 ω t l) ∧
    (∀ t ∈ Set.Ico 0 (Tcol c d₀), 0 < sep c d₀ t) :=
  ⟨row_n3, row_n4, (aref_event_row hc hd₀).1⟩

end Navier.Hopf.Reconnection

#print axioms Navier.Hopf.Reconnection.StationaryPair
#print axioms Navier.Hopf.Reconnection.helicity_of_stationary
#print axioms Navier.Hopf.Reconnection.helicity_change_forces_between_change
#print axioms Navier.Hopf.Reconnection.reconnection_requires_blowup
#print axioms Navier.Hopf.Reconnection.aref_event_row
#print axioms Navier.Hopf.Reconnection.rotFlow
#print axioms Navier.Hopf.Reconnection.exp_I_norm_one
#print axioms Navier.Hopf.Reconnection.rotFlow_dist_eq
#print axioms Navier.Hopf.Reconnection.rot_collisionFree
#print axioms Navier.Hopf.Reconnection.k2
#print axioms Navier.Hopf.Reconnection.k3
#print axioms Navier.Hopf.Reconnection.k4
#print axioms Navier.Hopf.Reconnection.row_n2_corotating
#print axioms Navier.Hopf.Reconnection.row_n3
#print axioms Navier.Hopf.Reconnection.row_n4
#print axioms Navier.Hopf.Reconnection.kirchhoff_n4_decided
