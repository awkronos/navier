import Mathlib.Basic.Complex.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.NormNum

/-!
A finite compass for a marked two-port record. Quadrature signs certify an
interval only; a port change requires independent marked connectivity data.
In the language of Hodge family observations, the quadrature and port
projections distinguish different fibers. No continuum or cross-project
dependency is assumed.
-/

namespace Navier.Hopf.SignedReconnectionCompass

/-- In-phase and quarter-turned readings in one fixed oriented frame. -/
def quadratures (z : ℂ) : ℝ × ℝ := (z.re, (Complex.I * z).re)

theorem quadratures_eq (z : ℂ) : quadratures z = (z.re, -z.im) := by
  simp [quadratures, Complex.mul_re]

theorem quarter_turn (z : ℂ) :
    quadratures (Complex.I * z) = ((quadratures z).2, -(quadratures z).1) := by
  simp [quadratures_eq, Complex.mul_re, Complex.mul_im]

theorem quadratures_injective : Function.Injective quadratures := by
  intro a b h
  rw [quadratures_eq, quadratures_eq, Prod.mk.injEq] at h
  exact Complex.ext h.1 (neg_injective h.2)

/-- Both endpoint tests are sharp, including intervals touching zero. -/
theorem closed_interval_sign {lo hi : ℝ} (h : lo ≤ hi) :
    ((∀ x ∈ Set.Icc lo hi, 0 < x) ↔ 0 < lo) ∧
    ((∀ x ∈ Set.Icc lo hi, x < 0) ↔ hi < 0) := by
  exact ⟨⟨fun t => t lo ⟨le_rfl, h⟩, fun t _ hx => lt_of_lt_of_le t hx.1⟩,
    ⟨fun t => t hi ⟨h, le_rfl⟩, fun t _ hx => lt_of_le_of_lt hx.2 t⟩⟩

/-- Each pairing is a permutation of *marked* ports, not an unlabeled count. -/
structure Snapshot where
  amplitude : ℂ
  signedFlux : ℝ
  ports : Equiv.Perm Bool

/-- Public readout preserving both continuous readings and the separate marked action. -/
def compass (s : Snapshot) : (ℝ × ℝ) × ℝ × Equiv.Perm Bool :=
  (quadratures s.amplitude, s.signedFlux, s.ports)

/-- Endpoint comparison only: two intervening swaps can cancel. -/

def NetPairingChanged (before after : Snapshot) : Prop := before.ports ≠ after.ports

theorem net_pairing_changed_iff_mark_changed (before after : Snapshot) :
    NetPairingChanged before after ↔ ∃ port, before.ports port ≠ after.ports port := by
  classical
  constructor
  · intro h
    by_contra! hall
    exact h (Equiv.ext hall)
  · rintro ⟨port, h⟩ he
    exact h (congrArg (fun p : Equiv.Perm Bool => p port) he)

/-- Positive recorded flux, a nonzero transverse reading and sign reversal can coexist
with unchanged marked connectivity. The signed flux is separate input data. -/
theorem leak_without_net_pairing_change :
    ∃ before after : Snapshot,
      (quadratures before.amplitude).1 < 0 ∧
      0 < (quadratures after.amplitude).1 ∧
      (quadratures after.amplitude).2 ≠ 0 ∧ 0 < after.signedFlux ∧
      ¬ NetPairingChanged before after := by
  refine ⟨⟨-1 + Complex.I, 0, Equiv.refl Bool⟩, ⟨1 + Complex.I, 1, Equiv.refl Bool⟩, ?_⟩
  norm_num [quadratures_eq, NetPairingChanged, Complex.add_re, Complex.add_im]

/-- Identical amplitude data can also coexist with a genuine change of marked ports. -/
theorem net_pairing_change_in_observation_fiber :
    ∃ before after : Snapshot,
      quadratures before.amplitude = quadratures after.amplitude ∧
      before.signedFlux = after.signedFlux ∧ NetPairingChanged before after := by
  refine ⟨⟨1, 0, Equiv.refl Bool⟩, ⟨1, 0, Equiv.swap false true⟩, rfl, rfl, ?_⟩
  rw [net_pairing_changed_iff_mark_changed]
  exact ⟨false, by decide⟩

end Navier.Hopf.SignedReconnectionCompass
