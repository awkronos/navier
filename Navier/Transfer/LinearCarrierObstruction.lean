import Navier.Transfer.ScaledPeriodicObstruction

/-!
## AB-IMPROVE-1213 carrier bridge: the linear-carrier obstruction

Lane AB-IMPROVE-1213 (analysis leg), branch `lane/AB-IMPROVE-1213`.

The Alpöge–Buckmaster package transfers its whole-space breakdown to the torus
by the scalar parabolic localization `u_per = L · u(L² t, L x)`.  The reverse
direction — periodic-side breakdown data carried to a whole-space classical
solution by any dilation — is refuted in-tree for scalar dilations by
`SolNavierTransport.no_scaled_periodic_classical_solution`
(Navier/Transfer/ScaledPeriodicObstruction.lean, landed 81081dd).

This file extends that refutation from scalar dilations `x ↦ c • x` to **every
invertible linear carrier map** `A : Space ≃ₗ[ℝ] Space`, i.e. to the whole
self-similar/anisotropic-dilation transport family `u_space(x, t) = a ·
u_per(t + t₀, A x)` at once: any nonzero period vector `v` of the periodic
field pulls back along `A` to the nonzero period `A.symm v` of the transformed
trace, and a Schwartz field with a nonzero period is zero.  Consequences for
the bridge question (torus witness → alternatives A/B):

* no exact change of variables transports periodic breakdown data to an
  admissible (Schwartz) whole-space datum; the `a = 0` and singular-`A`
  escapes are excluded by `u₀ ≠ 0` and `A` being a linear equivalence;
* a periodic-side witness therefore hits **B (and D via the landed pair)**
  directly, and can reach **A (and C)** only through a construction that
  genuinely breaks periodicity — the growing-period `L → ∞` localization
  limit, or a lattice-extension/gluing whose mild-self-map defect must be
  bounded (the machinery of `Navier/Transfer/MildSelfMapTransport.lean` and
  `MildSelfMapDefectBudget.lean`).  No scaling lemma can substitute for it.

No PDE or terminal bound is assumed; the obstruction is an initial-trace
statement, so it refutes the transport route, not the A endpoint itself.
-/

noncomputable section

namespace SolNavierTransport

/-- A nonzero Schwartz field cannot agree anywhere with a linear transform
`x ↦ a • g (A x)` of a field `g` that has one nonzero period `v`, for any
invertible linear carrier `A`.  The pulled-back period `A.symm v` is nonzero
because `A.symm` is injective; the scalar case is `A = c • LinearEquiv.refl`. -/
theorem no_linear_periodic_initial_trace
    (f : SchwartzMap (Fin 3 → ℝ) (Fin 3 → ℝ)) (hf : f ≠ 0)
    (g : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (v : Fin 3 → ℝ) (hv : v ≠ 0) (hperiod : ∀ x, g (x + v) = g x)
    (A : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (a : ℝ) :
    ¬ (∀ x, f x = a • g (A x)) := by
  intro htrace
  have hw : A.symm v ≠ 0 := fun he => hv (by rw [← A.apply_symm_apply v, he, LinearEquiv.map_zero])
  apply hf
  apply schwartz_eq_zero_of_nonzero_translation f (A.symm v) hw
  intro x
  rw [htrace, htrace, map_add, LinearEquiv.apply_symm_apply, hperiod]

/-- Exact endpoint form: with `u` periodic at time `t₀` in direction `v ≠ 0`,
no invertible linear carrier `A` and amplitude `a` make the transformed field
`(fun t x ↦ a • u (t + t₀) (A x))` match a nonzero Schwartz datum `u₀`, so the
transformed pair cannot be an `IsClassicalSolution` for `u₀` at all — the
failure is already at clause `initial_condition`, for every time reparametrization
fixing `t₀` at `t = 0`.  This refutes the whole dilation-transport bridge, not
the A endpoint. -/
theorem no_linear_periodic_classical_solution
    (ν : ℝ) (force : Navier.ForceField)
    (u₀ : Navier.SchwartzVelocity) (hu₀ : u₀ ≠ 0)
    (u : Navier.VelocityEvolution) (p : Navier.PressureEvolution)
    (v : Navier.Space) (hv : v ≠ 0) (t₀ : ℝ)
    (hperiod : ∀ x, u t₀ (x + v) = u t₀ x)
    (A : Navier.Space ≃ₗ[ℝ] Navier.Space) (a : ℝ) :
    ¬ Navier.IsClassicalSolution ν force u₀
        (fun t x => a • u (t + t₀) (A x)) p := by
  intro hsol
  apply no_linear_periodic_initial_trace u₀ hu₀ (u t₀) v hv hperiod A a
  intro x
  simpa using (hsol.initial_condition x).symm

#print axioms SolNavierTransport.no_linear_periodic_initial_trace
#print axioms SolNavierTransport.no_linear_periodic_classical_solution

end SolNavierTransport
