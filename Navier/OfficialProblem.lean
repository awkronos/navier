import Navier.Problem

/-!
# Formal Fefferman alternatives A--D

This module leaves `Navier.ProblemStatements.WholeSpaceGlobalRegularity` unchanged and defines non-inhabited
proposition surfaces for the sibling alternatives B, C, and D.  The definitions
follow Fefferman's clauses (1)--(11), including the pressure-periodicity
erratum.  They do not assert that the chosen Mathlib conventions are equivalent
to the official coordinatewise or quotient-space wording.

In particular, the periodic alternatives use clauses (10) and (11), which do
not include the whole-space bounded-energy clause (7).  No whole-space
Lebesgue integral is imported into B or D.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff

namespace Navier

/-- The closed nonnegative-time spacetime domain used by the existing problem
encoding and by the force-data predicates below. -/
def nonnegativeSpacetime : Set (ℝ × Space) :=
  (Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set Space)

/-- A spacetime force is `C∞` on the nonnegative-time half-space in the same
Mathlib within-smoothness convention used by `Navier.Problem`. -/
def SmoothForceOnNonnegativeTime (f : ForceField) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × Space ↦ f z.1 z.2) nonnegativeSpacetime

/-- A precise Frechet-within encoding of Fefferman's whole-space force clause
(5): all mixed spacetime derivatives decay faster than every polynomial in
space and nonnegative time.

The norm half of the bridge to Fefferman's wording is discharged by
`Analysis.ForceNormBridge.forcedDataRapidDecay_iff_official`, which restates this
predicate with the weight, the bundle value, and the spacetime argument slots all
measured Fefferman's way.  The total-Frechet versus coordinatewise multi-index
half remains an explicit semantic residual; no equivalence is claimed for it
here. -/
def ForcedDataRapidDecay (f : ForceField) : Prop :=
  SmoothForceOnNonnegativeTime f ∧
    ∀ (n K : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : Space,
        (1 + ‖x‖ + t) ^ K *
            ‖iteratedFDerivWithin ℝ n (fun z : ℝ × Space ↦ f z.1 z.2)
              nonnegativeSpacetime (t, x)‖ ≤ C

/-- Period one in every spatial coordinate. -/
def SpatiallyPeriodic {X : Type*} (g : Space → X) : Prop :=
  ∀ (x : Space) (i : Fin 3), g (x + basisVector i) = g x

/-- Periodicity of the initial velocity in clause (8). -/
def SpatiallyPeriodicDatum (u₀ : VelocityField) : Prop :=
  SpatiallyPeriodic u₀

/-- Periodicity of velocity on all nonnegative times, clause (10). -/
def SpatiallyPeriodicVelocity (u : VelocityEvolution) : Prop :=
  ∀ t : ℝ, 0 ≤ t → SpatiallyPeriodic (u t)

/-- Periodicity of pressure on all nonnegative times, required by Fefferman's
erratum for the periodic alternatives. -/
def SpatiallyPeriodicPressure (p : PressureEvolution) : Prop :=
  ∀ t : ℝ, 0 ≤ t → SpatiallyPeriodic (p t)

/-- Periodicity of force in clause (8). -/
def SpatiallyPeriodicForce (f : ForceField) : Prop :=
  ∀ t : ℝ, 0 ≤ t → SpatiallyPeriodic (f t)

/-- An admissible periodic initial datum: smooth, divergence-free, and period
one in every coordinate.  Unlike whole-space data, it is intentionally not a
`SchwartzMap`. -/
def PeriodicInitialDatum (u₀ : VelocityField) : Prop :=
  ContDiff ℝ ∞ u₀ ∧
    (∀ x : Space, staticDivergence u₀ x = 0) ∧
    SpatiallyPeriodicDatum u₀

/-- Fefferman's periodic force clauses (8) and (9): spatial periodicity,
`C∞` half-space regularity, and rapid decay in nonnegative time uniformly in
space for every mixed derivative order.

As for `ForcedDataRapidDecay`, the norm half of the bridge is discharged by
`Analysis.ForceNormBridge.periodicForcedDataRapidDecay_iff_official` — cheaply on
the weight side, since `(1 + t) ^ K` involves no spatial norm — while the
total-Frechet versus coordinatewise bridge is retained as a semantic residual
rather than asserted. -/
def PeriodicForcedDataRapidDecay (f : ForceField) : Prop :=
  SpatiallyPeriodicForce f ∧
    SmoothForceOnNonnegativeTime f ∧
    ∀ (n K : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : Space,
        (1 + t) ^ K *
            ‖iteratedFDerivWithin ℝ n (fun z : ℝ × Space ↦ f z.1 z.2)
              nonnegativeSpacetime (t, x)‖ ≤ C

/-- The periodic classical-solution contract from (1), (2), (3), (10), and
(11), with pressure periodicity added per the official erratum.

There is deliberately no whole-space kinetic-energy field: alternatives B and
D do not invoke clause (7). -/
structure IsPeriodicClassicalSolution (nu : ℝ) (f : ForceField)
    (u₀ : VelocityField) (u : VelocityEvolution)
    (p : PressureEvolution) : Prop where
  velocity_smooth : SmoothVelocityOnNonnegativeTime u
  pressure_smooth : SmoothPressureOnNonnegativeTime p
  initial_condition : ∀ x : Space, u 0 x = u₀ x
  incompressible : Incompressible u
  equation : SatisfiesNavierStokes nu f u p
  velocity_periodic : SpatiallyPeriodicVelocity u
  pressure_periodic : SpatiallyPeriodicPressure p

namespace ProblemStatements

/-- Fefferman alternative B: unforced global smooth periodic solutions for
every positive viscosity and every admissible periodic initial datum. -/
def PeriodicGlobalRegularity : Prop :=
  ∀ nu : ℝ, 0 < nu →
    ∀ u₀ : VelocityField, PeriodicInitialDatum u₀ →
      ∃ (u : VelocityEvolution) (p : PressureEvolution),
        IsPeriodicClassicalSolution nu zeroForce u₀ u p

/-- Fefferman alternative C: for every positive viscosity, some admissible
whole-space datum and admissible force admit no global smooth bounded-energy
classical solution pair. -/
def WholeSpaceBreakdown : Prop :=
  ∀ nu : ℝ, 0 < nu →
    ∃ u₀ : SchwartzVelocity, DivergenceFreeInitial u₀ ∧
      ∃ f : ForceField, ForcedDataRapidDecay f ∧
        ¬ ∃ (u : VelocityEvolution) (p : PressureEvolution),
          IsClassicalSolution nu f u₀ u p

/-- Fefferman alternative D: for every positive viscosity, some admissible
periodic datum and periodic time-decaying force admit no global smooth periodic
solution pair.  No whole-space energy condition occurs. -/
def PeriodicBreakdown : Prop :=
  ∀ nu : ℝ, 0 < nu →
    ∃ u₀ : VelocityField, PeriodicInitialDatum u₀ ∧
      ∃ f : ForceField, PeriodicForcedDataRapidDecay f ∧
        ¬ ∃ (u : VelocityEvolution) (p : PressureEvolution),
          IsPeriodicClassicalSolution nu f u₀ u p

/-- **Constant periodic data are admissible, for every constant.**  A constant
velocity field is smooth, statically divergence-free (its Fréchet derivative is
`0`), and spatially periodic by definition, so the datum class of
`PeriodicGlobalRegularity` contains every constant field — a strictly stronger
satisfiability guard than the zero instance
(`Analysis.PeriodicSurfaceGuards.periodicInitialDatum_zero`), and the same
proof shape.  It certifies the outer `∀` of B (and the datum quantifier of D)
does not range over an empty class; it says nothing about non-constant data,
which is where B's content lives. -/
theorem periodicInitialDatum_const (c : Space) :
    PeriodicInitialDatum (fun _ => c) :=
  ⟨contDiff_const, fun x => by simp [staticDivergence], fun x i => rfl⟩

/-- **The constant evolution is an exact periodic classical solution, at every
constant datum and every viscosity.**  For `u(t, x) ≡ c` and `p ≡ 0` every
spatial derivative, the time derivative, the convection term and the pressure
gradient vanish, so the momentum equation holds with zero force; periodicity
holds by definition for a constant field.  This is the B-surface analogue of
`ProblemStatements.isClassicalSolution_zero`, generalized from `c = 0` to
arbitrary `c` (the `c = 0` case is `PeriodicSurfaceGuards.
isPeriodicClassicalSolution_zero`).  It shows the conclusion bundle
`IsPeriodicClassicalSolution` is inhabited at every constant datum — in
particular D cannot be witnessed by a constant datum with zero force — while
proving nothing about non-constant periodic data. -/
theorem isPeriodicClassicalSolution_const (ν : ℝ) (c : Space) :
    IsPeriodicClassicalSolution ν zeroForce (fun _ => c) (fun _ _ => c)
      (fun _ _ => 0) where
  velocity_smooth := contDiffOn_const
  pressure_smooth := contDiffOn_const
  initial_condition := by intro x; simp
  incompressible := by
    intro t _ x
    simp [divergence, spatialDerivative]
  equation := by
    intro t _ x
    have hpg : pressureGradient (fun _ _ => (0 : ℝ)) t x = 0 := by
      funext i
      simp [pressureGradient]
    simp [timeDerivative, convection, spatialDerivative, laplacian, zeroForce, hpg]
  velocity_periodic := by
    intro t ht x i
    rfl
  pressure_periodic := by
    intro t ht x i
    rfl

/-- The body of `ProblemStatements.PeriodicGlobalRegularity` holds at every
constant datum, for every positive viscosity.  This is the B endpoint's own
shape evaluated at a whole family of admissible points of its quantifier
range; it settles the satisfiability of both the datum class and the solution
contract at those points and proves nothing about `PeriodicGlobalRegularity`
itself, whose content is the non-constant data. -/
theorem periodicGlobalRegularity_body_at_const_datum (ν : ℝ) (_hν : 0 < ν)
    (c : Space) :
    ∃ (u : VelocityEvolution) (p : PressureEvolution),
      IsPeriodicClassicalSolution ν zeroForce (fun _ => c) u p :=
  ⟨fun _ _ => c, fun _ _ => 0, isPeriodicClassicalSolution_const ν c⟩

end ProblemStatements

end Navier
