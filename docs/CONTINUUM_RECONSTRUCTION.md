# Navier continuum reconstruction: what must survive the limit

The reconstruction target is a pressure-free weak momentum equation on the
original geometry, not agreement of a finite spectrum or a collection of
separate per-window limits. The stronger energy, pressure, and regularity
conclusions are separate.

## 1. Solver-to-continuum contract

Fix viscosity ν > 0 and a finite time window. On the torus, let H be the
solenoidal L² space and V its H¹ subspace; on a bounded smooth domain with
no-slip data use the corresponding H and H¹₀ solenoidal space. Use one lift
of all solver outputs to this physical spacetime measure. Check:

| Input checked on the actual solver family | What it supplies |
|---|---|
| Uniform L∞(time; H) and L²(time; V) estimates | Weak energy compactness and room to take viscous limits. |
| Uniform L^(4/3)(time; V′) bound on the lifted time derivatives, or a suitable verified time-translate estimate | With Rellich and Aubin–Lions/Simon, strong L² spacetime compactness. A time interpolant or an explicit jump estimate is required for raw step-function data. |
| Residual tends to zero on each smooth solenoidal test, using a uniformly stable test recovery if testing is discrete | Identifies the limit as a weak momentum solution. Approximation of a test in velocity L² alone is not test recovery for viscosity or convection. |
| Discrete divergence constraint transports, initial and force terms converge, physical boundary conditions survive | These data are properties of the limit; assigning a single time slice does not prove a time trace. |
| A discrete energy–dissipation inequality with a vanishing remainder and the convergence needed for work and endpoint terms | Lower semicontinuity passes the viscous energy inequality. This is stronger than keeping a uniform kinetic energy bound. |

Here the standard estimate behind the time compactness input is
`||B(u,u)||_(V′) ≤ C ||u||_L²^(1/2) ||u||_V^(3/2)` in 3D.
It follows from the L⁴ interpolation bound and dual pairing with ∇v.
The exponents give L^(4/3) in time. It is a bound on the reconstructed
time derivative only if the chosen scheme also controls the projected test
map and its residual in the required dual norm. Fixed-test convergence
alone does not supply this norm bound.

On R³ work locally on each ball with compatible localized tests/time
bounds; obtain one subsequence by a diagonal extraction over nested
spacetime windows. This is enough for compactly supported weak tests. A
claim of **global** strong L² convergence also needs uniform spacetime tail
tightness (prevent translating energy from escaping to infinity). A
continuation or uniqueness claim needs additional control of a classical
or strong solution; it cannot be obtained merely by diagonal extraction.

Aubin–Lions reference: [J. Simon, compact sets in Lᵖ(0,T;B)](https://doi.org/10.1007/BF01762360).

## 2. Quantitative checked part

In a shared spacetime measure, for a test φ let
`a = ∂ₜφ + νΔφ`, `A = Dφ`, and `M ≥ ess sup ||A||op`.
Use `L(x)w = ⟨a(x),w⟩` and `B(x)(w,z) = ⟨w,A(x)z⟩`.
The scalar pressure-free weak pairing for u is the integral of
`L(u)+B(u,u)` plus the constant datum and forcing terms. With the same
datum and force at both endpoints, its quantitative change is bounded by

```text
[ ||a||₂ + M (||u||₂ + ||v||₂) ] ||u-v||₂.
```

Proof: `B(u,u)-B(v,v)=B(u-v,u)+B(v,u-v)`; use the operator norm
pointwise and Cauchy–Schwarz separately on each product. A pointwise error,
a common strong L² subsequence, and an already measured numerical residual
give different evidence. Add the numerical residual, test-recovery error,
and any changing force/data terms, rather than absorbing them into the
velocity distance. The nonlinear coefficient 1 cannot be improved from
norms alone: one scalar degree of freedom with nonnegative constant u > v
and B(x,y)=xy on a probability space attains equality. Navier's
divergence-free tests can have more structure; this is not a claim of sharpness
for every Navier datum.

`Navier.Analysis.ContinuumResidualBudget` provides the pointwise,
integrated, combined weak-test, and nonlinear sequence-limit conclusions
without postulating an exact weak solution. The domain is any measured
window; it does not prove the spacetime embedding, force transport, or
existence of the solver lift.

## 3. Restart seams and pressure

- **Exact rechart:** transport metric, measure, physical velocity, and test
  form together. Overlap traces must describe the same field. Equal heat
  traces do not certify the seam.
- **Approximate remap:** after pulling both seam traces into the same chart,
  a jump `J_j` at `t_j` contributes the distribution
  `Σ_j J_j δ_(t_j)` to ∂ₜu. Its pairing is bounded by
  `sup_t ||φ(t)||₂ · Σ_j ||J_j||₂`; it suffices for this sum to vanish
  on each fixed window. Cancellation can give weaker sufficient conditions,
  but a bounded nonzero total is not a vanishing impulse certificate.
- **Real state jump:** a nonzero solenoidal impulse is not a pressure gauge.
  Either include the impulse as an explicitly allowed forcing or exclude
  the jump from a reconstruction of the same unforced equation.
- **Physical reconnection:** a continuity-compatible change of vortex
  connectivity is neither a chart error nor evidence of an impulsive jump.
  It requires a separate resolved material/connectivity witness.

On the torus take the pressure with zero spatial mean, from
`−Δp = ∂ᵢ∂ⱼ(uᵢuⱼ) − div f`. This determines pressure modulo a
time-dependent constant before normalization. On whole space or with a
boundary, use the corresponding pressure recovery in the selected function
class; the solenoidal formulation alone does not prove a chosen pressure
normalization or global regularity.

## 4. Reuse and the missing producer

- [GalerkinEnergyBudget](../Navier/Analysis/GalerkinEnergyBudget.lean) supplies
  energy/enstrophy and equicontinuity inputs for the native modal flow.
- [GalerkinProjectedWeak](../Navier/Analysis/GalerkinProjectedWeak.lean)
  identifies the selected projection's fixed-test curl error with the
  surviving weak-consistency input. The needed pair is a uniform
  test-window bound and vanishing spacetime L² curl projection error.
  Existence of arbitrary graph approximants in
  [GalerkinCurlGraphDensity](../Navier/Analysis/GalerkinCurlGraphDensity.lean)
  is not a proof that the chosen L²-orthogonal Pₘ has that property.
- [LerayWeak](../Navier/Analysis/LerayWeak.lean) already consumes a
  `GalerkinApproximation` to pass the weak form on a common subsequence.
  Its type `IsLerayHopfWeakSolution` expressly does not include the full
  viscous energy inequality or strong initial trace. Do not infer either
  from the name. This module supplies a quantitative alternative for the
  weak-test passage, without replacing that proof or adding another solver.

**Why weak convergence alone cannot replace the missing input.** On T³ let
`v = (0, sin z, sin(2y))` and `uₙ = cos(nx) v`. These velocities are
solenoidal and weakly converge to zero. Their stress converges weakly to
`v⊗v/2`, not zero. The first component of the curl of its divergence is
`−(3/2) sin z sin(2y)`; the defect survives removal of pressure gradients.
This sequence spends unbounded spatial H¹. Replacing `cos(nx)` with
`cos(nt)` keeps the spatial H¹ budget but loses temporal compactness, with
the same spacetime stress defect.

A checkable next integration step is the actual selected modal projector's
fixed-test curl error, together with same-window divergence and energy
witnesses from the original solver. None of these results declares any
official classical existence or breakdown alternative resolved.
