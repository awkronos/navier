# Continuum seam and signed restart envelope

**Kernel scope.** `Navier.Analysis.GronwallAffine` proves the affine
time-dependent scalar comparison with signed rates and forcing. It gives
equality for the equality ODE. The squared-norm consumer also takes the
positive square-root regularization all the way to zero, so the true
error norm need not be differentiable at a zero. The previous BKM
consumer's statement is unchanged and now uses this single signed proof.

## Physical input and the estimate

On a fixed flat torus (or a smooth domain with matching no-slip conditions),
take two smooth divergence-free velocities u,v with the same ν≥0.
Write w=v−u and let r be the difference of their forcing or the residual
forcing of an approximate v. Then

    (1/2) d/dt ||w||₂² + ν ||∇w||₂²
      = − ∫ w · S(u) w + <r,w>,

where S(u)=(∇u+∇uᵀ)/2. Indeed, the difference of nonlinear terms is
(v·∇)w+(w·∇)u. The first integrates to zero by incompressibility/boundary
conditions, pressure pairs to zero with w, and the antisymmetric part of
∇u vanishes in the same-vector quadratic form. Only the solenoidal
projection of r contributes. This is the classical smooth energy argument,
not an unconditional estimate for an arbitrary weak solution.

Use a continuous upper bound Λ(t) for ess sup_x λ_max(−S(u)(t,x)), and
b(t)≥||Pσ r(t)||₂. With an independently valid Poincaré bound
||∇w||₂²≥λ₁||w||₂², set a(t)=Λ(t)−νλ₁; otherwise use λ₁=0.
On the torus a positive λ₁ here requires zero-mean w and compatible
forcing that preserves it. In unbounded space no uniform positive λ₁
follows from incompressibility. These assumptions give Y'=d||w||₂²/dt
bounded by 2aY+2b√Y. The new `sqrt_error_envelope` yields

    ||w(t)||₂ ≤ G(t,s)||w(s)||₂ + ∫ₛᵗ G(t,r)b(r) dr,
    G(t,s) = exp(∫ₛᵗ a(r) dr).

For arbitrary s, translate the scalar time coordinate. The coefficient
may be negative; for constant a=−γ<0 and b=ρ, the bound closes at
e^(−γ(t−s))||w(s)||₂+(ρ/γ)(1−e^(−γ(t−s))). The exact scalar ODE
attains it. There is no claim that a Navier velocity saturates every
pointwise strain inequality.

For a verified remap with norm jump at most δ_j, insert the contribution
G(t,t_j)δ_j at its actual time. If the comparison maps have Lipschitz
constants c_j, propagate all earlier errors through the subsequent c_j
as well; no counting-based reset bound is sound. A genuine jump in the
solenoidal field instead introduces an impulse and cannot be called
unforced continuation. Vortex reconnection is a different question and
does not follow from the error estimate. These seam consequences are
derivations, not new formalized solutions of the nonlinear PDE.

## Cross-repo boundary

[Hodge #52](https://github.com/awkronos/hodge/pull/52) supplies the exact
weak-domain seam and a conditional relative-form resolvent comparison.
The form, boundary condition, and divergence-free test space must travel
together. If the frame depends on time, differentiating the transport also
produces ṪT⁻¹, so pointwise spatial intertwining alone is insufficient.
[Reality #361](https://github.com/awkronos/reality/pull/361) supplies the
fixed-mode and uniform matched-band periodic viscous heat error.
A runtime or discretization must still bound the actual residual r or the
actual remap δ in the Navier norm, including convection, divergence and
boundary error. A Fourier heat estimate is not this missing residual
certificate; no new critical continuation bound or crown closure is
claimed. A stochastic forcing model also needs its own covariance and
solution-space assumptions.

## Marked moving-frame transport

`Navier.Analysis.MarkedEvolutionTransport` checks the abstract Banach
chain rule for a differentiable time-dependent bounded linear frame T.
If the source evolves as u'=A(u)+f+r and the target law is B with force f',
the residual at Tu is exactly

    (Ṫu + T A(u) − B(Tu)) + (Tf − f') + Tr.

Here A and B may be nonlinear vector fields. This is the carrier-level
marked relation; vanishing drift and matched force reduce it to Tr.
Under composition the first drift is transported through the second
frame before adding its drift, and the norm bound uses the actual
operator gain rather than simply counting frame changes. The resulting
norm is the natural input for the signed-error envelope if the solution's
norm and coercive/strain hypotheses match.

`Navier.Analysis.PeriodicGalileanReduction` is a separate native example:
it carries the marked velocity, pressure, time derivative, convection,
divergence and viscosity, and proves the inverse existence equivalence
for the periodic zero-force class. A general geometry-dependent change
of divergence-free test space or boundary condition is not this example.
No smooth solution, rechart validity or jump absorption is supplied by
the abstract chain-rule identity alone.
