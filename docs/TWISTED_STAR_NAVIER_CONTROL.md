# Twisted-star diffusion, torsion, and Navier strain

This is a statement about a graded passive-form system on a fixed
or transported metric, driven by a specified smooth incompressible
velocity. It is not a new splitting of the nonlinear Navier velocity
or a regularity theorem.

## Separate three meanings of torsion and zero

The balanced sedenion fiber has four algebraic annihilator directions.
These are the negative graph of the degree-twisted Hodge star on
Λ¹⊕Λ³ of the four-dimensional quaternionic complement [Hodge #96](https://github.com/awkronos/hodge/pull/96).
They are not zeros of a spatial Laplacian. For instance a constant
negative-sector basis field multiplied by a nonconstant torus Fourier
mode retains that fiber eigenvalue zero but has positive spatial
Laplacian eigenvalue.

The real unit zero-divisor orbit is [V₂(R⁷)=G₂/SU(2)](https://arxiv.org/abs/2411.18881).
The unit tangent S⁵-bundle over S⁶ has Euler number two. Gysin gives
H⁶(V₂;Z)=Z/2 and H⁵(V₂;Z)=0. The connecting map
H⁵(V₂;F₂)→H⁶(V₂;Z) in the integral mod-two sequence is an
isomorphism. An integer boundary matrix (Smith form) or the
mod-two Bockstein reads this torsion. Real heat and Hodge projection
cannot; the real degree-six group is zero.

Intrinsic G₂ torsion is ∇φ, not an integer torsion group or a
sedenion kernel. The Levi-Civita star of a fixed metric is parallel
with or without torsion of a G₂ structure. The extra sedenion frame
identification uses Jx=c×x on a chosen orthogonal four-plane; it
must be parallel too if its transport is to commute. More precisely,
using the projected connection and c in the quaternionic subbundle,
⟨(∇_X J)w,z⟩=(∇_X φ)(c,w,z)+φ(∇_X c,w,z) for w,z in the
complement. Thus even torsion-free φ does not freeze a moving marked
frame. This separation matches [Karigiannis's G₂ torsion formalism](https://arxiv.org/abs/math/0702077).

## Diffusion and its exact defect

On a closed oriented Riemannian 4-manifold put s=*₁ and
S(α,β)=(s⁻¹β,sα). Since Δ₃s=sΔ₁ for the de Rham Hodge
Laplacian, Δ₁⊕Δ₃ commutes with S and both projectors. Their
joint harmonic spaces are the two copies of the harmonic 1-forms
under graph encoding β=±sα. This is not a claim about the
individual maps d or δ preserving the same pair. On a boundary,
the star exchanges absolute and relative conditions; pair those
domains, rather than assigning the same boundary condition to
both degrees without proof. For a rank-four coefficient bundle,
the projected metric oriented connection commutes with its fiber
star and connection Laplacian; a nonparallel encoding or an
unspecified curvature endomorphism changes that conclusion.

For a varying bundle projector P and positive connection Laplacian
A=∇*∇, in a normal orthonormal frame the exact formula is

    [A,P]q = (A_End P)q − 2 Σ_i (∇_iP)∇_i q.

The total defect for ∂t+∇_u+νA+B adds
(∂tP+∇_uP+[B,P])q to the viscous term. Include curvature in B
when using a Weitzenböck splitting. This identity isolates two
separately measurable leakage channels: moving calibration and
first-order gradient coupling. A pointwise equality of spectra
does not bound either. When the metric moves with the fluid,
its transport can cancel the deformation term by naturality; holding
the metric fixed is a different experiment.

## Fixed-metric incompressible Lie advection: exact strain

For h=L_u g and a k-form α, define h^[k] by applying h with one
index raised to each covector slot and summing. Differentiating the
metric definition of the star gives

    [L_u,*]α = *[(tr_g h / 2) α − h^[k] α].

Incompressibility kills the trace, not the strain. In fixed flat
coordinates let A denote the velocity-gradient action on covectors,
D=(A+A*)/2 and Ω=(A−A*)/2. Compare the one-form α with
γ=s⁻¹β from the three-form β. Lie advection has gradient
blocks A and −A*, respectively. In isometric parity coordinates
p=(α+γ)/√2, m=(α−γ)/√2, the equations are exactly

    (∂t+∇_u+νΔ₁+Ω)p + Dm = F_+
    (∂t+∇_u+νΔ₁+Ω)m + Dp = F_- .

This holds for the specified doubled passive form system; it does not
identify λ of the sedenion Gram with the physical viscous Laplacian.
Lie transport is not the same as covariant differentiation along u.
The Lean module checks the sum/difference block algebra and absence
of skew energy once the adjoint law is supplied.

For a concrete **smooth Navier solution**, take the flat periodic
shear u=e^(−νt) sin(y) ∂x on T³ and lift it trivially to T³×S¹.
Its convection is zero; viscosity accounts for the time decay.
With p=dx at an initial point and m=0, the leakage forcing
−Dp=−e^(−νt) cos(y) dy/2 is not zero. This saturates the pointwise
coefficient ||D|| and disproves the idea that divergence-free
advection preserves the star sector. Compare the existing
`VorticityTransport.staticCurl_laplacian_comm` and
`TorusHelicityTransport.torusHelicity_eq_fundamentalDomain` routes:
constant Fourier diffusion is a genuine commute test; boundary
and integration cancellations require the declared domain. Curl
commutation is not a claim that the nonlinear vorticity transport
commutes with all sensors.

## Energy and an exact Galerkin obstruction

For a periodic smooth solution of the doubled system,
skew Ω and divergence-free transport contribute no sector energy:

    ½ d/dt ||m||² + ν||∇m||² = ⟨m, F_- − Dp⟩.

Therefore the instantaneous leakage norm is bounded by
||F_-|| + ||D||∞||p||. Integrate this source budget, or use the
damped Duhamel bound if the odd component has a proved positive
Poincaré gap. A moving strain can itself generate a mean; do not
assume that gap from an initial mean-zero state. A diagnostic
feedback −γm adds γ||m||² and gives unconditional damping in
the augmented model, not in the unmodified Navier system.
If the sedenion Gram is separately injected as a reaction
coefficient, its weakest damping near balance is quadratic
in rapidity; the Navier control gate must not count it as
uniform damping.

For the shear above, C=cos(y) shifts Fourier modes by ±1 with
coefficient 1/2. For the sharp cut P_K to |k|≤K, K≥1, [P_K,C]
has two disjoint boundary blocks with norm exactly 1/2.
At K=0 the norm is √2/2 because both edges share the zero mode.
A one-mode guard band preserves the multiplication of inputs
supported in |k|≤K−1. Merely retaining the same spectral cutoff
does not commute with transport. This is an exact finite check
of a coarse-graining obstruction, not a full nonlinear solver.

For background on the actual Lie formulation see
[Khesin's geometric vorticity paper](https://www.math.toronto.edu/khesin/papers/vorticity_mmj.pdf).
