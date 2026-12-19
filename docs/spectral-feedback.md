# Dissipation-matched spectral feedback (periodic Navier–Stokes)

Work on a flat torus, with zero-mean, divergence-free velocities. Write
A = −PΔ for the Stokes operator and U for a smooth reference solution with
body force f_ref. Drive the tracked solution u with f_ref − K(u−U), where
K is a real self-adjoint nonnegative multiplier on solenoidal modes. In
physical space this controller requires flow/error data; it is not an
unconditional prescribed three-dimensional body forcing.

Let e = u−U. In the energy identity, advection of e by u cancels under
periodicity and incompressibility; the surviving term is
−∫ eᵀ sym(∇U)e. Define S(t) as the essential supremum of the largest
eigenvalue of −sym(∇U). If νA+K ≥ gI, then on the common smooth lifespan,
‖e(t)‖₂ ≤ ‖e(0)‖₂ exp(−∫₀ᵗ(g−S(s)) ds). With additive residual d,
the norm bound gains the integral of ‖d(s)‖₂ against this same time-varying
propagator. Sensor noise η entering feedback adds residual −Kη. The
constant zero mode must be fixed by the mean-zero constraint or controlled
separately: viscosity gives it no damping.

On each Fourier mode with Stokes eigenvalue λ, the unique least
nonnegative gain attaining the uniform damping floor is
max(0,g−νλ). Thus uncontrolled modes with νλ<g obstruct this floor.
In a finite truncation this prescription even minimizes trace(K) over
all positive semidefinite feedback matrices satisfying the same
operator inequality: apply each of the two inequalities to every unit
Stokes eigenvector and sum. The same deficient eigenspace gives a lower
bound on rank(K) by a kernel intersection, and the diagonal optimum
attains it. These are optima for the stipulated damping floor, not
minimum physical energy consumed or fastest tracking on a given flow.

## Why this is not the Killing form

The normalized fluid L² pairing is not ad-invariant. For divergence-free,
mean-zero periodic fields u=(sin y,0,0) and v=(cos y cos z,cos z,0),
the vector-field bracket [u,v]=(−cos y cos z,0,0) has normalized L²
pairing with v equal to −1/4. An invariant symmetric pairing would
give zero on ([u,v],v). The useful skewness is instead integration by
parts for the advection operator with a prescribed solenoidal advector.
The finite-dimensional compact Killing form cannot be substituted for
physical kinetic energy. Rotations of coordinates preserve the
certificate when the metric and all operators are transported together.

## Reproduce a nonlinear fixture

Run `python3 experiments/spectral_feedback.py` with NumPy. This solves
the dealiased 2D Galerkin vorticity equations (also a z-independent 3D
flow) about a forced Taylor–Green steady state. It checks that the
perturbation has nonzero projected advection and zero divergence.
With ν=0.15, g=1.3, S=1, only shells λ=1,2,4,5,8 receive gains.
At t=3, the error is about 0.315440 without feedback, 0.021417 with
threshold feedback (sum of gains 16.2), and 0.010192 with uniform
low-mode feedback (sum of gains 27.6). The two resolutions agree to
the reported precision. The feedback relative-power column measures
energy removal from the tracking error, not power usage at the actuator.
The numerical runs are reproducible experiments, not interval-certified
PDE solutions. Neither the inequality nor the fixture proves 3D global
regularity or a continuum result on arbitrary lattices.
