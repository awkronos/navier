# Weighted current continuity in periodic Navier

`Navier.Analysis.PeriodicChartContinuity` uses the physical unit-cube integral,
coordinate derivatives, and velocity from the existing periodic
`ProblemStatement` and `PeriodicIntegration` modules. The result is a balance
law, not a gauge-theory identification or a regularity theorem.

For a smooth periodic scalar charge density `rho`, spatial flux `J`, source
`s`, and fixed smooth periodic observation weight `w`, assume
`∂t rho + div J = s`. The consumer identities are

```text
d/dt integral rho    = integral s
d/dt integral w rho  = integral w s + integral J · grad w
|integral J · grad w| ≤ d integral sum_i |J_i|, if |∂ᵢw| ≤ d everywhere.
```

Periodic boundaries cancel the global flux. A varying chart still sees flux
across its own level sets. Navier's actual velocity gives an advective flux
`J_i = rho u_i`: its divergence is `rho div u + u · grad rho`, with only the
first term killed by incompressibility. Diffusion, forcing, and, for momentum
rather than passive density, the pressure and viscous stress must be accounted
for separately.

Exact control: `u=e₁` is an unforced constant Navier solution. Let
`rho=1+sin(2π(x₁−t))` and `w=cos(2πx₁)`. The scalar advection law is
source-free and total mass equals 1, but the charted mass is
`−sin(2πt)/2`, with derivative `−π` at 0.

The matrix-current analogy is the dual product rule:
projecting covariant conservation against a charge generator introduces a
defect from its covariant derivative, while a fixed grading only preserves a
current if the appropriate commutator or flux pairing vanishes. Here the
defect is the actual real-space `J · grad w`, not a Lie bracket. Navier's
spectral weighted triad balance is a separate result in
`PhysicalPeriodicWeightedFluxCommutator`: the paired output weights differ
before the weighted energy transfer cancels. Neither result makes an
arbitrary observation chart or an HFT signal a conserved physical current.
