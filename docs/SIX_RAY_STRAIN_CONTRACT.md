# Six-ray strain producer: the periodic Navier shear

Order the normalized icosahedral line probes as yz+, yz−, xy+, xy−,
xz+, xz−, using (0,1,±φ), (1,±φ,0), (φ,0,±1). These are
co-located directional strain **rates**, not solid strains or
finite differences at six displaced points. The ideal tensor is
symmetric and traceless; equal additive readout precision is assumed
for the scalar guard. The convention is `awkronos.strain.six-ray.tracefree.v1`.

For u=e^(−νt) sin(y) ∂x put a=∂y u_x. The only nonzero strain
entries are S_xy=S_yx=a/2. The two marked xy rates are respectively
+a/√5 and −a/√5. Hence the signed leakage scale is

    ℓhat = √5 (y_xy+ − y_xy−)/4.

This recovers a/2 exactly even with an arbitrary common additive bias.
The advected negative-sector forcing has the *opposite* sign in the
chosen Navier split: −(a/2)dy for positive-sector input dx.

Independent bounded errors |ep|,|em|≤ε give
|ℓhat−a/2|≤√5 ε/2. This box bound is attained by opposite-sign
endpoint errors. Accept a declared |a/2| budget B only if
|ℓhat|+√5 ε/2≤B; at equality the bound is non-strict. Missing either
xy ray invalidates the bias-cancelling proof. The four other rays
are needed to reconstruct general symmetric trace-free strain and
detect model mismatch; two rays are not a general strain sensor.

The shared JSON fixture stores each reading as rational coefficients
a+bφ with φ²=φ+1, φ>0. It tests both shear signs, true zero, and
common bias without binary floats. Consumer paths should check
ordering and units before interpreting a number. A sensor readout
does not change the one-mode Fourier multiplication guard in
TwistedStarStrain, supply a transport-domain theorem, or prove
regularity of the physical nonlinear velocity.
