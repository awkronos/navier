# Fourier triads, viscous absorption and SU(3)

A Fourier mode is a spatial velocity pattern, with a wavevector, polarization,
phase and amplitude. The quadratic advection term couples two modes to their
sum wavevector. Pairing that output with velocity in the energy equation gives
a cubic interaction among three modes with `p + q + l = 0`.

These are field modes, not three particles. Fluid particles follow the combined
velocity field. The gravitational three-body problem instead evolves three
positions and momenta under gravitational forces. A three-mode truncation is
not generally an invariant subsystem of the full fluid equation: interactions
can generate other modes. Coupling and complicated dynamics alone imply neither
a collision nor a loss of Navier regularity.

## Exact physical obstruction

[PhysicalPeriodicCoerciveShellControl.lean](../Navier/Analysis/PhysicalPeriodicCoerciveShellControl.lean)
constructs a finite-support carrier using

```
p = (3, 0, 0)       A_p = r (0, 1, 0)
q = (0, 4, 0)       A_q = r (1, 0, 0)
l = (-3, -4, 0)     A_l = r (-4, 3, 0)
```

The negative modes obey `A_(-k) = -conj(A_k)`. These are the repository's raw
coefficients `A = -2πi û`; the decoded velocity is real. Every polarization is
transverse to its wavevector, so the field is divergence-free. This particular
example is planar, embedded in the three-dimensional carrier.

The checked quantities are an actual selected weighted triad pair and its three
participating raw viscous densities:

```
weightedProjectedTriadPair = 16 r³
D_p + D_q + D_l = 650 r²
```

Thus no constant `C`, independent of amplitude, can make
`|weightedProjectedTriadPair| ≤ C (D_p + D_q + D_l)` hold for all physical states.
The proof constructs `r = 41 (|C| + 1)` for every real `C`.

Absorption means paying for the nonlinear term using a dissipative term in an
estimate. This theorem rules out this particular pointwise, triad-wise payment
with an amplitude-independent constant. It does not rule out summed
cancellation, time-integrated estimates, small-data absorption, or estimates
restricted by the actual evolution. Unweighted nonlinear energy transfer still
cancels. Weighting finer scales changes what the cancellation controls.

## Which SU(3) connection survives?

[TriadUnitarySymmetry.lean](../Navier/Analysis/TriadUnitarySymmetry.lean) imports
the same three wavevectors. SU(3) consists of complex unitary three-by-three
matrices with determinant one. Having three modes is not a symmetry proof.

Physical translation multiplies each mode by `exp(2πi k·x)`. Because the three
wavevectors sum to zero, the three phases multiply to one. Lean proves that
their diagonal matrix belongs to SU(3) and commutes with the heat generator.
This is a restricted diagonal action supplied by translation symmetry.

Full mode mixing fails. The exact heat generator on these modes is
`-μ diag(9,16,25)`. Lean constructs a determinant-one unitary cyclic permutation
and proves that it does not commute with this generator for every `μ > 0`.
The permutation cannot be a spatial rotation either: rotations preserve length,
whereas it exchanges frequencies of lengths three and four.

This rules out the full SU(3) modal-action candidate on this triad. It does not
exclude unrelated representations or identify fluid modes with particle color.
No SU(3) conservation law has been supplied that controls the missing Navier
high-frequency bound.

## Consequence for global regularity

[PhysicalPeriodicTotalEnergyControl.lean](../Navier/Analysis/PhysicalPeriodicTotalEnergyControl.lean)
proves datum-only total and off-zero energy bounds along actual physical mild
charts. Energy control, higher graph control, strong time derivatives and the
native globally smooth PDE carrier are distinct proof obligations. A and B
remain open; the triad result eliminates one insufficient estimate, not either
original endpoint.

For the fluid interpretation of mode-to-mode transfers, see
[Ding, Chung and Illingworth, *Journal of Fluid Mechanics*](https://doi.org/10.1017/jfm.2024.1193).
Native theorem types and raw axiom audits determine the formal claims above.

## Phase rigidity and a wall control

[MarkedTransportObstructions.lean](../Navier/Analysis/MarkedTransportObstructions.lean)
checks that multiplication by a scalar commutes with the native heat–Leray
symbol, but does not automatically commute with a projected quadratic
interaction. In the ordinary complex velocity convention, take
\(p=(1,0)\), \(q=(1,1)\), \(a=Jp\), \(b=Jq\), with \(J\) the positive
quarter-turn. The coefficient at \(p+q\), omitting the common factor \(i\)
and any Fourier normalization, is \((-1,2)/5\). The real-even signs
\((-1)^{\lfloor |k|^2/2\rfloor}\) give signs \(+,-,+\) on those labels
and reverse this nonzero coefficient relative to the output sign.

### Full periodic carrier: paper result, not a certified PDE solver theorem

On the zero-mean, real, solenoidal trigonometric polynomials of a flat torus
of dimension at least two, a scalar unit phase \(\sigma(k)\) with
\(\sigma(-k)=\overline{\sigma(k)}\) preserves all quadratic advection if
and only if it is a translation character \(e^{ik\cdot a}\).
For fixed forcing, also require invariance of the forcing under the
translation (or transport it).

For nonparallel \(p,q\) of unequal length, choose \(Jp,Jq\) in their
two-plane. Their projected symmetric interaction is a nonzero multiple
of \(J(p+q)\): its factor is
\(\det(p,q)(|q|^2-|p|^2)/|p+q|^2\). The conjugate modes do not
contaminate this output. Thus \(\sigma(p+q)=\sigma(p)\sigma(q)\)
on every such active pair. This mechanism can be compared with
[the two-dimensional Fourier vorticity equation](https://annals.math.princeton.edu/wp-content/uploads/annals-v164-n3-p07.pdf#page=4).

To force the product on a missing nonzero pair with \(p+q\ne0\), take
\(m=(t,t^2,0,\ldots)\) and make \((q,m),(p,q+m),(p+q,m)\) active.
For each pair at most two candidates fail a chosen nonzero collinearity
minor and at most four fail the quartic squared-length difference.
The minor is nonzero because the two nonconstant coefficients of the
moving vector are linearly independent. Among \(t=1,\ldots,19\)
at least one works. Three product rules and cancellation of
\(\sigma(m)\) force the missing product; this algebraic splice is
checked in Lean. Opposite pairs follow from conjugacy once \(\sigma(0)=1\).
The coordinate unit vectors now determine the character. Conversely
a translation character passes every convolution product. The three
steps also give a \(3\varepsilon\) chord-defect bound from active
unit-phase product errors bounded by \(\varepsilon\); to infer these errors
from advection measurements first divide by the isolated nonzero gain.

For a finite conjugation-closed retained mode set, the exact condition is
the character group of the integer presentation with generators \([k]\)
and relations \([-k]+[k]=0\) and \([p]+[q]-[p+q]=0\) for actually
active retained interactions. Do not import the 19-candidate proof into a
cutoff without checking whether the helpers are retained. In this
presentation, Smith torsion must not be saturated away: it would remove
actual finite phase choices.

### No-slip wall: projected Stokes is not the raw vector Laplacian

On the unit disk take \(\psi=x(1-x^2-y^2)^2\) and \(u=J\nabla\psi\).
This is divergence-free, and it vanishes on the wall. Yet
\(\Delta u=(-48xy,72x^2+24y^2-16)\) has normal component \(8y\) there.
The harmonic pressure \(p=8y\) removes exactly the gradient \((0,8)\)
under the ordinary Helmholtz–Leray projection; the removed squared
\(L^2\) norm is \(64\pi\). The wall and corrected normal component
are the checked polynomial pieces, not a formalized Stokes-domain proof.
See [the Stokes pressure commutator](https://www.math.cmu.edu/~bobpego/preprints/ll4jcp.pdf#page=4).

For a positive continuum transport result, verify unitary equality of the
closed energy forms and map the form domains onto each other. The weak
characterization of their associated operators then supplies strong domain
and resolvent transport, rather than presuming them. This says nothing
by itself about nonlinear advection or global regularity.

### A finite mask with an extra binary phase

Use exact 2D convolution without wrapping, with zero mean, the 14 listed
representatives and all of their negatives:

| A | B | C | D | E | F | G |
|---|---|---|---|---|---|---|
| (0,1) | (0,2) | (0,3) | (0,4) | (1,0) | (1,2) | (1,4) |

| I | J | K | L | M | N | O |
|---|---|---|---|---|---|---|
| (2,−4) | (2,0) | (2,1) | (2,2) | (4,−4) | (4,−1) | (4,2) |

The sign that negates just \(C,N\) and their negatives preserves every
retained active quadratic pair, as checked in
[MarkedTransportObstructions.lean](../Navier/Analysis/MarkedTransportObstructions.lean).
It fixes both coordinate generators, so is not a nontrivial translation.
This sparse mask is a counterexample to transporting full-lattice phase
rigidity to an arbitrary Galerkin cutoff, not a claim about a disk cutoff,
aliased FFT, particular forcing, or the physical topology of the fluid.

For the full character group of this fixture, identify the symbols in the
table with additive phase generators. Exact enumeration up to signs and
reordering gives these relations:
\[
\begin{gathered}
A+J=K,\ A+K=L,\ B+E=F,\ B+F=G,\ B+J=L,\ C+M=N,\\
C+N=O,\ D+E=G,\ D+I=J,\ E+F=L,\ I+J=M,\ J+L=O .
\end{gathered}
\]
For example \(B+J=L\) is detected by \(L-B=J\) because \(B,J\) themselves
have equal lengths. Eliminating variables gives \(B=2A,D=4A,J=2E\),
\(F=E+2A,G=E+4A,I=2E-4A,M=4E-4A,N=C+4E-4A\),
\(K=A+2E,L=2A+2E,O=2A+4E\) with sole remaining relation
\(2(C-3A)=0\). The presentation is \(\mathbb Z^2\oplus\mathbb Z/2\),
whose characters form \(U(1)^2\times\{+1,-1\}\). The complete integer presentation reduction is a paper certificate.
Lean checks its binary obstruction and removal from the displayed equations,
and checks the concrete sign and non-extension exhaustively. An independent
integer replay counted 70 active pairs before the change and 88 afterward,
with 0 defects before it and 6 or 12 after it for the two new sign assignments.

Retaining one more conjugate pair \(P=\pm(1,3)\) exposes two active routes
to the positive \(P\), \(E+C\) and \(A+F\). Their equality forces
\(C=3A\), so the binary freedom disappears. Lean verifies that both
possible binary assignments to the new mode fail if the old sign is
kept. The same two routes demand opposite exact complex phases, so
allowing a different unit phase at the new mode cannot restore it.
The observable \(\sigma(C)\sigma(A)^{-3}\) distinguishes the two original
phase components without measuring an absolute translation.
