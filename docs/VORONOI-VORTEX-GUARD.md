# Vorticity mask control on a Voronoi cover

The existing spectral curl backend feeds the mask guard via
`z8_navier_bridge.spectral_vortex_mask`. The caller supplies covering radii,
spatial Lipschitz caps, and an error budget covering the solver, samples
and norm computation. The adapter requires the exact atlas revision; no
remeshed comparisons or threshold changes are silently admitted.

For a candidate cell with reading m, threshold τ, covering radius r,
Lipschitz cap L and sensor cap e, the physical severity lies in
[m−(Lr+e),m+(Lr+e)]. Lean proves both classifications and witnesses
for both interval endpoints. Only unresolved cells need refinement. If
|m−τ|≤e, reducing the radius alone cannot strictly certify the side.
Reacquire the measurement or keep the cell unresolved. With e fixed and
clearance >e, reduce r below (|m−τ|−e)/L to certify both strict sides
when L>0. Prioritize expected guard closure per actual sample cost;
this is a queue policy, not global optimality.

Treat a detected mask change as an event in the chosen scalar severity.
Separately record signed circulation, integrated vorticity flux, physical
energy and enstrophy. A cut balance needs paired antisymmetric fluxes and
accounted sources; see the independent Navier #39 proof. In 3D the
vorticity stretching and diffusion terms cannot be inferred from a change
in a mask, a Betti number, or the signed charge alone. Betti numbers also
are not monotone under mask inclusion: use persistence maps for topology
and retain uncertainty separately.

The small actual NumPy/C spectral-engine replay uses the 2D Taylor–Green
solution on the periodic square, embedded in a 3D periodic grid. The
amplitude decreases from 1 to 0.4, so the threshold-1 norm mask disappears
while the zero set of ω is unchanged and the circulation of a positive
quadrant is still 3.2. This is a counterexample to interpreting a
threshold pop as vortex reconnection. No production timestep controller
or unconditional continuum solution is asserted.

The opposite control is planar Couette shear: a unit material square has an
incircle determinant 2s at shear s, so its diagonal flips through s=0 even
though area and circulation are unchanged. A preserving remap with *new*
enclosures [a,b] and [c,d] and known total Q takes the exact feasible interval
[a,b] intersect [Q−d,Q−c] for the first cell. The midpoint and its complement
minimize worst-case absolute error given only these intervals; empty means
refuse. An old total alone does not identify either new cell.
