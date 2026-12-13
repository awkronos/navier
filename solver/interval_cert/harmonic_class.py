"""harmonic_class — harmonic projection + cohomology-class defect-wall generator.

Lane HODGETOOLS-1213 (2026-12-13). Converts the per-profile walls measured
by the CELLATTACK-1213 Beltrami sweep into CLASS theorems: for a profile u
on a periodic lattice, the discrete Dirichlet energy

    E(u) = sum_{undirected edges e} w_e |u_i - u_j|^2
         = (1/2) sum_{i,j} w_ij |u_i - u_j|^2            (symmetric w)

admits the EXACT Pythagorean decomposition

    E(u) = E(H u) + E(u - H u),                            (P)

where H is the harmonic projection: the orthogonal (L2-grid) projection
onto the kernel of the periodic lattice Laplacian. On the periodic grid the
Laplacian is diagonal in Fourier space with scalar symbol

    s(p) = sum_{axes a} w_a * 2 (1 - cos(2 pi p_a / N_a)),

so on a connected torus the kernel is the zero mode and H = keep the zero
modes of s(p) — no eigensolve, one numpy mean/FFT. A `pins` variant fixes
boundary values on a node subset instead: H u is then the Dirichlet
harmonic extension (solved exactly in Fractions on small lattices), and
(P) still holds with E(H u) > 0 — the nonzero class floor.

CLASS THEOREM (as code, see `class_records`). Fix the harmonic data
(zero modes / pinned boundary values); the affine class [u] is all
profiles agreeing with u there. Then:

  1. min_{v in [u]} E(v) = E(H u), attained ONLY at v = H u   (P + E >= 0);
  2. for the declared linearized-defect surrogate on the (sigma, y) torus

         delta(u)^2 := || D0 u + A u ||^2,
         A = -nu Lap_y + c,   c, nu > 0,
         D0 = CENTRED first difference along sigma,

     the cross term vanishes exactly (D0 is skew-adjoint on the cycle, A is
     sigma-independent and self-adjoint), so in Fourier

         delta(u)^2 = sum_{q,p} ( sin^2(theta_q) + (nu s(p) + c)^2 ) |u^|^2
                    >= sum_{p}   (nu s(p) + c)^2  mass(p)         (drop q-leg)

     with equality iff every sigma mode is q = 0, i.e. at the
     sigma-harmonic representative. Grouping spatial modes by symbol value
     s(p) = lambda^2 gives the CLASS DEFECT FLOOR

         floor(lambda) = sqrt(I_lambda) * (nu*lambda + c/lambda),
         I_lambda := lambda^2 * sum_{p: s(p)=lambda^2} mass(p),

     ATTAINED by the sigma-constant representative of the shell class:
     the floor is the class minimum, so if it exceeds the budget, EVERY
     representative of the class misses the budget.

  3. AM-GM over the shell: nu*lambda + c/lambda >= 2 sqrt(nu c) with
     equality at lambda* = sqrt(c/nu). At nu = 1, c = 1/2 the two-arm
     minimum is 2 sqrt(nu c I) = sqrt(4 nu c I), which implies — with
     slack sqrt(2) — the form stated in CELLATTACK-1213 attack_beltrami's
     docstring, sqrt(2 nu c I). The (nu lambda + c / lambda) leg is exact
     here; the final sqrt(2 nu c) collapse there understates the true
     AM-GM constant. Both constants exceed the chain budget, so the wall
     verdict is unaffected (strengthened).

SYNTHETIC note: `mint_projected_certificate` and the Beltrami helpers emit
candidate grid data for testing the verifier and this class wall, following
the CELLATTACK-1213 convention — they are not PDE solutions and not
external-claim evidence. Origin: lane HODGETOOLS-1213, 2026-12-13.

CELLATTACK-1213 integration (what the consumer lane does):
    from solver.interval_cert.harmonic_class import (
        harmonic_projection, class_records, mint_projected_certificate)
    W = ...  # your (NS, NY, NY, NY, 3) sigma-modulated profile array
    hp = harmonic_projection(W, axes=(1, 2, 3), sigma_axis=0,
                             weights={0: 1.0, 1: 1.0, 2: 1.0, 3: 1.0})
    recs = class_records(W, axes=(1, 2, 3), weights=..., budget=2.648e-3)
    cert = build()                       # your fixtures.py certificate
    cert["grids"].update(mint_projected_certificate(W, axes=(1, 2, 3)))
No import of the unmerged cell_system package happens here; the block()
wire format is reimplemented byte-for-byte from fixtures.py (read
2026-12-13 at seats/1213/CELLATTACK-1213, reference only).

Run self-test:  python3 solver/interval_cert/harmonic_class.py
Tests:          python3 -m pytest solver/interval_cert/test_harmonic_class.py -q
"""
from __future__ import annotations

import base64
import json
import math
import struct
import sys
from fractions import Fraction

import numpy as np

# ---------------------------------------------------------------------------
# chain targets, read 2026-12-13 from the CELLATTACK-1213 seat file
# solver/interval_cert/cell_system/attack_beltrami.py (interface truth only;
# that package is UNMERGED — nothing here imports it).
VOL = (2 * math.pi) ** 3
I_TARGET = 9.988e-3
DEFECT_BUDGET = 2.648e-3
C_SCALING = 0.5
NU = 1.0
SCHEMA = "awkronos.cell-certificate/v1"


# ---------------------------------------------------------------------------
# wire format: standalone reimplementation of cell_system/fixtures.py block()
# (kind/period/shape/cell/pointwise/quadrature/data_b64; f64 little-endian
#  base64 — exact-binary-rational semantics: the bytes ARE the datum).
# ---------------------------------------------------------------------------

def block(kind, values, *, pointwise="0", quadrature="0",
          shape=(4, 4, 4, 4), period="1", cell="1"):
    comps = {"scalar": 1, "vector": 3, "matrix": 9}[kind]
    flat = []
    for v in values:
        if isinstance(v, (list, tuple, np.ndarray)):
            vv = [float(x) for x in np.asarray(v, dtype=object).ravel().tolist()]
            assert len(vv) == comps, (kind, len(vv), comps)
            flat.extend(vv)
        else:
            flat.extend([float(v)] + [0.0] * (comps - 1))
    b64 = base64.b64encode(struct.pack(f"<{len(flat)}d", *flat)).decode()
    return {"kind": kind, "period": period, "shape": list(shape),
            "cell": [cell, cell, cell], "pointwise": pointwise,
            "quadrature": quadrature, "data_b64": b64}


def unblock(blk):
    """Decode a block() dict back to a (n, comps) float array (round-trip)."""
    raw = base64.b64decode(blk["data_b64"])
    comps = {"scalar": 1, "vector": 3, "matrix": 9}[blk["kind"]]
    vals = struct.unpack(f"<{len(raw) // 8}d", raw)
    return np.asarray(vals, dtype=float).reshape(-1, comps)


# ---------------------------------------------------------------------------
# profiles: ndarray of lattice shape (n0, ..., nk) optionally with a trailing
# component axis of size 1/3/9. `axes` names the lattice axes to operate on;
# the trailing component axis is never a lattice axis.
# ---------------------------------------------------------------------------

def _is_vector(u):
    return u.ndim >= 2 and u.shape[-1] in (1, 3, 9)


def _lattice_shape(u):
    return u.shape[:-1] if _is_vector(u) else u.shape


def dirichlet_energy(u, weights, axes, *, exact=False):
    """E(u) = sum_{a in axes} w_a * sum_grid (u[+1_a] - u)^2, undirected
    nearest-neighbour edges of the periodic product lattice, each counted
    once. Vector components are summed (squared norm). exact=True keeps
    every value a Fraction."""
    arr = np.asarray(u, dtype=object if exact else float)
    total = Fraction(0) if exact else 0.0
    for ax in axes:
        w = weights.get(ax, 1)
        w = Fraction(w) if exact else float(w)
        d = np.roll(arr, -1, axis=ax) - arr
        if exact:
            total = total + w * _frac_sum(d * d)
        else:
            total = total + w * float(np.sum(d * d))
    return total


def _frac_sum(a):
    t = Fraction(0)
    for x in np.asarray(a, dtype=object).ravel():
        t += x if isinstance(x, Fraction) else Fraction(x)
    return t


def laplacian_symbol(shape, weights, axes):
    """s(p) array over the full profile shape (component axis broadcast 0):
    s(p) = sum_a w_a * 2 (1 - cos(2 pi p_a / N_a)) in np.fft order."""
    sym = np.zeros(shape, dtype=float)
    for ax in axes:
        n = shape[ax]
        p = np.fft.fftfreq(n) * n
        s = float(weights.get(ax, 1)) * 2.0 * (1.0 - np.cos(2 * math.pi * p / n))
        view = [1] * len(shape)
        view[ax] = n
        sym = sym + s.reshape(view)
    return sym


def _vol_factor(u, axes):
    """Chain-unit factor f = VOL / n_grid_points: raw grid sums become the
    VOL-weighted means attack_beltrami measures (I_TARGET, DEFECT_BUDGET,
    l2vals are all in these units)."""
    arr = np.asarray(u, dtype=float)
    n = 1
    for ax in range(arr.ndim):
        if ax != arr.ndim - 1 or not _is_vector(arr):
            n *= arr.shape[ax]
    return VOL / n


def spectral_energy(u, weights, axes):
    """E computed spectrally: for each component, sum_p s(p) |f^_p|^2 / N_t,
    N_t = product of the TRANSFORMED axis sizes (partial-FFT Parseval; sums
    over the remaining axes give the raw edge sum exactly). Returns (E,
    rows) with rows = [{"mode": p, "mass", "symbol", "energy"}]."""
    arr = np.asarray(u, dtype=float)
    lat_shape = _lattice_shape(arr)
    axes = tuple(axes)
    la = tuple(ax for ax in axes)
    nrm = int(np.prod([arr.shape[ax] for ax in la]))
    tot = np.zeros(lat_shape)
    if _is_vector(arr):
        for cc in range(arr.shape[-1]):
            F = np.fft.fftn(arr[..., cc], axes=la)
            tot = tot + (F.real ** 2 + F.imag ** 2) / nrm
    else:
        F = np.fft.fftn(arr, axes=la)
        tot = (F.real ** 2 + F.imag ** 2) / nrm
    # symbol over lattice shape only
    sym = np.zeros(lat_shape)
    for ax in la:
        n = lat_shape[ax]
        p = np.fft.fftfreq(n) * n
        s = float(weights.get(ax, 1)) * 2.0 * (1.0 - np.cos(2 * math.pi * p / n))
        view = [1] * len(lat_shape)
        view[ax] = n
        sym = sym + s.reshape(view)
    share = tot * sym
    E = float(np.sum(share)) * _vol_factor(arr, axes)
    rows = []
    thresh = 1e-9 * max(1.0, float(tot.sum()))
    for idx in np.ndindex(*lat_shape):
        if share[idx] > thresh or tot[idx] > thresh:
            mode = [int(i) if i <= lat_shape[k] // 2 else int(i) - int(lat_shape[k])
                    for k, i in enumerate(idx)]
            rows.append({"mode": mode, "mass": float(tot[idx]),
                         "symbol": float(sym[idx]),
                         "energy": float(share[idx])})
    return E, rows


# ---------------------------------------------------------------------------
# harmonic projection
# ---------------------------------------------------------------------------

def harmonic_projection(u, *, weights=None, axes=(0, 1, 2), sigma_axis=None,
                        pins=None):
    """Project u onto the kernel of the Laplacian on `axes` and split.

    weights: dict axis -> edge weight (default 1). axes: the periodic
    lattice axes whose zero modes define H. sigma_axis: an extra axis whose
    edges join the ENERGY (not the projection). pins: optional
    {full non-component index tuple: value(s)} fixing boundary data; then
    H u is the Dirichlet harmonic extension solved per outer slice
    (float64 here; see `harmonic_projection_exact` for the Fraction twin).

    Returns dict: harm, nonharm, E_total, E_harm, E_nonharm, E_spectral,
    pythagorean_residual, spectral_vs_edge_residual, modes, exact."""
    arr = np.asarray(u, dtype=float)
    if weights is None:
        weights = {}
    axes = tuple(axes)
    w = {ax: float(weights.get(ax, 1)) for ax in range(arr.ndim)}

    exact = False
    if pins is None:
        harm = arr.mean(axis=axes, keepdims=True) + np.zeros_like(arr)
    else:
        harm = _harmonic_extension(arr, w, axes, pins)

    nonharm = arr - harm
    energy_axes = tuple(sorted(set(axes) |
                               ({sigma_axis} if sigma_axis is not None else set())))
    f = _vol_factor(arr, energy_axes)
    E_total = dirichlet_energy(arr, w, energy_axes) * f
    E_harm = dirichlet_energy(harm, w, energy_axes) * f
    E_nonh = dirichlet_energy(nonharm, w, energy_axes) * f
    E_spec, rows = spectral_energy(arr, w, axes)
    res = abs(E_total - (E_harm + E_nonh))
    # spectral-vs-edge residual only meaningful when energy axes == axes
    spec_res = abs(E_total - E_spec) if energy_axes == axes else None
    return {"harm": harm, "nonharm": nonharm,
            "E_total": E_total, "E_harm": E_harm, "E_nonharm": E_nonh,
            "E_spectral": E_spec,
            "pythagorean_residual": res,
            "spectral_vs_edge_residual": spec_res,
            "modes": rows, "exact": exact, "axes": axes}


def harmonic_projection_exact(u, *, weights, axes, pins=None):
    """Fraction-exact twin of harmonic_projection for small scalar lattices.
    u: nested lists / object array of Fraction/int covering exactly `axes`.
    Same dict contract minus the spectral leg (FFT is a float instrument).
    With `pins` the harmonic part is the exact Dirichlet extension
    (`harmonic_extension_fraction`); without, the grid mean."""
    arr = np.asarray(u, dtype=object)
    for x in arr.ravel():
        if not isinstance(x, (Fraction, int)):
            raise ValueError(f"exact path needs int/Fraction, got {type(x)}")
    axes = tuple(axes)
    if arr.ndim != len(axes):
        raise ValueError("exact path takes scalar lattices spanning `axes`")
    w = {ax: Fraction(weights.get(ax, 1)) for ax in axes}
    if pins is None:
        n = int(np.prod([arr.shape[ax] for ax in axes]))
        harm = _exact_axis_mean(arr, axes, n)
    else:
        sol = harmonic_extension_fraction(arr.shape, w, pins, axes=axes)
        harm = np.zeros(arr.shape, dtype=object)
        for c in np.ndindex(*arr.shape):
            harm[c] = sol[c]
    nonharm = arr - harm
    E_total = dirichlet_energy(arr, w, axes, exact=True)
    E_harm = dirichlet_energy(harm, w, axes, exact=True)
    E_nonh = dirichlet_energy(nonharm, w, axes, exact=True)
    res = E_total - (E_harm + E_nonh)
    return {"harm": harm, "nonharm": nonharm, "E_total": E_total,
            "E_harm": E_harm, "E_nonharm": E_nonh,
            "pythagorean_residual": res, "exact": True, "axes": axes}


def _exact_axis_mean(arr, axes, n):
    shape = arr.shape
    harm = np.zeros(shape, dtype=object)
    lat_idx = [np.arange(shape[ax]) for ax in axes]
    for idx in np.ndindex(*shape):
        outer = [i for ax, i in enumerate(idx) if ax not in axes]
        acc = Fraction(0)
        for sub in np.ndindex(*[shape[ax] for ax in axes]):
            full = list(idx)
            for ax, k in zip(axes, sub):
                full[ax] = k
            v = arr[tuple(full)]
            acc += v if np.ndim(v) == 0 else Fraction(v)
        harm[idx] = acc / n
    return harm


def _harmonic_extension(arr, w, axes, pins):
    """Float64 Dirichlet harmonic extension. `pins` maps FULL non-component
    index tuples (lattice coords along `axes`, outer coords elsewhere) to a
    scalar or one value per component. Solved per outer-index slice; a
    slice without pins falls back to the zero-mode mean on that slice.
    Dense reduced-Laplacian solve, capped at 4096 lattice nodes."""
    nd = arr.ndim
    vec = _is_vector(arr)
    lat_shape = tuple(arr.shape[ax] for ax in axes)
    n = int(np.prod(lat_shape))
    if n > 4096:
        raise ValueError("pinned float solve capped at 4096 lattice nodes; "
                         "use the zero-mode projection or a smaller lattice")
    coords = list(np.ndindex(*lat_shape))
    idx_of = {c: k for k, c in enumerate(coords)}
    lattice_of = {t: tuple(t[ax] for ax in axes) for t in pins}
    pinned = {idx_of[c] for c in lattice_of.values()}
    free = [k for k in range(n) if k not in pinned]
    pos = {k: r for r, k in enumerate(free)}
    A = np.zeros((len(free), len(free)))
    nbrs = {}                     # free row -> [(pinned idx, weight)]
    for ax in axes:
        wa = float(w.get(ax, 1.0))
        for k, c in enumerate(coords):
            if k in pinned:
                continue
            for step in (1, -1):
                cc = list(c)
                cc[ax] = (cc[ax] + step) % lat_shape[ax]
                nb = idx_of[tuple(cc)]
                A[pos[k], pos[k]] += wa
                if nb in pinned:
                    nbrs.setdefault(pos[k], []).append((nb, wa))
                else:
                    A[pos[k], pos[nb]] -= wa
    comp = arr.shape[-1] if vec else 1
    outer_axes = [ax for ax in range(nd)
                  if ax not in axes and not (vec and ax == nd - 1)]
    outer_shape = tuple(arr.shape[ax] for ax in outer_axes)
    pin_by_slice = {}
    for t, v in pins.items():
        sl = tuple(t[ax] for ax in outer_axes)
        lat_t = lattice_of[t]
        pin_by_slice.setdefault(sl, {})[idx_of[lat_t]] = np.atleast_1d(
            np.asarray(v, dtype=float))
    out = np.array(arr, dtype=float, copy=True)
    slices = np.ndindex(*outer_shape) if outer_axes else [()]
    for oi in slices:
        pb = pin_by_slice.get(tuple(oi))
        idx = [slice(None)] * nd
        for ax, kk in zip(outer_axes, oi):
            idx[ax] = kk
        sub = out[tuple(idx)]
        if not pb:
            # unpinned slice: zero-mode mean on that slice (sub's axes are
            # exactly the lattice axes once the outer axes are indexed out)
            if vec:
                sub[...] = sub.mean(axis=tuple(range(sub.ndim - 1)))
            else:
                sub[...] = float(sub.mean())
            continue
        B = np.zeros((len(free), comp))
        for r, neis in nbrs.items():
            for nb, wa in neis:
                v = pb[nb]
                B[r] += wa * (v if v.size == comp else np.repeat(v, comp))
        X = np.linalg.solve(A, B)
        field = np.zeros(lat_shape + ((comp,) if vec else ()))
        for r, k in enumerate(free):
            c = coords[k]
            if vec:
                field[c] = X[r]
            else:
                field[c] = X[r, 0]
        for k in pinned:
            c = coords[k]
            v = pb[k]
            if vec:
                field[c] = v if v.size == comp else np.repeat(v, comp)
            else:
                field[c] = v[0]
        if vec:
            idx[-1] = slice(None)
            sub[...] = field.reshape(sub.shape)
        else:
            sub[...] = field
    return out


# ---------------------------------------------------------------------------
# exact Fraction pinned Dirichlet solver (small lattices)
# ---------------------------------------------------------------------------

def harmonic_extension_fraction(lat_shape, weights, pins, *, axes=None):
    """Exact harmonic function on the periodic product lattice
    lat_shape with u[pin] = given Fractions/ints; returns dict
    {index: Fraction} solved by Fraction Gauss elimination of
    (L u)_free = 0. weights: per-axis rational weights (default 1)."""
    axes = tuple(range(len(lat_shape))) if axes is None else tuple(axes)
    coords = list(np.ndindex(*lat_shape))
    idx_of = {c: k for k, c in enumerate(coords)}
    pinned = {idx_of[t] for t in pins}
    free = [k for k in range(len(coords)) if k not in pinned]
    pos = {k: r for r, k in enumerate(free)}
    n = len(free)
    M = [[Fraction(0) for _ in range(n + 1)] for _ in range(n)]
    for r, k in enumerate(free):
        c = coords[k]
        for ax in axes:
            wa = Fraction(weights.get(ax, 1))
            for step in (1, -1):
                cc = list(c)
                cc[ax] = (cc[ax] + step) % lat_shape[ax]
                nb = idx_of[tuple(cc)]
                M[r][r] += wa
                if nb in pinned:
                    M[r][n] += wa * Fraction(pins[tuple(cc)])
                else:
                    M[r][pos[nb]] -= wa
    sol = _gauss_fractions(M, n)
    full = {c: Fraction(0) for c in coords}
    for r, k in enumerate(free):
        full[coords[k]] = sol[r]
    for t, v in pins.items():
        full[t] = Fraction(v)
    return full


def _gauss_fractions(A, n):
    M = [row[:] for row in A]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            raise ValueError("singular reduced Laplacian (isolated free node)")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f * b for a, b in zip(M[r], M[col])]
    return [M[r][n] for r in range(n)]


# ---------------------------------------------------------------------------
# defect surrogate and class records
# ---------------------------------------------------------------------------

def defect_residual(u, *, sigma_axis, weights, nu=NU, c=C_SCALING,
                    spatial_axes=None):
    """Measured linearized residual R = D0_sigma u + (-nu Lap_y + c) u on
    the (sigma, y) periodic grid (D0 = centred first difference) and its
    grid-mean L2 norm sqrt(mean |R|^2). Declared surrogate leg: this is
    the attack_beltrami residual (a' + (nu lam^2 + c) a) psi read as an
    operator identity on sigma-modulated Beltrami profiles; the cell
    system's frame machinery is what licenses replacing the nonlinear
    term there — here it is a STATED surrogate, not a PDE claim.

    Returns (R, ||R||_grid_mean)."""
    arr = np.asarray(u, dtype=float)
    nd = arr.ndim
    vec = _is_vector(arr)
    lat_axes = [ax for ax in range(nd - (1 if vec else 0))
                if ax != sigma_axis]
    if spatial_axes is not None:
        lat_axes = [ax for ax in spatial_axes if ax != sigma_axis]
    d0 = (np.roll(arr, -1, axis=sigma_axis) -
          np.roll(arr, 1, axis=sigma_axis)) / 2.0
    lap = np.zeros_like(arr)
    for ax in lat_axes:
        wa = float(weights.get(ax, 1))
        lap = lap + wa * (2 * arr - np.roll(arr, -1, axis=ax)
                          - np.roll(arr, 1, axis=ax))
    R = d0 + (nu * lap + c * arr)
    n = int(np.prod([arr.shape[ax] for ax in range(nd)
                     if not (vec and ax == nd - 1)]))
    norm = float(np.sqrt(np.sum(R * R) * VOL / n))
    return R, norm


def shells(u, *, weights, axes, tol=1e-9, vol=True):
    """Group FFT mass by spatial symbol value s(p) = lambda^2.
    Returns [(lambda, I_shell, mass)] with I_shell = lambda^2 * mass — the
    shell's share of the Dirichlet energy E_axes(u), in VOL-weighted chain
    units (vol=True, matching attack_beltrami's I_TARGET convention; the
    raw grid sum is mass * (n_pts/VOL))."""
    arr = np.asarray(u, dtype=float)
    lat_shape = _lattice_shape(arr)
    nrm = int(np.prod([arr.shape[ax] for ax in axes]))
    la = tuple(axes)
    tot = np.zeros(lat_shape)
    if _is_vector(arr):
        for cc in range(arr.shape[-1]):
            F = np.fft.fftn(arr[..., cc], axes=la)
            tot = tot + (F.real ** 2 + F.imag ** 2) / nrm
    else:
        F = np.fft.fftn(arr, axes=la)
        tot = (F.real ** 2 + F.imag ** 2) / nrm
    sym = np.zeros(lat_shape)
    for ax in la:
        n = lat_shape[ax]
        p = np.fft.fftfreq(n) * n
        s = float(weights.get(ax, 1)) * 2.0 * (1.0 - np.cos(2 * math.pi * p / n))
        view = [1] * len(lat_shape)
        view[ax] = n
        sym = sym + s.reshape(view)
    groups = {}
    thresh = tol * max(1.0, float(tot.sum()))
    for idx in np.ndindex(*lat_shape):
        m = float(tot[idx])
        if m <= thresh:
            continue
        lam = math.sqrt(max(float(sym[idx]), 0.0))
        key = round(lam, 9)
        g = groups.setdefault(key, {"lam": lam, "mass": 0.0})
        g["mass"] += m
    rows = sorted((g["lam"], g["lam"] ** 2 * g["mass"], g["mass"])
                  for g in groups.values())
    if vol:
        f = _vol_factor(arr, axes)
        rows = [(l, I * f, m * f) for (l, I, m) in rows]
    return rows


def class_records(u, *, weights, axes, budget=DEFECT_BUDGET, nu=NU,
                  c=C_SCALING, sigma_axis=None):
    """The CLASS THEOREM as records. For each spatial shell detected in u
    (fixed zero-mode/harmonic data + shell membership = the class), the
    defect floor sqrt(I)*(nu*lam + c/lam) — attained by the sigma-constant
    representative, hence the class MINIMUM of the declared surrogate — and
    the verdict: floor > budget => EVERY representative misses the budget.

    Returns list of dicts with at least the keys
      class, harmonic_energy, defect_floor, budget, class_misses_budget,
      proof: "pythagorean"
    plus measurement extras (I_shell, mass, lambda, E_total, E_harm,
    pythagorean_residual). The final row aggregates all shells by the
    orthogonal (Minkowski) leg floor = sqrt(sum floor_i^2)."""
    hp = harmonic_projection(u, weights=weights, axes=axes,
                             sigma_axis=sigma_axis)
    E_total = float(hp["E_total"])
    rows = []
    shell_rows = shells(u, weights=weights, axes=axes)
    I_tot = sum(I for (_l, I, _m) in shell_rows)
    for lam, I_shell, mass in shell_rows:
        floor = 0.0 if lam <= 1e-12 else math.sqrt(I_shell) * (nu * lam + c / lam)
        rows.append({
            "class": f"shell_spectral_lambda={lam:.9g}",
            "harmonic_energy": float(hp["E_harm"]),
            "defect_floor": floor,
            "budget": float(budget),
            "class_misses_budget": bool(floor > budget),
            "proof": "pythagorean",
            "I_shell": I_shell, "mass": mass, "lambda": lam,
            "E_total": E_total, "I_total": I_tot,
            "energy_share": (I_shell / I_tot if I_tot else 0.0),
            "pythagorean_residual": float(hp["pythagorean_residual"]),
        })
    agg = math.sqrt(sum(r["defect_floor"] ** 2 for r in rows))
    rows.append({
        "class": "union_all_shells",
        "harmonic_energy": float(hp["E_harm"]),
        "defect_floor": agg,
        "budget": float(budget),
        "class_misses_budget": bool(agg > budget),
        "proof": "pythagorean",
        "I_shell": I_tot, "mass": None, "lambda": None,
        "E_total": E_total, "I_total": I_tot, "energy_share": 1.0,
        "pythagorean_residual": float(hp["pythagorean_residual"]),
    })
    return rows


# ---------------------------------------------------------------------------
# Beltrami family (interface-compatible with attack_beltrami) and minting
# ---------------------------------------------------------------------------

def beltrami_psi(x, y, z, l):
    """ABC Beltrami mode, curl psi = l psi:
    psi = (sin l y + cos l z, sin l z + cos l x, sin l x + cos l y)."""
    return (math.sin(l * y) + math.cos(l * z),
            math.sin(l * z) + math.cos(l * x),
            math.sin(l * x) + math.cos(l * y))


def beltrami_profile(lam=1, nsigma=8, n=8, sigma_mode=1, I_target=I_TARGET):
    """Sample W(sigma,y) = A sin(sigma_mode*sigma) psi_lam(y) on the
    periodic (sigma, y) grid, amplitude A set so the MEASURED discrete
    spatial Dirichlet energy E_y equals I_target exactly (rectangle rule:
    N >= 2*degree+1 keeps the trig polynomial exact on the grid).
    Returns (W array (nsigma, n, n, n, 3), A)."""
    s = np.arange(nsigma) / nsigma * 2 * math.pi
    t = np.arange(n) / n * 2 * math.pi
    S, T1, T2, T3 = np.meshgrid(s, t, t, t, indexing="ij")
    psi = np.stack([np.sin(lam * T2) + np.cos(lam * T3),
                    np.sin(lam * T3) + np.cos(lam * T1),
                    np.sin(lam * T1) + np.cos(lam * T2)], axis=-1)
    # sigma_mode=0: sigma-CONSTANT amplitude — the class representative that
    # ATTAINS the defect floor (the q-arm of the surrogate vanishes exactly)
    a = np.ones_like(S) if sigma_mode == 0 else np.sin(sigma_mode * S)
    W0 = a[..., None] * psi
    weights = {1: 1.0, 2: 1.0, 3: 1.0}
    E0 = dirichlet_energy(W0, weights, (1, 2, 3)) * _vol_factor(W0, (1, 2, 3))
    A = math.sqrt(I_target / E0)
    return W0 * A, A


def beltrami_class_sweep(lams=None, *, nsigma=8, n=16, nu=NU, c=C_SCALING,
                         I_target=I_TARGET, budget=DEFECT_BUDGET):
    """Reproduce the CELLATTACK-1213 Beltrami sweep through the class
    machinery. For each integer Beltrami index lam the sampled profile's
    FFT concentrates on ONE spatial shell; the generator measures its
    discrete lambda and energy and emits the class record + the AM-GM
    comparison. `attack_beltrami.py:family_point/sweep` is the reference
    this is checked against (constants copied above from that seat file)."""
    if lams is None:
        lams = [1, 2, 3, 4]
    axes = (1, 2, 3)
    weights = {1: 1.0, 2: 1.0, 3: 1.0}
    out = []
    for l in lams:
        W, A = beltrami_profile(l, nsigma=nsigma, n=n, I_target=I_target)
        recs = class_records(W, weights=weights, axes=axes, budget=budget,
                             nu=nu, c=c, sigma_axis=0)
        shell = max(recs[:-1], key=lambda r: r["I_shell"])
        _R, dnorm = defect_residual(W, sigma_axis=0, weights=weights,
                                    nu=nu, c=c)
        out.append({
            "beltrami_index": l,
            "lambda_discrete": shell["lambda"],
            "I_measured": shell["I_shell"],
            "class_floor_discrete": shell["defect_floor"],
            "class_floor_continuum_lam": math.sqrt(I_target) * (nu * l + c / l),
            "defect_measured": dnorm,
            "wall_floor_over_budget": shell["defect_floor"] / budget,
            "wall_measured_over_budget": dnorm / budget,
            "record": shell,
        })
    lam_star = math.sqrt(c / nu)
    amgm = {
        "lambda_star": lam_star,
        "am_gm_true_2sqrt_nu_c_I": 2.0 * math.sqrt(nu * c * I_target),
        "attack_beltrami_stated_sqrt_2nu_c_I": math.sqrt(2 * nu * c * I_target),
        "ratio_true_to_stated": math.sqrt(2.0),
        "wall_true_over_budget": 2 * math.sqrt(nu * c * I_target) / budget,
        "wall_stated_over_budget": math.sqrt(2 * nu * c * I_target) / budget,
    }
    return {"family": "harmonic_class_beltrami_sweep/HODGETOOLS-1213",
            "targets": {"I": I_target, "budget": budget, "nu": nu, "c": c},
            "rows": out, "am_gm": amgm}


def mint_projected_certificate(u, *, weights, axes, sigma_axis=0,
                               pointwise="1e-6", shape=None):
    """Emit the harmonic/nonharmonic split and the declared defect residual
    as awkronos.cell-certificate/v1 block() grids ready for the CELLATTACK
    verifier lane:

        cert = build()
        cert["grids"].update(mint_projected_certificate(
            W, weights=..., axes=(1, 2, 3)))

    Keys: harmonic_part, nonharmonic_part, actuator_sum (= W - H W, the
    projected profile), defect_norm (= declared residual R). Rows are flat
    in the fixtures order (sigma major, then y1, y2, y3) with block()
    shape=(NS, NY, NY, NY)."""
    arr = np.asarray(u, dtype=float)
    hp = harmonic_projection(arr, weights=weights, axes=axes,
                             sigma_axis=sigma_axis)
    R, _ = defect_residual(arr, sigma_axis=sigma_axis, weights=weights)
    shp = list(shape or arr.shape[:4])

    def flat(a):
        a = np.asarray(a, dtype=float)
        if a.ndim == len(shp):
            a = a[..., None]
        return [[float(x) for x in v] for v in a.reshape(-1, a.shape[-1])]

    return {
        "harmonic_part": block("vector", flat(hp["harm"]),
                               pointwise=pointwise, shape=shp),
        "nonharmonic_part": block("vector", flat(hp["nonharm"]),
                                  pointwise=pointwise, shape=shp),
        "actuator_sum": block("vector", flat(hp["nonharm"]),
                              pointwise=pointwise, shape=shp),
        "defect_norm": block("vector", flat(R), pointwise=pointwise,
                             shape=shp),
    }


# ---------------------------------------------------------------------------
# self-test
# ---------------------------------------------------------------------------

def selftest() -> dict:
    """Exact Pythagoras on a pinned rational lattice, float torus identity,
    spectral-vs-edge agreement, and the Beltrami class reproduction. Used
    by the golden tests."""
    # 1. exact Fractions, pinned 3x3x3 scalar lattice
    lat = (3, 3, 3)
    pins = {(0, 0, 0): Fraction(1), (1, 1, 1): Fraction(-1),
            (2, 2, 0): Fraction(1, 2)}
    Hu = harmonic_extension_fraction(lat, {}, pins)
    # a class representative: harmonic + a zero-pin bump
    bump = {(1, 0, 0): Fraction(2), (2, 1, 2): Fraction(-1)}
    v = dict(Hu)
    for k, x in bump.items():
        v[k] = v[k] + x
    E = lambda f: _edge_energy_fraction(lat, f)
    eta = {k: v[k] - Hu[k] for k in v}
    pyth = E(v) - (E(Hu) + E(eta))
    gap = E(v) - E(Hu)
    # 2. float torus projection + spectral identity (spatial axes only;
    #    H = per-sigma spatial mean, cross leg vanishes slice-wise)
    W, A = beltrami_profile(1, nsigma=8, n=16)
    pr = harmonic_projection(W, weights={1: 1.0, 2: 1.0, 3: 1.0},
                             axes=(1, 2, 3))
    # 3. attainment: sigma-CONSTANT representative hits the floor exactly
    Wc, Ac = beltrami_profile(2, nsigma=8, n=16, sigma_mode=0)
    rec_c = class_records(Wc, weights={1: 1.0, 2: 1.0, 3: 1.0}, axes=(1, 2, 3),
                          sigma_axis=0)
    shell_c = max(rec_c[:-1], key=lambda r: r["I_shell"])
    _Rc, d_c = defect_residual(Wc, sigma_axis=0,
                               weights={1: 1.0, 2: 1.0, 3: 1.0},
                               nu=NU, c=C_SCALING)
    attainment_gap = d_c - shell_c["defect_floor"]
    # 4. Beltrami class sweep
    sw = beltrami_class_sweep()
    return {
        "exact_fraction_pythagorean_residual": float(pyth),
        "exact_fraction_class_min_gap": float(gap),
        "torus_pythagorean_residual": pr["pythagorean_residual"],
        "spectral_vs_edge_residual": pr["spectral_vs_edge_residual"],
        "amplitude_A": A,
        "attainment_gap_sigma_constant": attainment_gap,
        "attainment_floor": shell_c["defect_floor"],
        "attainment_defect": d_c,
        "sweep": sw,
    }


def _edge_energy_fraction(lat, f):
    """E = sum over undirected nearest-neighbour periodic edges of
    (f_i - f_j)^2, in Fractions."""
    t = Fraction(0)
    for c in np.ndindex(*lat):
        for ax in range(len(lat)):
            cc = list(c)
            cc[ax] = (cc[ax] + 1) % lat[ax]
            d = f[c] - f[tuple(cc)]
            t += d * d
    return t


if __name__ == "__main__":
    st = selftest()
    sw = st.pop("sweep")
    print(json.dumps(st, indent=2, sort_keys=True))
    print(json.dumps({"am_gm": sw["am_gm"]}, indent=2, sort_keys=True))
    for r in sw["rows"]:
        print(json.dumps({k: r[k] for k in
                          ("beltrami_index", "lambda_discrete", "I_measured",
                           "class_floor_discrete", "class_floor_continuum_lam",
                           "defect_measured", "wall_measured_over_budget")},
                         sort_keys=True))
    sys.exit(0)
