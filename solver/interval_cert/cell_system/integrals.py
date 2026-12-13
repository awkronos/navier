"""Interval functionals over certificate grid blocks.

A GridBlock stores exact binary rationals (decoded float64 bytes) plus two
declared envelopes owned by the certificate bytes:

  pointwise E   — at EVERY domain point, the true f is within E (per
                  component) of the nearest stored grid value (nearest-
                  neighbour in the periodic box; the envelope must cover
                  interpolation, so a PASS is only as good as the claim,
                  which is part of the bound data, not the verifier);
  quadrature Q  — |integral over the period-cell minus weight*sum(grid)|
                  <= Q for the integrand family the block is used with.

Everything below composes these into sound enclosure balls for
  sup |f|, Lp norms ( (int |f|^p)^{1/p} ), bilinear-form lower bounds
(Gershgorin on the interval symmetric part) and pointwise differences.
The verifier's comparison law lives in ball.py.
"""
from __future__ import annotations

from fractions import Fraction

from .ball import ball, ctx_prec, DEFAULT_PREC
from .schema import GridBlock


def _square_bounds(components, radius: Fraction):
    components = tuple(components)
    lo = sum(max(abs(c) - radius, 0) ** 2 for c in components)
    hi = sum((abs(c) + radius) ** 2 for c in components)
    return lo, hi


def point_norm_sq_bounds(gb: GridBlock, i: int):
    """Sharp squared Euclidean (or matrix Frobenius) bounds on a box."""
    return _square_bounds(gb.values[i], gb.pointwise)


def _sup_squared(bounds, prec: int):
    lo, hi = zip(*bounds)
    with ctx_prec(prec):
        return ball(max(lo)).sqrt().union(ball(max(hi)).sqrt())


def sup_norm(gb: GridBlock, *, prec: int = DEFAULT_PREC):
    """Enclose the supremum using sharp norm bounds on each grid cell."""
    return _sup_squared(
        (point_norm_sq_bounds(gb, i) for i in range(gb.n_points)), prec)


def _root_at(endpoint, p: int):
    return endpoint.root(p) if endpoint > 0 else ball(0)


def _native_squares(gb: GridBlock):
    # Both the repository package and the standalone verifier CLI share the
    # interval backend. NumPy and the JIT remain optional for the verifier.
    try:
        if "." in __package__:
            from ..ns_cert_backend import grid_square_sum
        else:
            from ns_cert_backend import grid_square_sum
    except ImportError:
        return None
    return grid_square_sum(gb.raw, gb.pointwise)


def lp_norm(gb: GridBlock, p: int, *, prec: int = DEFAULT_PREC):
    """Upper and lower bounds on the joint sigma/spatial Euclidean Lp norm.

    The declared quadrature error applies to the integral of the p-th power.
    Matrix norms are Frobenius. Return None as a zero lower bound.
    """
    if p not in (2, 3):
        raise ValueError("p must be 2 or 3 (published clause family)")
    with ctx_prec(prec):
        # Use exact arithmetic for comparisons still undecided at higher
        # precision, and for the optional backend's refusal/overflow cases.
        native = _native_squares(gb) if p == 2 and gb.raw and prec <= 128 else None
        if native is not None:
            lo_sum, hi_sum = map(ball, native)
        else:
            lo_sum = hi_sum = ball(0)
            if p == 2:
                lo = hi = Fraction(0)
                for row in gb.values:
                    a, b = _square_bounds(row, gb.pointwise)
                    lo += a
                    hi += b
                lo_sum, hi_sum = ball(lo), ball(hi)
            else:
                for row in gb.values:
                    a, b = map(ball, _square_bounds(row, gb.pointwise))
                    lo_sum += a * a.sqrt()
                    hi_sum += b * b.sqrt()
        hi = (ball(gb.weight) * hi_sum + ball(gb.quadrature)).upper()
        lo = (ball(gb.weight) * lo_sum - ball(gb.quadrature)).lower()
        return _root_at(hi, p), _root_at(lo, p) if lo > 0 else None


def lp_enclosure(gb: GridBlock, p: int, *, prec: int = DEFAULT_PREC):
    """Two-sided integral enclosure for PASS/FAIL/WIDE decisions."""
    with ctx_prec(prec):
        hi, lo = lp_norm(gb, p, prec=prec)
        return (lo if lo is not None else ball(0)).union(hi)


def spatial_lp_sup(gb: GridBlock, p: int, *, prec: int = DEFAULT_PREC):
    """Enclose sup_sigma of spatial Lp, using the pointwise box contract.

    The nearest sample in each spatial cell bounds the field throughout
    that cell and its sigma slab. A joint-domain quadrature radius cannot
    constrain the worst slab.
    """
    if p not in (2, 3):
        raise ValueError("p must be 2 or 3")
    slab_size = gb.n_points // gb.shape[0]
    spatial_weight = gb.weight * gb.shape[0] / gb.period
    with ctx_prec(prec):
        lo = hi = ball(0)
        for start in range(0, gb.n_points, slab_size):
            lo_slab = hi_slab = ball(0)
            for row in gb.values[start:start + slab_size]:
                a, b = map(ball, _square_bounds(row, gb.pointwise))
                lo_slab += a if p == 2 else a * a.sqrt()
                hi_slab += b if p == 2 else b * b.sqrt()
            lo = max(lo, lo_slab.lower())
            hi = max(hi, hi_slab.upper())
        weight = ball(spatial_weight)
        return _root_at((weight * lo).lower(), p).union(
            _root_at((weight * hi).upper(), p))


def l2(gb: GridBlock, **kw):
    return lp_norm(gb, 2, **kw)


def l3(gb: GridBlock, **kw):
    return lp_norm(gb, 3, **kw)


def strain_infimum(gb: GridBlock, *, prec: int = DEFAULT_PREC):
    """Enclose inf_y lambda_min(sym A(y)) by Gershgorin and Rayleigh bounds."""
    if gb.kind != "matrix":
        raise ValueError("block must be kind='matrix'")
    radius = gb.pointwise
    lo = hi = None
    for row in gb.values:
        for i in range(3):
            diag = row[3 * i + i]
            off = sum(abs((row[3 * i + j] + row[3 * j + i]) / 2) + radius
                      for j in range(3) if i != j)
            lower = diag - radius - off
            upper = diag + radius
            lo = lower if lo is None else min(lo, lower)
            hi = upper if hi is None else min(hi, upper)
    with ctx_prec(prec):
        return ball(lo).union(ball(hi))


def diff_sup(gb_a: GridBlock, gb_b: GridBlock, *, prec: int = DEFAULT_PREC):
    """Enclose sup |a-b| on identical sampled domains."""
    if (gb_a.shape, gb_a.period, gb_a.cell) != (gb_b.shape, gb_b.period, gb_b.cell):
        raise ValueError("grid domains differ")
    if gb_a.kind != gb_b.kind:
        raise ValueError("grid kinds differ")
    radius = gb_a.pointwise + gb_b.pointwise
    return _sup_squared(
        (_square_bounds((x - y for x, y in zip(a, b)), radius)
         for a, b in zip(gb_a.values, gb_b.values)), prec)


def pointwise_weighted_l2(gb: GridBlock, weights: list[Fraction],
                          *, prec: int = DEFAULT_PREC):
    """Ball for ( int sum_j w_j |f_j(y)|^2 )^{1/2} with per-mode weights
    folded exactly, same envelope law as lp_norm. weights index points."""
    E = gb.pointwise
    w = gb.weight
    hi = Fraction(0)
    for i in range(gb.n_points):
        hi += weights[i] * sum((abs(c) + E) ** 2 for c in gb.values[i])
    with ctx_prec(prec):
        inside = ball(w) * ball(hi) + ball(gb.quadrature)
        return inside.sqrt()
