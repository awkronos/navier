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


def _f(fr: Fraction) -> Fraction:
    return fr


def point_norm_sq_bounds(gb: GridBlock, i: int):
    """(lower, upper) of ||v_i||^2 as exact Fractions: (|v|-E)_+^2 <= . <= (|v|+E)^2."""
    E = gb.pointwise
    comps = gb.values[i]
    if gb.kind == "matrix":
        # operator Frobenius norm bounds
        lo = sum(max(abs(c) - E, 0) ** 2 for c in comps)
        hi = sum((abs(c) + E) ** 2 for c in comps)
        return Fraction(lo), Fraction(hi)
    lo = sum(max(abs(c) - E, 0) ** 2 for c in comps)
    hi = sum((abs(c) + E) ** 2 for c in comps)
    return Fraction(lo), Fraction(hi)


def sup_norm(gb: GridBlock, *, prec: int = DEFAULT_PREC):
    """Ball for sup |f| over the domain: union of (||v_i|| + E) — the union
    soundly encloses every point's ball, hence the sup."""
    with ctx_prec(prec):
        best = None
        E = ball(gb.pointwise)
        for i in range(gb.n_points):
            comps = [ball(c) for c in gb.values[i]]
            s = comps[0] * comps[0]
            for c in comps[1:]:
                s = s + c * c
            n = s.sqrt() + E
            best = n if best is None else best.union(n)
        return best if best is not None else ball(0)


def lp_norm(gb: GridBlock, p: int, *, prec: int = DEFAULT_PREC):
    """Ball enclosing ( integral |f|^p )^{1/p}, using the declared
    quadrature envelope. For p in (0, inf): upper = (w*sum u_i^p + Q)^(1/p);
    lower = (w*sum l_i^p - Q)^(1/p)_+ ."""
    if p not in (2, 3):
        raise ValueError("p must be 2 or 3 (published clause family)")
    E = gb.pointwise
    w = gb.weight
    q = gb.quadrature
    hi_sum = Fraction(0)
    lo_sum = Fraction(0)
    for i in range(gb.n_points):
        comps = gb.values[i]
        # componentwise (|c|+E)^p upper, (|c|-E)_+^p lower, exact rationals
        up = sum((abs(c) + E) ** p for c in comps)
        dn = sum(max(abs(c) - E, 0) ** p for c in comps)
        hi_sum += up
        lo_sum += dn
    with ctx_prec(prec):
        hi_in = (ball(w) * ball(hi_sum) + ball(q)).nonnegative_part()
        lo_in = ball(w) * ball(lo_sum) - ball(q)
        hi = hi_in.root(p)
        if lo_in.lower() <= 0:
            return hi, None
        lo = lo_in.root(p)
        return hi, lo


def l2(gb: GridBlock, **kw):
    return lp_norm(gb, 2, **kw)


def l3(gb: GridBlock, **kw):
    return lp_norm(gb, 3, **kw)


def gershgorin_lambda_min_lower(gb: GridBlock, *, prec: int = DEFAULT_PREC):
    """Exact LOWER bound of min_y lambda_min(sym f(y)) for kind='matrix'
    blocks (3x3 row-major). Gershgorin with interval entries:
      lambda_min >= min_i (m_ii - sum_{j!=i}|m_ij|), every entry inside its
    pointwise envelope -> a bound computed EXACTLY in rationals
    (diag - E - sum(|off| + E)), then wrapped in a ball for the verdict.
    Sound but not tight; WIDE verdicts report it as the enclosing method.
    """
    if gb.kind != "matrix":
        raise ValueError("block must be kind='matrix'")
    E = gb.pointwise
    best = None
    for i in range(gb.n_points):
        m = gb.values[i]
        for a in range(3):
            diag = (m[3 * a + a] + m[3 * a + a]) / 2
            offs = []
            for b in range(3):
                if a != b:
                    offs.append((m[3 * a + b] + m[3 * b + a]) / 2)
            val = diag - E - sum(abs(o) + E for o in offs)
            if best is None or val < best:
                best = val
    return ball(best) if best is not None else ball(0)


def diff_sup(gb_a: GridBlock, gb_b: GridBlock, *, prec: int = DEFAULT_PREC):
    """Ball for sup |a - b| given equal shape: max_i || v_a - v_b || +
    (E_a + E_b), both blocks required vector kind and matching shape."""
    if gb_a.shape != gb_b.shape:
        raise ValueError("grid shapes differ")
    if gb_a.kind != gb_b.kind:
        raise ValueError("grid kinds differ")
    Ea, Eb = gb_a.pointwise, gb_b.pointwise
    best = None
    with ctx_prec(prec):
        for i in range(gb_a.n_points):
            comps = [abs(ca - cb) for ca, cb in
                     zip(gb_a.values[i], gb_b.values[i])]
            s = ball(comps[0]) * ball(comps[0]) if comps else ball(0)
            for c in comps[1:]:
                s = s + ball(c) * ball(c)
            n = s.sqrt() + ball(Ea) + ball(Eb)
            best = n if best is None else best.union(n)
    return best if best is not None else ball(0)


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
