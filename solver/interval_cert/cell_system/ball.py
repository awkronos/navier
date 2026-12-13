"""Sound 128-bit Arb interval core for the cell-system verifier.

Every quantity that enters a certificate decision is an ``arb`` ball built
from EXACT input data (``fractions.Fraction`` parsed from decimal/rational
strings in the certificate JSON, or ``fmpq`` directly). python-flint routes
exact rationals through ``arb_set_fmpq``, which rounds the ball OUTWARD, so
``lower()``/``upper()`` (exact ``fmpq`` endpoints) are sound one-sided
bounds of the true value whenever the input enclosures are honest.

Verdict law (three-valued, no silent tolerance) — SOUND ball semantics
via disjointness, NOT the raw ``arb <= arb`` operator (measured
python-flint 0.9.0 trap: it compares MIDPOINTS, so overlapping balls can
compare True; using it as the decision law is unsound):

* ``PASS``  — balls disjoint and ``a`` definitely below ``b`` (exact
  balls: rational endpoint comparison)
* ``FAIL``  — violated on the same sound basis
* ``WIDE``  — the balls overlap: indeterminate at the working precision;
  the caller must raise precision or tighten declared enclosures.

``ctx_prec`` is the precision ladder control: the verifier re-runs every
indeterminate comparison across the ladder (default 64/128/192/256 bits)
and reports the smallest rung that resolves it — that is the field's
explicit precision requirement.

F-012 scope discipline: a PASS here is an interval statement about the
numbers and declared grid enclosures IN THE CERTIFICATE. It encloses
arithmetic and quadrature of the supplied data only; it is not a continuum
residual bound and not Lean proof evidence (the Lean-side consumption of a
passing certificate is a separate, still-open obligation).
"""
from __future__ import annotations

import contextlib
from fractions import Fraction
from typing import Iterable, Sequence

import flint
from flint import arb, fmpq

PASS = "PASS"
FAIL = "FAIL"
WIDE = "WIDE"

# 128-bit default per the external route's stated verifier precision.
DEFAULT_PREC = 128
PRECISION_LADDER: tuple[int, ...] = (64, 128, 192, 256)


def to_fmpq(x) -> fmpq:
    """Exact rational from Fraction/int/str. Floats are REFUSED: a binary
    float is not an exact decimal and must be declared as one in the
    certificate (str), or as (mantissa, exponent), never silently."""
    if isinstance(x, fmpq):
        return x
    if isinstance(x, int):
        return fmpq(x)
    if isinstance(x, Fraction):
        return fmpq(x.numerator, x.denominator)
    if isinstance(x, str):
        try:
            return fmpq(x)  # "3/50", "-7", and (newer flint) decimal strings
        except (ValueError, TypeError):
            fr = Fraction(x)  # decimal/exponent strings, exactly
            return fmpq(fr.numerator, fr.denominator)
    if isinstance(x, (tuple, list)) and len(x) == 2:
        # exact binary datum (mantissa, exponent) == mant * 2**exp
        return fmpq(int(x[0])) * (fmpq(2) ** int(x[1]))
    raise TypeError(f"non-exact input refused: {type(x).__name__} {x!r}")


def ball(x, rad=0, *, prec: int | None = None) -> arb:
    """Ball from exact data. ``rad`` is a declared enclosure radius
    (exact rational); Arb rounds it UP, so the enclosure is honest."""
    if prec is not None:
        with ctx_prec(prec):
            return arb(to_fmpq(x), to_fmpq(rad) if rad else None)
    return arb(to_fmpq(x), to_fmpq(rad) if rad else None)


@contextlib.contextmanager
def ctx_prec(bits: int):
    old = flint.ctx.prec
    flint.ctx.prec = bits
    try:
        yield
    finally:
        flint.ctx.prec = old


def _exact_cmp(a: arb, b: arb) -> bool | None:
    """Both balls exact rationals -> compare endpoints exactly; else None."""
    if a.is_exact() and b.is_exact():
        try:
            qa = a.fmpq()
            qb = b.fmpq()
            return qa <= qb
        except (ValueError, TypeError):
            return None
    return None


def leq(a: arb, b: arb) -> str:
    """Three-valued verdict for a <= b on the SOUND ball semantics.

    Measured trap (python-flint 0.9.0, this lane): ``arb <= arb`` and
    ``upper()/lower()`` comparisons are MIDPOINT comparisons, not ball
    comparisons — using them as a decision law is unsound (two overlapping
    balls can compare True). The sound law is disjointness first:
    non-overlapping balls are definitely ordered; exact balls decide by
    rational endpoints; anything else is indeterminate."""
    eq = _exact_cmp(a, b)
    if eq is not None:
        return PASS if eq else FAIL
    if a.overlaps(b):
        return WIDE
    return PASS if a < b else FAIL


def lt(a: arb, b: arb) -> str:
    if a.is_exact() and b.is_exact():
        try:
            return PASS if a.fmpq() < b.fmpq() else FAIL
        except (ValueError, TypeError):
            pass
    if a.overlaps(b):
        return WIDE
    return PASS if a < b else FAIL


def geq(a: arb, b: arb) -> str:
    return leq(b, a)


def overlap_width(a: arb) -> Fraction:
    """Exact width upper(a) - lower(a) as a rational — the reported
    enclosure width of the computed bound."""
    u, l = a.upper(), a.lower()
    return (Fraction(u.numerator, u.denominator)
            - Fraction(l.numerator, l.denominator))


def arb_sum(terms: Iterable[arb]) -> arb:
    seq = list(terms)
    if not seq:
        return ball(0)
    out = seq[0]
    for t in seq[1:]:
        out = out + t
    return out


def arb_mat_sum(rows: Sequence[Sequence[arb]]) -> list[arb]:
    n = max((len(r) for r in rows), default=0)
    acc = [ball(0) for _ in range(n)]
    for r in rows:
        for i, v in enumerate(r):
            acc[i] = acc[i] + v
    return acc


def fmt(a: arb, digits: int = 12) -> str:
    return a.str(digits)
