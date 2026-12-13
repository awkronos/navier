"""128-bit Arb interval core for the AB-DATA-1213 external-data verifier.

Every numeric verdict in this package is computed over `flint.arb` balls at
PREC_BITS = 128 mantissa bits, the precision the Alpoge-Buckmaster paper
names for its own (unpublished) verifier. An inequality `a <= b` between
arb balls is PASS iff a.upper() <= b.lower(); FAIL iff a.lower() > b.upper();
otherwise UNDECIDED with the reported width max(diam a, diam b).

Provenance: statements transcribed from the pinned external package
tristanbuckmaster/navier-stokes @ ad53419de079eb8f95f20313473374624a348546
(UNLICENSED - statements only, no proof code vendored; see ab15/README.md).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Callable

from flint import arb, fmpq, ctx

PREC_BITS = 128


def set_precision(bits: int = PREC_BITS) -> None:
    ctx.prec = bits


def A(x) -> arb:
    """Convert to a 128-bit ball. str/Fraction/int -> exact; float -> its
    exact rational value (no hidden bits); arb -> itself."""
    if isinstance(x, arb):
        return x
    if isinstance(x, bool):
        raise TypeError("bool is not a number here")
    if isinstance(x, int):
        return arb(x)
    if isinstance(x, Fraction):
        return arb(fmpq(x.numerator, x.denominator))
    if isinstance(x, str):
        return arb(x)
    if isinstance(x, float):
        f = Fraction(x)
        return arb(f.numerator) / arb(f.denominator)
    raise TypeError(f"unsupported scalar {type(x)}")


def _lo(a: arb):
    return a.lower()


def _hi(a: arb):
    return a.upper()


@dataclass
class Leaf:
    """One atomic check in the spec."""
    name: str                       # "<field>.<clause>" with Lean anchor
    lhs: object = None              # arb | None
    rhs: object = None              # arb | None
    relation: str = "eq"            # le | lt | ne | eq | struct | integral
    status: str = "NA"              # PASS | FAIL | UNDECIDED | STRUCT | NA
    margin: object = None           # arb slack (signed rhs-lhs when decided)
    width: object = None            # arb governing interval width
    note: str = ""

    def as_dict(self) -> dict:
        def _s(v):
            return None if v is None else str(v)
        return {"name": self.name, "relation": self.relation,
                "status": self.status, "lhs": _s(self.lhs), "rhs": _s(self.rhs),
                "margin": _s(self.margin), "width": _s(self.width),
                "note": self.note}


def _exact(x):
    """Fraction for exactly-given values (int/Fraction/plain numeric or
    a/b decimal strings); None for balls/floats/unknown."""
    if isinstance(x, bool):
        return None
    if isinstance(x, int):
        return Fraction(x)
    if isinstance(x, Fraction):
        return x
    if isinstance(x, str):
        s = x.strip()
        if s.startswith("["):
            return None
        try:
            return Fraction(s)
        except (ValueError, ZeroDivisionError):
            return None
    return None


def width_of(x: arb) -> arb:
    return x.upper() - x.lower()


def le(name: str, lhs, rhs, note: str = "", strict: bool = False) -> Leaf:
    e1, e2 = _exact(lhs), _exact(rhs)
    if e1 is not None and e2 is not None:
        ok = (e1 < e2) if strict else (e1 <= e2)
        return Leaf(name=name, lhs=A(e1), rhs=A(e2),
                    relation="lt" if strict else "le",
                    status="PASS" if ok else "FAIL",
                    margin=A(e2 - e1), width=A(0),
                    note=(note + " " if note else "") + "exact rational comparison")
    a, b = A(lhs), A(rhs)
    lf = Leaf(name=name, lhs=a, rhs=b, relation="lt" if strict else "le",
              note=note, width=max(width_of(a), width_of(b)))
    if _hi(a) <= _lo(b):
        lf.status = "PASS"
        lf.margin = b - a
    elif _lo(a) > _hi(b):
        lf.status = "FAIL"
        lf.margin = b - a
    else:
        lf.status = "UNDECIDED"
    return lf


def lt(name: str, lhs, rhs, note: str = "") -> Leaf:
    e1, e2 = _exact(lhs), _exact(rhs)
    if e1 is not None and e2 is not None:
        ok = e1 < e2
        return Leaf(name=name, lhs=A(e1), rhs=A(e2), relation="lt",
                    status="PASS" if ok else "FAIL", margin=A(e2 - e1), width=A(0),
                    note=(note + " " if note else "") + "exact rational comparison")
    a, b = A(lhs), A(rhs)
    lf = Leaf(name=name, lhs=a, rhs=b, relation="lt", note=note,
              width=max(width_of(a), width_of(b)))
    if _hi(a) < _lo(b):
        lf.status = "PASS"
        lf.margin = b - a
    elif _lo(a) >= _hi(b):
        lf.status = "FAIL"
        lf.margin = b - a
    else:
        lf.status = "UNDECIDED"
    return lf


def eq(name: str, lhs, rhs, note: str = "") -> Leaf:
    e1, e2 = _exact(lhs), _exact(rhs)
    if e1 is not None and e2 is not None:
        ok = e1 == e2
        return Leaf(name=name, lhs=A(e1), rhs=A(e2), relation="eq",
                    status="PASS" if ok else "FAIL", margin=A(0), width=A(0),
                    note=(note + " " if note else "") + "exact rational comparison")
    a, b = A(lhs), A(rhs)
    lf = Leaf(name=name, lhs=a, rhs=b, relation="eq", note=note,
              width=max(width_of(a), width_of(b)))
    if _lo(a) == _hi(a) and _lo(b) == _hi(b) and _lo(a) == _lo(b):
        lf.status = "PASS"
        lf.margin = A(0)
    elif _hi(a) < _lo(b) or _lo(a) > _hi(b):
        lf.status = "FAIL"
        lf.margin = a - b
    else:
        lf.status = "UNDECIDED"
        lf.margin = a - b
    return lf


def ne(name: str, x, note: str = "") -> Leaf:
    a = A(x)
    lf = Leaf(name=name, lhs=a, rhs=A(0), relation="ne", note=note,
              width=width_of(a))
    if _lo(a) > 0 or _hi(a) < 0:
        lf.status = "PASS"
    elif _lo(a) <= 0 <= _hi(a):
        lf.status = "UNDECIDED" if width_of(a) > A(0) else "FAIL"
    else:
        lf.status = "FAIL"
    return lf


def struct(name: str, note: str = "", passed: bool = False) -> Leaf:
    """A structural/algebraic obligation (class D): PASS only when the bundle
    provider supplies a by-construction certificate (exact identity check),
    else STRUCT (not numerically judgable)."""
    return Leaf(name=name, relation="struct",
                status="PASS" if passed else "STRUCT", note=note)


def integral(name: str, enclosure: Callable[[], object], rhs,
             note: str = "") -> Leaf:
    """A periodLIntegral / Lp bound the bundle proves via its own interval
    enclosure. enclosure() returns an arb upper bound, or None when the
    provider cannot certify it (-> UNDECIDED naming the quantity)."""
    try:
        sup = enclosure()
    except Exception as exc:
        return Leaf(name=name, relation="integral", status="UNDECIDED",
                    note=f"enclosure failed: {exc}. {note}", width=A(1))
    if sup is None:
        return Leaf(name=name, relation="integral", status="UNDECIDED",
                    note=f"no enclosure supplied ({note})", width=A("1e-10"))
    return le(name, sup, rhs, note=f"integral enclosure; {note}")


def _span(lo, hi) -> arb:
    """Ball enclosing [lo, hi] with sound rounding padding.
    (arb(mid, rad) is a centre/radius ball; the str-repr can hide the centre,
    .lower()/.upper() are the truth.)"""
    lo, hi = A(lo), A(hi)
    m = (lo + hi) / 2
    r = (hi - lo) / 2 + arb(2) ** (-(PREC_BITS - 1))
    return arb(m, r)


def _pow_interval(lo: arb, hi: arb, e: int) -> arb:
    """Sound enclosure of x^e for x in [lo, hi]."""
    if e == 0:
        return A(1)
    if _lo(lo) > 0 or _hi(hi) < 0:      # monotone branch, away from 0
        return _span(lo ** e, hi ** e)
    if e % 2 == 0:                       # even power, box crosses 0
        m = max(abs(lo), abs(hi))
        return _span(A(0), m ** e)
    return _span(lo ** e, hi ** e)       # odd power through 0


# ---------------------------------------------------------------- polynomials
# Exact rational univariate/bivariate polynomial machinery: the spec's
# algebraic identities (divergence-free, joins, symmetry) are verified EXACTLY
# over Q, never by sampling.

def eval_poly_mono(coeffs: dict, point) -> Fraction:
    """coeffs: {(i,): c} or {(i, j): c}; point: (x,) or (x, y)."""
    total = Fraction(0)
    for mono, c in coeffs.items():
        v = c
        for e, x in zip(mono, point):
            if e:
                v *= x ** e
        total += v
    return total


def poly_deriv(coeffs: dict, axis: int) -> dict:
    out = {}
    for mono, c in coeffs.items():
        e = mono[axis]
        if e:
            m2 = list(mono)
            m2[axis] = e - 1
            out[tuple(m2)] = out.get(tuple(m2), Fraction(0)) + c * e
    return {k: v for k, v in out.items() if v != 0}


def poly_neg(coeffs: dict) -> dict:
    return {k: -v for k, v in coeffs.items()}


def poly_add(a: dict, b: dict) -> dict:
    out = dict(a)
    for k, v in b.items():
        s = out.get(k, Fraction(0)) + v
        if s:
            out[k] = s
        else:
            out.pop(k, None)
    return out


def poly_scale(a: dict, s: Fraction) -> dict:
    if s == 0:
        return {}
    return {k: v * s for k, v in a.items()}


def poly_mul(a: dict, b: dict) -> dict:
    out = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            m = tuple(x + y for x, y in zip(ma, mb))
            out[m] = out.get(m, Fraction(0)) + ca * cb
    return {k: v for k, v in out.items() if v != 0}


def poly_interval(coeffs: dict, box: list) -> arb:
    """Exact rational coefficients over an interval box (list of (lo, hi)
    tuples or points) -> arb enclosure via interval arithmetic."""
    total = A(0)
    for mono, c in coeffs.items():
        v = A(c)
        for e, x in zip(mono, box):
            lo, hi = (A(x[0]), A(x[1])) if isinstance(x, tuple) else (A(x), A(x))
            v *= _pow_interval(lo, hi, e)
        total += v
    return total
