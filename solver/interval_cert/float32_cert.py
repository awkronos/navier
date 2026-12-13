#!/usr/bin/env python3
"""Outward-rounded float32 interval certificates (1-ulp walk, WebGPU arm).

f32 twin of :mod:`float64_cert`. The WebGPU spectral kernel
(``solver/src/gpu.rs``) computes in f32, so its diagnostic score needs an
envelope at f32 precision: every operation's endpoints are computed in
float32 (correctly rounded per IEEE-754) and widened by exactly one f32
ulp outward on each side via ``numpy.nextafter`` at float32 precision —
the same soundness law as the f64 walk (an inward variant would silently
shrink the enclosure and is a soundness violation).

Scope guard: identical to ``float64_cert`` — this bounds round-off of the
declared expression in the fixed evaluation order at float32 operands; it
does not enclose WGSL internals that produced the operands (declare an
input radius for that), other summation orders, or any continuum
residual. Observations, never closure claims (FALSIFICATION_LEDGER F-012).
"""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np

__all__ = [
    "Interval",
    "enclose",
    "exact_point",
    "inflate",
    "i_add",
    "i_sub",
    "i_mul",
    "i_div",
    "i_sqrt",
    "certify_energy_balance_defect",
    "certify_energy_balance_series",
    "certificate_record",
    "SCOPE_STATEMENT",
]

SCOPE_STATEMENT = (
    "Interval enclosure of the declared diagnostic expression evaluated at "
    "the reported float32 operands (plus any caller-declared input radius). "
    "It bounds round-off of the score's algebra only, at float32 precision; "
    "it is not a bound on the continuum momentum/dissipation residual and "
    "not proof evidence (FALSIFICATION_LEDGER F-012: numerics remain "
    "observation-only)."
)

_F32 = np.float32
_NINF = np.float32(-np.inf)
_PINF = np.float32(np.inf)


def _down(x) -> float:
    """One f32 ulp toward -inf."""
    return float(np.nextafter(_F32(x), _NINF, dtype=np.float32))


def _up(x) -> float:
    """One f32 ulp toward +inf."""
    return float(np.nextafter(_F32(x), _PINF, dtype=np.float32))


@dataclass(frozen=True, slots=True)
class Interval:
    """Closed interval [lo, hi] with f32-representable endpoints."""

    lo: float
    hi: float

    @property
    def width(self) -> float:
        return self.hi - self.lo


def enclose(x: float) -> Interval:
    """Widen a float32 point by one f32 ulp each way."""
    x = _F32(x)
    if not math.isfinite(float(x)):
        xf = float(x)
        if math.isnan(xf):
            return Interval(float("nan"), float("nan"))
        return Interval(xf, xf)
    return Interval(_down(x), _up(x))


def exact_point(x: float) -> Interval:
    """Singleton interval for data already exactly float32."""
    xf = float(_F32(x))
    return Interval(xf, xf)


def inflate(x: float, rel: float) -> Interval:
    """Operand with declared relative input radius ``rel`` (>= 0)."""
    if not (math.isfinite(rel) and rel >= 0.0):
        raise ValueError("input radius must be finite and >= 0")
    x = float(_F32(x))
    d = math.copysign(abs(x) * rel, x) if x != 0.0 else rel
    return Interval(_down(x - d), _up(x + d))


# --- interval operations: endpoint results computed in f32, widened 1 ulp.

def _f32_op(a: float, b: float, op) -> float:
    return float(op(_F32(a), _F32(b), dtype=np.float32))


def i_add(a: Interval, b: Interval) -> Interval:
    return Interval(
        _down(_f32_op(a.lo, b.lo, np.add)), _up(_f32_op(a.hi, b.hi, np.add))
    )


def i_sub(a: Interval, b: Interval) -> Interval:
    return Interval(
        _down(_f32_op(a.lo, b.hi, np.subtract)),
        _up(_f32_op(a.hi, b.lo, np.subtract)),
    )


def i_mul(a: Interval, b: Interval) -> Interval:
    p = [
        _f32_op(x, y, np.multiply)
        for x in (a.lo, a.hi)
        for y in (b.lo, b.hi)
    ]
    p = [v for v in p if not math.isnan(v)]
    if not p:
        return Interval(float("nan"), float("nan"))
    return Interval(_down(min(p)), _up(max(p)))


def i_div(a: Interval, b: Interval) -> Interval:
    if b.lo <= 0.0 <= b.hi:
        if b.lo == 0.0 and b.hi == 0.0:
            return Interval(float("nan"), float("nan"))
        return Interval(-math.inf, math.inf)
    q = [
        _f32_op(x, y, np.divide)
        for x in (a.lo, a.hi)
        for y in (b.lo, b.hi)
    ]
    q = [v for v in q if not math.isnan(v)]
    if not q:
        return Interval(float("nan"), float("nan"))
    return Interval(_down(min(q)), _up(max(q)))


def i_sqrt(a: Interval) -> Interval:
    if a.hi < 0.0:
        return Interval(float("nan"), float("nan"))
    lo = float(np.sqrt(_F32(max(a.lo, 0.0)), dtype=np.float32))
    hi = float(np.sqrt(_F32(a.hi), dtype=np.float32))
    return Interval(_down(lo), _up(hi))


def _widen_result(i: Interval) -> Interval:
    return Interval(_down(i.lo), _up(i.hi))


def certify_energy_balance_defect(
    energy: float,
    cumulative_dissipation: float,
    initial_energy: float,
    *,
    input_radius: float = 0.0,
) -> dict:
    """Enclose ``defect = E + D - E0`` and ``relative = defect / E0`` at f32."""
    conv = enclose if input_radius == 0.0 else (lambda v: inflate(v, input_radius))
    e, d, e0 = conv(_F32(energy)), conv(_F32(cumulative_dissipation)), conv(_F32(initial_energy))
    defect = _widen_result(i_sub(i_add(e, d), e0))
    rel = _widen_result(i_div(defect, e0))
    # Point value evaluated in f32 (the WebGPU arm's arithmetic).
    point = float(
        np.add(
            np.add(_F32(energy), _F32(cumulative_dissipation), dtype=np.float32),
            np.negative(_F32(initial_energy), dtype=np.float32),
            dtype=np.float32,
        )
    )
    return {
        "defect_interval": defect,
        "relative_interval": rel,
        "point_value": point,
        "point_inside": math.isnan(point) or (defect.lo <= point <= defect.hi),
        "well_ordered": defect.lo <= defect.hi and (rel.lo <= rel.hi),
        "input_radius": float(input_radius),
    }


def certify_energy_balance_series(
    energies,
    cumulative_dissipations,
    initial_energy: float,
    *,
    input_radius: float = 0.0,
) -> dict:
    """Worst-case envelope over a series of observation rows (f32)."""
    rows = []
    worst = 0.0
    widths = 0.0
    all_inside = True
    for e, d in zip(energies, cumulative_dissipations):
        r = certify_energy_balance_defect(
            e, d, initial_energy, input_radius=input_radius
        )
        iv = r["defect_interval"]
        rows.append((e, d, iv))
        worst = max(worst, abs(iv.lo), abs(iv.hi))
        widths += iv.width
        all_inside = all_inside and r["point_inside"]
    return {
        "n_rows": len(rows),
        "max_defect_abs_bound": worst,
        "total_envelope_width": widths,
        "all_point_values_inside": all_inside,
        "rows": rows,
        "initial_energy": float(_F32(initial_energy)),
        "input_radius": float(input_radius),
    }


def certificate_record(payload: dict, *, backend: str, seed: int | None = None) -> dict:
    """Serialize a machine-readable observation record with scope guard."""
    return {
        "kind": "float32_rounding_envelope_observation",
        "scope": SCOPE_STATEMENT,
        "backend": backend,
        "seed": seed,
        "numpy_version": np.__version__,
        "finite_certification": bool(
            payload.get("point_inside")
            and payload.get("well_ordered")
            and math.isfinite(payload["defect_interval"].lo)
            and math.isfinite(payload["defect_interval"].hi)
        )
        if "defect_interval" in payload
        else False,
        "defect_interval": [
            payload["defect_interval"].lo,
            payload["defect_interval"].hi,
        ]
        if "defect_interval" in payload
        else None,
        "max_defect_abs_bound": payload.get("max_defect_abs_bound"),
        "input_radius": payload.get("input_radius"),
    }
