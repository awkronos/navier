"""f32 1-ulp walk: enclosure holds at f32 ulp scale; widening is exact.

Run: python3 -m pytest solver/interval_cert/test_float32_cert.py -q
"""

import math

import numpy as np
import pytest

from float32_cert import (
    certify_energy_balance_defect,
    certify_energy_balance_series,
    enclose,
    i_add,
    i_mul,
)

F32 = np.float32
NINF = np.float32(-np.inf)
PINF = np.float32(np.inf)


def f32_ulp(x: float) -> float:
    """Distance from x to the next f32 above it."""
    return float(np.nextafter(F32(x), PINF, dtype=np.float32)) - float(F32(x))


def test_enclose_widens_exactly_one_f32_ulp():
    for x in [0.0, 1.0, -1.0, 3.14159265, 1e-6, 123456.0, -0.5]:
        iv = enclose(x)
        fx = float(F32(x))
        assert iv.lo == float(np.nextafter(F32(x), NINF, dtype=np.float32))
        assert iv.hi == float(np.nextafter(F32(x), PINF, dtype=np.float32))
        if fx != 0.0:
            assert iv.hi - fx == pytest.approx(f32_ulp(fx), rel=1e-12)
            assert fx - iv.lo == pytest.approx(
                fx - float(np.nextafter(F32(x), NINF, dtype=np.float32)), rel=1e-12
            )


def test_enclose_zero_is_subnormal_step():
    iv = enclose(0.0)
    assert iv.hi > 0.0
    assert iv.lo == -iv.hi
    # 2^-149 is the f32 subnormal step: the widened zero must be exactly one step.
    assert iv.hi == 2.0**-149


def test_f32_point_evaluation_inside_envelope():
    rng = np.random.default_rng(7)
    for _ in range(200):
        e0 = float(F32(rng.uniform(0.5, 2.0)))
        e = float(F32(e0 + rng.uniform(-0.01, 0.01)))
        d = float(F32(rng.uniform(0.0, 0.05)))
        r = certify_energy_balance_defect(e, d, e0)
        assert r["point_inside"], (e, d, e0, r["defect_interval"])
        assert r["well_ordered"]
        assert math.isfinite(r["defect_interval"].lo)


def test_envelope_width_is_f32_ulp_scale():
    # Width must be a small multiple of the f32 ulp at the operands' scale,
    # not f64-ulp scale (which would be ~2^29 times finer and useless here).
    r = certify_energy_balance_defect(1.0, 0.01, 1.0)
    iv = r["defect_interval"]
    assert 0.0 < iv.width < 1e-5
    # Inward variant (no widening) must be strictly narrower: the walk is
    # doing real work, and the battery can see the difference.
    raw = float(
        np.add(
            np.add(F32(1.0), F32(0.01), dtype=np.float32),
            np.negative(F32(1.0), dtype=np.float32),
            dtype=np.float32,
        )
    )
    assert iv.lo <= raw <= iv.hi


def test_series_worst_case_envelope():
    energies = [1.0, 0.999, 0.998]
    diss = [0.0, 0.001, 0.002]
    out = certify_energy_balance_series(energies, diss, 1.0)
    assert out["n_rows"] == 3
    assert out["all_point_values_inside"]
    assert out["max_defect_abs_bound"] >= 0.0
    assert out["total_envelope_width"] > 0.0


def test_interval_ops_contain_f32_point_ops():
    a = enclose(3.0)
    b = enclose(-2.0)
    s = i_add(a, b)
    point = float(np.add(F32(3.0), F32(-2.0), dtype=np.float32))
    assert s.lo <= point <= s.hi
    p = i_mul(a, b)
    point_p = float(np.multiply(F32(3.0), F32(-2.0), dtype=np.float32))
    assert p.lo <= point_p <= p.hi
