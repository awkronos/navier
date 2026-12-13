#!/usr/bin/env python3
"""Z8FLUID-1212: parity battery for ns_interval_cert.e8 vs float64_cert.py.

Soundness law under test: every envelope operation must reproduce
`math.nextafter(fl(a op b), +/-inf)` BIT-FOR-BIT. A nearest-rounded or
inward-rounded interval kernel is a soundness violation, not a tolerance
pass, so this suite compares IEEE bit patterns, not approximate values, and
plants negative controls (inward variants) to prove the battery can see the
difference class it is supposed to reject.

Run: python3 -m pytest solver/interval_cert/test_ns_interval_cert.py -q
     (or unittest). Needs ~/zke8 (e8c + z8.load). Without the toolchain the
     suite skips with a typed reason; `Z8_REQUIRE=1` turns skip into failure.
"""
from __future__ import annotations

import math
import os
import struct
import sys
import unittest
from pathlib import Path

import pytest

try:
    import numpy as np
    _HAVE_NUMPY = True
except ImportError:  # CI runners without numpy: battery imports, tests skip
    np = None
    _HAVE_NUMPY = False

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import float64_cert as fc  # noqa: E402

_KERNEL = HERE / "ns_interval_cert.e8"
_Z8_ROOT = os.environ.get("Z8_REPO_ROOT", str(Path.home() / "zke8"))


def bits(x: float) -> bytes:
    return struct.pack("<d", x)


def _load_kernel():
    # Single admission surface: the production backend bridge (z8.load first,
    # e8_jit image fallback), then the same bit-identity canary it gates on.
    try:
        import ns_cert_backend as ncb

        st = ncb.ensure_loaded()
        return (ncb._KERNEL_OBJ if st["state"] == "admitted" else None), st
    except Exception as exc:  # noqa: BLE001 - typed skip reason
        return None, {"state": "error", "reason": f"{type(exc).__name__}:{exc}"}


_K, _K_STATE = _load_kernel()
_REQUIRE = os.environ.get("Z8_REQUIRE") == "1"

#: Module-level skip under pytest when numpy is absent (same runner class as
#: test_float64_cert.py). Inert under the unittest runner.
pytestmark = pytest.mark.skipif(not _HAVE_NUMPY, reason="numpy unavailable")


def battery_values(seed: int = 20261212, per_scale: int = 2000) -> list[float]:
    vals: list[float] = []
    for e in range(-1074, 1024):
        v = math.ldexp(1.0, e)
        vals += [v, -v]
        if e < 1023:
            vals += [v * (2 - 2 ** -52), -v * (2 - 2 ** -52)]
        vals += [math.nextafter(v, math.inf), math.nextafter(v, -math.inf)]
    vals += [0.0, -0.0, 1.0, -1.0, 5e-324, 1e-323, 2.2250738585072014e-308,
             2.2250738585072011e-308, 1.7976931348623157e308, 1e308,
             1.7976931348623155e-308, 0.1, -0.1]
    rng = np.random.default_rng(seed)
    for scale in (1.0, 1e-300, 1e-30, 1e30, 1e300, 1e100, 1e-100):
        vals += (rng.standard_normal(per_scale) * scale).tolist()
    return vals


class NextafterParity(unittest.TestCase):
    def setUp(self):
        if not _HAVE_NUMPY:
            self.skipTest("numpy unavailable on this runner")
        if _K is None:
            if _REQUIRE:
                self.fail(f"z8 toolchain required but unavailable: {_K_STATE}")
            self.skipTest(f"z8 unavailable: {(_K_STATE or {}).get('reason')}")

    def test_nextup_nextdown_bit_identity(self):
        vals = battery_values(per_scale=1500)
        xs = np.array(vals, dtype=np.float64)
        up = np.empty_like(xs)
        down = np.empty_like(xs)
        self.assertEqual(int(_K.nextup_vec(xs, up, len(xs))), 0)
        self.assertEqual(int(_K.nextdown_vec(xs, down, len(xs))), 0)
        bad = []
        for i, x in enumerate(vals):
            if bits(float(up[i])) != bits(math.nextafter(x, math.inf)) or \
               bits(float(down[i])) != bits(math.nextafter(x, -math.inf)):
                bad.append(x)
        self.assertEqual(bad, [], f"{len(bad)} nextafter mismatches, e.g. {bad[:5]}")


class IntervalOpParity(unittest.TestCase):
    def setUp(self):
        if not _HAVE_NUMPY:
            self.skipTest("numpy unavailable on this runner")
        if _K is None:
            if _REQUIRE:
                self.fail(f"z8 toolchain required but unavailable: {_K_STATE}")
            self.skipTest(f"z8 unavailable: {(_K_STATE or {}).get('reason')}")

    def _pairs(self, seed=7, n=3000):
        rng = np.random.default_rng(seed)
        out = []
        for _ in range(n):
            a_lo, a_hi = sorted(rng.standard_normal(2).tolist())
            b_lo, b_hi = sorted(rng.standard_normal(2).tolist())
            out.append((a_lo, a_hi, b_lo, b_hi))
        # structured classes: zero, straddling, sign corners
        out += [
            (0.0, 0.0, 1.0, 2.0),
            (-1.0, 1.0, 0.0, 0.0),      # straddling denominator (div)
            (-1.0, 1.0, 2.0, 3.0),
            (0.0, 1.0, 0.0, 1.0),
            (-5e-324, 5e-324, 1.0, 1.0),
            (1e308, 1.7e308, 10.0, 20.0),  # overflow products
            (-0.0, 0.0, -0.0, 0.0),
        ]
        return out

    def test_i_add_sub_mul_div_bit_identity(self):
        for a_lo, a_hi, b_lo, b_hi in self._pairs():
            a = fc.Interval(a_lo, a_hi)
            b = fc.Interval(b_lo, b_hi)
            ab = np.array([a_lo, a_hi, b_lo, b_hi], dtype=np.float64)
            for name, oracle in (
                ("i_add_pair", fc.i_add),
                ("i_sub_pair", fc.i_sub),
                ("i_mul_pair", fc.i_mul),
                ("i_div_pair", fc.i_div),
            ):
                ob = np.zeros(4, dtype=np.float64)
                getattr(_K, name)(ab, ob, 4)
                want = oracle(a, b)
                self.assertEqual(
                    bits(float(ob[0])), bits(want.lo),
                    f"{name} lo bits differ at {(a_lo, a_hi, b_lo, b_hi)}",
                )
                self.assertEqual(
                    bits(float(ob[1])), bits(want.hi),
                    f"{name} hi bits differ at {(a_lo, a_hi, b_lo, b_hi)}",
                )

    def test_negative_control_inward_variant_is_caught(self):
        """Planted negative control (SYNTHETIC by law: test-local, not shipped).

        A nearest-rounded variant must FAIL the parity battery — proving this
        suite can see the inward/nearest soundness class, not just pass by
        construction. The variant source is built here as a string, written
        only under a temp path, and never lands in the repo.
        """
        import tempfile

        src = Path(_KERNEL).read_text()
        # Inward/nearest variant: positive nextup returns x unchanged (no
        # widening). Compiles, but every hi endpoint loses its 1-ulp margin.
        old = "    if (x >= min_normal()) {\n      return x + ulp_normal(x);"
        assert old in src, "kernel drifted: negative-control anchor missing"
        inward = src.replace(old, "    if (x >= min_normal()) {\n      return x;", 1)
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "ns_inward_negative.e8"
            p.write_text("// SYNTHETIC negative control (nearest-rounding, unsound);\n"
                         "// test-local only, origin: Z8FLUID-1212 inward-class check.\n"
                         + inward)
            try:
                import z8  # type: ignore

                k2 = z8.load(str(p))
            except Exception as exc:  # noqa: BLE001
                self.skipTest(f"variant did not compile: {exc}")
            a = np.array([1.0, 2.0, 3.0, 4.0], dtype=np.float64)
            ob = np.zeros(4, dtype=np.float64)
            k2.i_add_pair(a, ob, 4)
            want = fc.i_add(fc.Interval(1.0, 2.0), fc.Interval(3.0, 4.0))
            self.assertNotEqual(bits(float(ob[1])), bits(want.hi),
                                "negative control unexpectedly passed parity")


class SeriesParity(unittest.TestCase):
    def setUp(self):
        if not _HAVE_NUMPY:
            self.skipTest("numpy unavailable on this runner")
        if _K is None:
            if _REQUIRE:
                self.fail(f"z8 toolchain required but unavailable: {_K_STATE}")
            self.skipTest(f"z8 unavailable: {(_K_STATE or {}).get('reason')}")

    def test_energy_balance_series_bit_identity(self):
        rng = np.random.default_rng(11)
        n = 5000
        energies = np.empty(n, dtype=np.float64)
        disses = np.empty(n, dtype=np.float64)
        e = 1.0
        for i in range(n):
            e = max(1e-6, e * (1.0 - 1e-4 + 1e-5 * rng.standard_normal()))
            energies[i] = e
            disses[i] = (1.0 - e) * (1.0 + 1e-6 * rng.standard_normal())
        init = float(energies[0])
        iv = np.zeros(2 * n, dtype=np.float64)
        acc = np.zeros(4, dtype=np.float64)
        rc = int(_K.energy_balance_series(energies, disses, iv, acc, n, 2 * n, 4, init))
        self.assertEqual(rc, 0)
        want = fc.certify_energy_balance_series(
            energies.tolist(), disses.tolist(), init, input_radius=0.0
        )
        self.assertEqual(bits(float(acc[0])), bits(want["max_defect_abs_bound"]))
        self.assertEqual(bits(float(acc[1])), bits(want["total_envelope_width"]))
        self.assertEqual(float(acc[2]), 1.0 if want["all_point_values_inside"] else 0.0)
        for row_i, (_e, _d, row_iv) in enumerate(want["rows"][:200]):
            self.assertEqual(bits(float(iv[2 * row_i])), bits(row_iv.lo))
            self.assertEqual(bits(float(iv[2 * row_i + 1])), bits(row_iv.hi))

    def test_cumulative_dissipation_bit_identity(self):
        rng = np.random.default_rng(3)
        n = 4000
        rates = 0.4 + 0.2 * np.sin(np.arange(n) / 97.0)
        rates += 1e-3 * rng.standard_normal(n)
        rates[n // 3] = 0.0          # exact-zero operand: inflate(0, r) = r
        rates[n // 7] = -0.0         # signed-zero operand (oracle takes + side)
        for radius in (0.0, 1e-14):
            ob = np.zeros(4, dtype=np.float64)
            rc = int(_K.cumulative_dissipation(rates.astype(np.float64), ob, n, 4,
                                              1e-3, radius))
            self.assertEqual(rc, 0)
            want = fc.certify_cumulative_dissipation(
                rates.tolist(), 1e-3, input_radius=radius
            )
            self.assertEqual(bits(float(ob[0])), bits(want.lo),
                             f"cumulative_dissipation lo differs at radius={radius}")
            self.assertEqual(bits(float(ob[1])), bits(want.hi),
                             f"cumulative_dissipation hi differs at radius={radius}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
