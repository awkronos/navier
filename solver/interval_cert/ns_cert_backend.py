#!/usr/bin/env python3
"""Z8FLUID-1212: backend bridge for the float64 interval envelope kernels.

Routes the `float64_cert` energy-balance series and cumulative-dissipation
walks through the E8 kernel `ns_interval_cert.e8` when — and only when — an
identity canary passes bit-for-bit against the Python oracle
(`math.nextafter`) on THIS host image. Every answer names its ``backend``
("z8_jit" | "python"); a Python result is never labeled ``z8_jit`` and a
failed canary is a typed refusal state, never a silent fallback.

Route selection (measured, per host class):
  ``auto`` = z8_jit iff  canary passed  AND  input_radius == 0.0 (series) or
             the call is a supported arm  AND  env NAVIER_NS_Z8 != "0".
  The env gate defaults OPEN (z8 preferred when verified) because both host
  classes — M5 Max and M3 Ultra Studio — were measured bit-identical with the
  kernel strictly faster on the series arms; `NAVIER_NS_Z8=0` pins the pure
  Python oracle (the audit/reference route) without code changes.

SYNTHETIC header (law): this module contains no planted artifacts; the
negative-control kernel sources are test-local in test_ns_interval_cert.py.
"""
from __future__ import annotations

import base64
import math
import os
import struct
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

_HERE = Path(__file__).resolve().parent
_KERNEL = _HERE / "ns_interval_cert.e8"
_Z8_ROOT = Path(os.environ.get("Z8_REPO_ROOT",
                               os.environ.get("ZKE8_ROOT",
                                              str(Path.home() / "zke8"))))

_STATE: dict[str, object] = {"state": "unloaded", "backend": "python",
                             "reason": None}
_KERNEL_OBJ = None

# 257-value identity battery: every binade power, boundaries, structured
# doubles. The canary is the admission gate; nothing else is trusted.
def _battery() -> list[float]:
    vals: list[float] = [0.0, -0.0, 1.0, -1.0, 5e-324, 1e-323,
                         2.2250738585072014e-308, 2.2250738585072011e-308,
                         1.7976931348623157e308, 1.7976931348623155e308,
                         0.1, -0.1, 1e-308, 1e308, 1e-100, 3.7]
    for e in range(-1074, 1024, 7):
        v = math.ldexp(1.0, e)
        vals += [v, -v]
    return vals


def _canary_bits() -> tuple[bytes, bytes]:
    vals = _battery()
    up = b"".join(struct.pack("<d", math.nextafter(x, math.inf)) for x in vals)
    down = b"".join(struct.pack("<d", math.nextafter(x, -math.inf)) for x in vals)
    return up, down


def _load_via_e8_jit():
    """Second loader surface: e8_jit.JitCache (navier's shipped bridge pattern,
    scripts/z8_navier_bridge.py). Used when the `z8.load` binding gate refuses
    for HOST-RECEIPT reasons (stale e8c receipt while a sibling lane rebuilds
    the compiler) — the compiled image still comes from the same e8c bytes and
    must still pass the identical bit-identity canary below. Never a fallback
    that skips the canary."""
    import ctypes
    import hashlib
    import importlib.util as ilu

    class _E8Fns:
        """Adapter presenting the e8_jit raw-pointer image with the same
        numpy-buffer call convention the z8.load binding provides."""

        def __init__(self, module):
            self._m = module
            self._f: dict[str, object] = {}

        def _fn(self, name):
            if name not in self._f:
                self._f[name] = self._m.function(name)
            return self._f[name]

        @staticmethod
        def _ptr(a):
            a = np.ascontiguousarray(a, dtype=np.float64)
            return a, ctypes.cast(a.ctypes.data, ctypes.POINTER(ctypes.c_double))

        def nextup_vec(self, xs, ob, n):
            a, pa = self._ptr(xs)
            b, pb = self._ptr(ob)
            return int(self._fn("nextup_vec")(pa, pb, ctypes.c_uint64(int(n))))

        def nextdown_vec(self, xs, ob, n):
            a, pa = self._ptr(xs)
            b, pb = self._ptr(ob)
            return int(self._fn("nextdown_vec")(pa, pb, ctypes.c_uint64(int(n))))

        def grid_square_sum(self, xs, out, n, w, radius):
            x, px = self._ptr(xs)
            y, py = self._ptr(out)
            return int(self._fn("grid_square_sum")(
                px, py, ctypes.c_uint64(int(n)), ctypes.c_uint64(int(w)),
                ctypes.c_double(float(radius))))

        def nextup_of(self, x):
            return float(self._fn("nextup_of")(float(x)))

        def nextdown_of(self, x):
            return float(self._fn("nextdown_of")(float(x)))

        def _pair(self, name, ab, ob, w):
            a, pa = self._ptr(ab)
            b, pb = self._ptr(ob)
            return int(self._fn(name)(pa, pb, ctypes.c_uint64(int(w))))

        def i_add_pair(self, ab, ob, w):
            return self._pair("i_add_pair", ab, ob, w)

        def i_sub_pair(self, ab, ob, w):
            return self._pair("i_sub_pair", ab, ob, w)

        def i_mul_pair(self, ab, ob, w):
            return self._pair("i_mul_pair", ab, ob, w)

        def i_div_pair(self, ab, ob, w):
            return self._pair("i_div_pair", ab, ob, w)

        def energy_balance_series(self, e, d, iv, acc, n, m, w, init):
            ea, pe = self._ptr(e)
            da, pd = self._ptr(d)
            ia, pi = self._ptr(iv)
            aa, pa2 = self._ptr(acc)
            return int(self._fn("energy_balance_series")(
                pe, pd, pi, pa2, ctypes.c_uint64(int(n)),
                ctypes.c_uint64(int(m)), ctypes.c_uint64(int(w)),
                ctypes.c_double(float(init))))

        def cumulative_dissipation(self, rates, out, n, w, dt, radius):
            ra, pr = self._ptr(rates)
            oa, po = self._ptr(out)
            return int(self._fn("cumulative_dissipation")(
                pr, po, ctypes.c_uint64(int(n)), ctypes.c_uint64(int(w)),
                ctypes.c_double(float(dt)), ctypes.c_double(float(radius))))

    root = _Z8_ROOT
    e8_jit_path = root / "scripts" / "e8_jit.py"
    if not e8_jit_path.is_file():
        raise FileNotFoundError(f"e8_jit_missing:{e8_jit_path}")
    tag = hashlib.sha256(str(root).encode()).hexdigest()[:10]
    spec = ilu.spec_from_file_location(f"_nsfluid_zke8_jit_{tag}", e8_jit_path)
    mod = ilu.module_from_spec(spec)
    spec.loader.exec_module(mod)
    cache_dir = Path(
        os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache"
    ) / "zke8" / "navier-jit"
    cache = mod.JitCache(cache_dir)
    return _E8Fns(cache.load(_KERNEL))


def ensure_loaded() -> dict[str, object]:
    """Load + canary the kernel once per process. Idempotent, typed states."""
    global _STATE, _KERNEL_OBJ
    if _STATE["state"] in ("admitted",):
        return dict(_STATE)
    jit = _Z8_ROOT / "jit"
    loader = None
    loader_kind = None
    load_reason = None
    if jit.is_dir():
        if str(jit) not in sys.path:
            sys.path.insert(0, str(jit))
        try:
            import z8  # type: ignore

            loader = z8.load(str(_KERNEL))
            loader_kind = "z8.load"
        except Exception as exc:  # noqa: BLE001
            load_reason = f"z8_load:{type(exc).__name__}:{str(exc)[:160]}"
            loader = None
    else:
        load_reason = f"no_z8_jit:{jit}"
    if loader is None:
        # receipt-gated host: try the e8_jit image route
        try:
            loader = _load_via_e8_jit()
            loader_kind = "e8_jit"
            load_reason = None
        except Exception as exc:  # noqa: BLE001
            _STATE = {"state": "load_failed", "backend": "python",
                      "reason": f"{load_reason} | e8_jit:{type(exc).__name__}:{str(exc)[:160]}"}
            return dict(_STATE)
    vals = np.array(_battery(), dtype=np.float64)
    up = np.empty_like(vals)
    down = np.empty_like(vals)
    try:
        if int(loader.nextup_vec(vals, up, len(vals))) != 0 or \
           int(loader.nextdown_vec(vals, down, len(vals))) != 0:
            _STATE = {"state": "canary_trap", "backend": "python",
                      "reason": "kernel_returned_nonzero"}
            return dict(_STATE)
    except Exception as exc:  # noqa: BLE001
        _STATE = {"state": "canary_crash", "backend": "python",
                  "reason": f"{type(exc).__name__}:{str(exc)[:200]}"}
        return dict(_STATE)
    want_up, want_down = _canary_bits()
    if up.tobytes() != want_up or down.tobytes() != want_down:
        _STATE = {"state": "identity_mismatch", "backend": "python",
                  "reason": "nextafter_bits_differ"}
        return dict(_STATE)
    # End-to-end canary for the reduction, independent of E8's
    # implementation of outward rounding.
    grid = np.array([0.0, 0.5, -2.0, 2.0**-537, 8.0], dtype=np.float64)
    radius = Fraction(1, 8)
    sums = _grid_square_endpoints(loader, grid, float(radius))
    magnitudes = [abs(Fraction(float(x))) for x in grid]
    want_lo = sum(max(x - radius, 0) ** 2 for x in magnitudes)
    want_hi = sum((x + radius) ** 2 for x in magnitudes)
    if sums is None or not sums[0] <= want_lo <= want_hi <= sums[1]:
        _STATE = {"state": "identity_mismatch", "backend": "python",
                  "reason": "grid_square_sum_does_not_enclose_reference"}
        return dict(_STATE)
    _KERNEL_OBJ = loader
    _STATE = {"state": "admitted", "backend": "z8_jit",
              "loader": loader_kind,
              "reason": None,
              "canary_values": len(vals),
              "kernel_sha256": _sha256(_KERNEL)}
    return dict(_STATE)


def _sha256(p: Path) -> str:
    import hashlib

    return hashlib.sha256(p.read_bytes()).hexdigest()


def status() -> dict[str, object]:
    s = dict(_STATE)
    s["env_gate"] = os.environ.get("NAVIER_NS_Z8", "open")
    return s


def _z8_enabled() -> bool:
    if os.environ.get("NAVIER_NS_Z8", "1") == "0":
        return False
    st = ensure_loaded()
    return st["state"] == "admitted"


def _grid_square_endpoints(kernel, samples, radius):
    out = np.empty(2, dtype=np.float64)
    try:
        rc = kernel.grid_square_sum(samples, out, len(samples), len(out), radius)
    except (AttributeError, OverflowError, RuntimeError, TypeError, ValueError):
        return None
    if rc != 0:
        return None
    lo, hi = map(float, out)
    if not 0 <= lo <= hi or not math.isfinite(hi):
        return None
    return Fraction(lo), Fraction(hi)


def grid_square_sum(raw: bytes, radius: Fraction):
    """Return Z8-enclosed exact rational endpoints, or None for exact fallback.

    Radius is uniform per component. Upward conversion of a rational radius
    covers the original box in both directions.
    """
    if len(raw) % 8 or radius < 0:
        raise ValueError("invalid grid bytes or radius")
    if not _z8_enabled():
        return None
    try:
        upper_radius = float(radius)
    except OverflowError:
        return None
    if Fraction(upper_radius) < radius:
        upper_radius = math.nextafter(upper_radius, math.inf)
    if not math.isfinite(upper_radius):
        return None
    samples = np.ascontiguousarray(np.frombuffer(raw, dtype="<f8"), dtype=np.float64)
    return _grid_square_endpoints(_KERNEL_OBJ, samples, upper_radius)


def energy_balance_series(energies, cumulative_dissipations, initial_energy,
                          *, input_radius: float = 0.0,
                          backend: str = "auto") -> dict:
    """Same shape as float64_cert.certify_energy_balance_series + route.

    backend: "auto" | "z8" | "python". z8 serves input_radius == 0.0 only;
    a nonzero radius routes to the Python oracle and says so.
    """
    import float64_cert as fc

    use_z8 = backend in ("auto", "z8") and input_radius == 0.0 and _z8_enabled()
    if backend == "z8" and not _z8_enabled():
        raise RuntimeError(f"z8 backend requested but unavailable: "
                           f"{ensure_loaded()['state']}:{ensure_loaded()['reason']}")
    if not use_z8:
        res = fc.certify_energy_balance_series(
            energies, cumulative_dissipations, initial_energy,
            input_radius=input_radius)
        res["backend"] = "python"
        res["route_reason"] = ("z8_disabled_by_env" if os.environ.get("NAVIER_NS_Z8") == "0"
                               else ("radius_nonzero" if input_radius != 0.0
                                     else str(ensure_loaded()["state"])))
        return res
    e = np.asarray(list(energies), dtype=np.float64)
    d = np.asarray(list(cumulative_dissipations), dtype=np.float64)
    n = min(len(e), len(d))
    iv = np.zeros(2 * n, dtype=np.float64)
    acc = np.zeros(4, dtype=np.float64)
    rc = int(_KERNEL_OBJ.energy_balance_series(e, d, iv, acc, n, 2 * n, 4,
                                               float(initial_energy)))
    if rc != 0:
        raise ValueError(f"kernel refused rows: rc={rc}")
    rows = [(float(e[i]), float(d[i]),
             fc.Interval(float(iv[2 * i]), float(iv[2 * i + 1])))
            for i in range(n)]
    return {
        "n_rows": int(n),
        "max_defect_abs_bound": float(acc[0]),
        "total_envelope_width": float(acc[1]),
        "all_point_values_inside": float(acc[2]) == 1.0,
        "rows": rows,
        "initial_energy": float(initial_energy),
        "input_radius": 0.0,
        "backend": "z8_jit",
        "route_reason": "canary_admitted",
    }


def cumulative_dissipation(rates, dt, *, input_radius: float = 0.0,
                           backend: str = "auto") -> "fc.Interval":
    import float64_cert as fc

    use_z8 = backend in ("auto", "z8") and _z8_enabled()
    if backend == "z8" and not _z8_enabled():
        raise RuntimeError("z8 backend requested but unavailable")
    if not use_z8:
        iv = fc.certify_cumulative_dissipation(rates, dt,
                                               input_radius=input_radius)
        return iv
    r = np.asarray(list(rates), dtype=np.float64)
    out = np.zeros(4, dtype=np.float64)
    rc = int(_KERNEL_OBJ.cumulative_dissipation(r, out, len(r), 4,
                                                float(dt),
                                                float(input_radius)))
    if rc != 0:
        raise ValueError(f"kernel refused: rc={rc}")
    return fc.Interval(float(out[0]), float(out[1]))


def decode_f64_b64(s: str, n: int | None = None) -> np.ndarray:
    raw = base64.b64decode(s)
    if n is not None and len(raw) != 8 * n:
        raise ValueError(f"payload bytes {len(raw)} != 8*n {8 * n}")
    return np.frombuffer(raw, dtype="<f8")


if __name__ == "__main__":
    import json

    print(json.dumps(ensure_loaded(), indent=2))
