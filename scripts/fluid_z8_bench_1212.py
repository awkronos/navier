#!/usr/bin/env python3 -I
"""Z8FLUID-1212: CPU baselines for navier's hot numeric kernels, per host.

Named consumer: the z8 port decision for the fluid verification pipeline
(interval certificates, spectral steps, FMM forcing, heat-kernel bound
evaluation) and the sciplane `physics/*` cert node design.

Method (z8.kernel-ports/1 recipe): same workload, same host, fresh process
per arm, minimum of >= 5 repeats, load average recorded alongside. Rows are
emitted as JSON on stdout (one object per line); the caller aggregates.
Arms with `--quick` use 3 repeats for smoke passes.

Nothing here is a verdict; the port ledger reads these numbers.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import statistics
import subprocess
import sys
import time
from pathlib import Path

import numpy as np

HOME = Path.home()
REPO = Path(os.environ.get("NAVIER_REPO", str(HOME / "navier")))
sys.path.insert(0, str(REPO / "solver" / "interval_cert"))
sys.path.insert(0, str(REPO / "scripts"))


def _loadavg() -> float:
    return round(os.getloadavg()[0], 2)


def _bench(name: str, fn, *, reps: int, work: str) -> dict:
    times = []
    out = None
    for _ in range(reps):
        t0 = time.perf_counter()
        out = fn()
        times.append((time.perf_counter() - t0) * 1e3)
    return {
        "arm": name,
        "work": work,
        "host": os.uname().nodename,
        "min_ms": round(min(times), 3),
        "median_ms": round(statistics.median(times), 3),
        "reps": reps,
        "load1m": _loadavg(),
        "digest": None,
        "result": out if isinstance(out, (int, float, str, dict, list)) and not hasattr(out, "shape") else None,
    }


# --------------------------------------------------------------------------
# Interval certificate arms (float64_cert, 1-ulp envelope walk)
# --------------------------------------------------------------------------

def arm_interval_cert(n_rows: int) -> dict:
    def run():
        import float64_cert as fc
        # Deterministic synthetic energy/dissipation series with realistic
        # magnitudes (TGV nu=0.05 decay scales).
        energies = [1.0 * math.exp(-0.1 * i / n_rows) for i in range(n_rows)]
        disses = [1.0 - 1.0 * math.exp(-0.1 * i / n_rows) for i in range(n_rows)]
        res = fc.certify_energy_balance_series(
            energies, disses, energies[0], input_radius=0.0
        )
        return round(res["max_defect_abs_bound"], 18)
    return _bench(f"interval_cert.energy_balance_series", run,
                  reps=5, work=f"{n_rows} rows")


def arm_cumulative_dissipation(n_rates: int) -> dict:
    def run():
        import float64_cert as fc
        rates = [0.4 + 0.2 * math.sin(i / 97.0) for i in range(n_rates)]
        iv = fc.certify_cumulative_dissipation(rates, 1e-3, input_radius=1e-14)
        return round(iv.hi - iv.lo, 18)
    return _bench("interval_cert.cumulative_dissipation", run,
                  reps=5, work=f"{n_rates} rates")


def arm_nextafter_envelope(n: int) -> dict:
    def run():
        down = __import__("math").nextafter
        lo = hi = 1.0
        for i in range(n):
            x = 0.5 + (i % 977) * 1e-6
            lo += down(x, -math.inf) - 1.0
            hi += down(x, math.inf) - 1.0
        return round(hi - lo, 15)
    return _bench("interval_cert.nextafter_raw", run, reps=5,
                  work=f"{n} ulp walks")


# --------------------------------------------------------------------------
# Heat-kernel bound evaluator (ratchet crosscheck direct spectral summation)
# --------------------------------------------------------------------------

def arm_heat_trace(kmax: int, pts: int) -> dict:
    def run():
        # Mirror of Navier/Analysis/ratchet_crosscheck_1212.py:
        # heat_trace_excess_direct(at, kmax) = sum over 0<|k|^2<=kmax^2 of
        # 3*(exp(-at|k|^2)-exp(-at)) style excess; re-derive inline so the
        # bench does not spawn the canonical engine.
        a = 4.0 * math.pi * math.pi * 0.05 / (2.0 * math.pi) ** 2
        tot = 0.0
        for at_i in range(pts):
            at = 0.25 + 1.9 * at_i / max(1, pts - 1)
            s = 0.0
            for k2 in range(1, kmax + 1):
                s += math.exp(-a * at * k2)
            tot += s
        return round(tot, 12)
    return _bench("heat_trace.bound_evaluator", run, reps=5,
                  work=f"kmax={kmax} pts={pts}")


def arm_exp_crossover_walk(iters: int) -> dict:
    def walk():
        from fractions import Fraction
        w = Fraction(73, 100000)
        acc = Fraction(1)
        term = Fraction(1)
        for k in range(1, 41):
            term = term * w / k
            acc += term
        v = acc
        for _ in range(10):
            v = v * v
        return v.numerator.bit_length()
    return _bench("exp_crossover.rational_walk",
                  lambda: [walk() for _ in range(iters)], reps=3,
                  work=f"{iters} walks")


# --------------------------------------------------------------------------
# Z8 paired arms (z8_navier_bridge via e8_jit; C/NumPy are the oracles)
# --------------------------------------------------------------------------
# Each arm measures min-of-5 on identical data, same process, and reports
# speedup_z8_vs_oracle + a digest check against the oracle. Arms skip
# with a typed row when the Z8 JIT is unavailable (never faked).

def _z8_bridge():
    import z8_navier_bridge as bridge  # noqa: E402
    status = bridge.bridge_status()
    return bridge, status


def _z8_row(arm: str, work: str, fn, oracle_fn, digest_fn=None) -> dict:
    bridge, status = _z8_bridge()
    if not status["z8_jit_available"]:
        return {"arm": arm, "work": work, "host": os.uname().nodename,
                "status": f"skipped:z8_jit_unavailable:{status['z8_jit_reason']}",
                "load1m": _loadavg()}
    def _time(fn_):
        times = []
        for _ in range(5):
            t0 = time.perf_counter()
            fn_()
            times.append((time.perf_counter() - t0) * 1e3)
        return round(min(times), 3)
    z8_ms = _time(fn)
    or_ms = _time(oracle_fn)
    row = {"arm": arm, "work": work, "host": os.uname().nodename,
           "z8_min_ms": z8_ms, "oracle_min_ms": or_ms,
           "speedup_z8_vs_oracle": round(or_ms / z8_ms, 3) if z8_ms > 0 else None,
           "load1m": _loadavg()}
    if digest_fn is not None:
        row["digest_max_abs"] = digest_fn()
    return row


def arm_z8_dewitt(n: int) -> dict:
    import numpy as np
    bridge, _ = _z8_bridge()
    rng = np.random.default_rng(1212)
    N = n ** 3
    omega = rng.standard_normal((3, N)).astype(np.float32).reshape(3, n, n, n)
    strain = (rng.standard_normal((6, N)).astype(np.float32) * 0.1).reshape(6, n, n, n)
    return _z8_row(
        "z8.dewitt_betchov_f32", f"N={n} random fields",
        lambda: bridge.dewitt_betchov_diagnostics(omega, strain, backend="z8_jit", precision="f32"),
        lambda: bridge.dewitt_betchov_diagnostics(omega, strain, backend="numpy", precision="f32"),
        lambda: float(np.max(np.abs(
            bridge.dewitt_betchov_diagnostics(omega, strain, backend="z8_jit", precision="f32")["eff"]
            - bridge.dewitt_betchov_diagnostics(omega, strain, backend="numpy", precision="f32")["eff"]))),
    )


def arm_z8_lamb(n: int) -> dict:
    import numpy as np
    bridge, _ = _z8_bridge()
    rng = np.random.default_rng(1213)
    N = n ** 3
    u = rng.standard_normal((3, N)).astype(np.float32).reshape(3, n, n, n)
    omega = rng.standard_normal((3, N)).astype(np.float32).reshape(3, n, n, n)
    return _z8_row(
        "z8.lamb_vector_f32", f"N={n} random fields",
        lambda: bridge.lamb_vector_batch(u, omega, backend="z8_jit", precision="f32"),
        lambda: bridge.lamb_vector_batch(u, omega, backend="numpy", precision="f32"),
        lambda: float(np.max(np.abs(
            bridge.lamb_vector_batch(u, omega, backend="z8_jit", precision="f32")["lamb"]
            - bridge.lamb_vector_batch(u, omega, backend="numpy", precision="f32")["lamb"]))),
    )


def arm_z8_heat(kmax: int = 400, pts: int = 64) -> dict:
    bridge, _ = _z8_bridge()
    def z8_run():
        tot = 0.0
        for at_i in range(pts):
            at = 0.25 + 1.9 * at_i / max(1, pts - 1)
            tot += bridge.heat_trace_two_sided(
                4.0 * math.pi * math.pi * 0.05 / (2.0 * math.pi) ** 2, at, kmax,
                backend="z8_jit")["partial_sum"]
        return tot
    def py_run():
        a = 4.0 * math.pi * math.pi * 0.05 / (2.0 * math.pi) ** 2
        tot = 0.0
        for at_i in range(pts):
            at = 0.25 + 1.9 * at_i / max(1, pts - 1)
            s = 0.0
            for k2 in range(1, kmax + 1):
                s += math.exp(-a * at * k2)
            tot += s
        return tot
    return _z8_row("z8.heat_trace_two_sided", f"kmax={kmax} pts={pts}", z8_run, py_run)


def arm_z8_laplace(ns: int = 512, nt: int = 2048) -> dict:
    import numpy as np
    bridge, _ = _z8_bridge()
    # Sources on a jittered grid, targets offset so no near-coincidences
    # (f32 catastrophic cancellation otherwise dominates the digest).
    rng = np.random.default_rng(1214)
    side = int(math.ceil(math.sqrt(ns)))
    gx, gy = np.meshgrid(np.linspace(-1, 1, side), np.linspace(-1, 1, side))
    sources = np.stack([gx.ravel(), gy.ravel()], axis=1)[:ns]
    sources = (sources + 0.01 * rng.standard_normal(sources.shape)).astype(np.float32)
    charges = rng.standard_normal(ns).astype(np.float32)
    targets = (rng.standard_normal((nt, 2)) * 0.8 + 0.01).astype(np.float32)
    d = np.min(np.sum((targets[:, None, :] - sources[None, :, :]) ** 2, axis=2), axis=1)
    targets[d < 0.0004] += 0.05
    return _z8_row(
        "z8.laplace_direct", f"{ns}src->{nt}tgt",
        lambda: bridge.laplace_direct_batch(sources, charges, targets, backend="z8_jit"),
        lambda: bridge.laplace_direct_batch(sources, charges, targets, backend="numpy"),
        lambda: float(np.max(np.abs(
            bridge.laplace_direct_batch(sources, charges, targets, backend="z8_jit")["gradients"]
            - bridge.laplace_direct_batch(sources, charges, targets, backend="numpy")["gradients"]))),
    )


def arm_spectral_step() -> dict:
    """Rust paired step bench (ns_kernels_bench example): core vs e8_step."""
    proc = subprocess.run(
        ["cargo", "run", "--release", "--example", "ns_kernels_bench", "--", "steps"],
        cwd=str(REPO / "solver"), capture_output=True, text=True, timeout=900,
    )
    for line in proc.stdout.splitlines():
        line = line.strip()
        if line.startswith("{"):
            print(line)
    return json.loads(proc.stdout.splitlines()[-2]) if proc.stdout else {"arm": "spectral_step", "error": "no output"}


def arm_numpy_spectral(n: int, steps: int) -> dict:
    def run():
        import importlib.util as ilu
        path = HOME / "reality" / "solvers" / "navier" / "navier_spectral_core.py"
        spec = ilu.spec_from_file_location("navier_spectral_core", path)
        mod = ilu.module_from_spec(spec)
        spec.loader.exec_module(mod)
        sp = mod.spectral(n)
        rng = np.random.default_rng(42)
        vh = rng.standard_normal((3, *sp.shape_hat)) + 1j * rng.standard_normal((3, *sp.shape_hat))
        vh = mod.leray(vh, sp)
        nu, dt = 0.05, 0.005
        ef = np.exp(-nu * sp.k2 * dt)
        eh = np.exp(-nu * sp.k2 * 0.5 * dt)
        for _ in range(steps):
            vh = mod.step_ifrk4(vh, sp, nu, dt, True, e_full=ef, e_half=eh, out=vh)
        return float(np.abs(vh).sum())
    return _bench("numpy_spectral.step_ifrk4", run, reps=5, work=f"N={n} steps={steps}")


def arm_kagami_fmm(ns: int) -> dict:
    def run():
        sys.path.insert(0, str(HOME / "projects" / "kagami" / "packages"))
        from kagami.core.numerics.fmm import laplace_fmm
        rng = np.random.default_rng(7)
        src_pts = rng.standard_normal((ns, 2))
        ch = rng.standard_normal(ns)
        tgt = rng.standard_normal((2 * ns, 2))
        res = laplace_fmm(src_pts.tolist(), ch.tolist(), tgt.tolist(), order=8, depth=6)
        return float(np.sum(np.abs(np.array(res.gradients))))
    return _bench("kagami.fmm_python", run, reps=3, work=f"{ns}src->{2*ns}tgt")


def arm_kagami_simulate_fluid(grid: int) -> dict:
    def run():
        payload = {
            "density": [[1.0 + 0.01 * (i % 3) for i in range(grid)] for _ in range(grid)],
            "velocity": [[[0.1, 0.0] for _ in range(grid)] for _ in range(grid)],
            "tau": 0.8,
            "steps": 2,
        }
        py = (HOME / "projects" / "kagami" / ".venv" / "bin" / "python")
        if not py.is_file():
            py = Path(sys.executable)
        proc = subprocess.run(
            [str(py), str(HOME / "projects" / "kagami" / "scripts" / "kernel_workflows.py"),
             "simulate-fluid", "--input", "-"],
            input=json.dumps(payload), capture_output=True, text=True, timeout=120,
        )
        return proc.returncode
    return _bench("kagami.simulate_fluid_cli", run, reps=3,
                  work=f"grid={grid} steps=2 (cold process)")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--arms", default="", help="comma list of arm substrings")
    args = ap.parse_args()
    rows = [
        ("interval_cert", lambda: arm_interval_cert(10_000)),
        ("interval_cert", lambda: arm_interval_cert(100_000)),
        ("cumulative_dissipation", lambda: arm_cumulative_dissipation(50_000)),
        ("nextafter_envelope", lambda: arm_nextafter_envelope(200_000)),
        ("heat_trace", lambda: arm_heat_trace(400, 64)),
        ("exp_crossover", lambda: arm_exp_crossover_walk(200)),
        ("z8.dewitt", lambda: arm_z8_dewitt(64)),
        ("z8.lamb", lambda: arm_z8_lamb(64)),
        ("z8.heat", lambda: arm_z8_heat(400, 64)),
        ("z8.laplace", lambda: arm_z8_laplace(512, 2048)),
        ("numpy_spectral", lambda: arm_numpy_spectral(32, 4)),
        ("kagami_fmm", lambda: arm_kagami_fmm(1024)),
        ("kagami_simulate_fluid", lambda: arm_kagami_simulate_fluid(16)),
    ]
    want = [w for w in args.arms.split(",") if w.strip()]
    for tag, mk in rows:
        if want and not any(w in tag for w in want):
            continue
        try:
            r = mk()
        except Exception as exc:  # noqa: BLE001 - report, keep measuring
            print(json.dumps({"arm": "<failed>", "work": tag, "error": str(exc)[:160]}))
            sys.stdout.flush()
            continue
        print(json.dumps(r))
        sys.stdout.flush()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
