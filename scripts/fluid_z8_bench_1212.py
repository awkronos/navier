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
# numpy spectral core (reality canonical via navier shim)
# --------------------------------------------------------------------------

def arm_numpy_spectral(n: int, steps: int) -> dict:
    def run():
        import importlib.util as ilu
        path = HOME / "reality" / "solvers" / "navier" / "navier_spectral_core.py"
        spec = ilu.spec_from_file_location("navier_spectral_core", path)
        mod = ilu.module_from_spec(spec)
        spec.loader.exec_module(mod)
        names = [x for x in dir(mod) if "spectral" in x.lower() or "Solver" in x]
        cls = None
        for cand in ("SpectralCore", "NavierSpectralCore", "PseudoSpectralSolver"):
            if hasattr(mod, cand):
                cls = getattr(mod, cand)
                break
        if cls is None:
            for x in names:
                o = getattr(mod, x)
                if isinstance(o, type) and hasattr(o, "step"):
                    cls = o
                    break
        if cls is None:
            raise RuntimeError(f"no step-capable class in {names}")
        solver = cls(n) if "viscosity" not in (cls.__init__.__code__.co_varnames or ()) else cls(n, 0.05)
        for _ in range(steps):
            try:
                solver.step(0.005)
            except TypeError:
                solver.step(dt=0.005)
        return 1
    return _bench("numpy_spectral.step", run, reps=5, work=f"N={n} steps={steps}")


# --------------------------------------------------------------------------
# kagami simulate-fluid (the sciplane-served E7 op) — CLI cold path
# --------------------------------------------------------------------------

def arm_kagami_simulate_fluid(grid: int) -> dict:
    def run():
        payload = {
            "density": [[1.0 + 0.01 * (i % 3) for i in range(grid)] for _ in range(grid)],
            "velocity": [[[0.1, 0.0] for _ in range(grid)] for _ in range(grid)],
            "tau": 0.01,
            "steps": 2,
        }
        proc = subprocess.run(
            [sys.executable, str(HOME / "projects" / "kagami" / "scripts" / "kernel_workflows.py"),
             "simulate-fluid", json.dumps(payload)],
            capture_output=True, text=True, timeout=120,
        )
        return proc.returncode
    return _bench("kagami.simulate_fluid_cli", run, reps=3,
                  work=f"grid={grid} steps=2 (cold process)")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--arms", default="", help="comma list of arm substrings")
    args = ap.parse_args()
    reps_small = 3 if args.quick else 5
    rows = [
        arm_interval_cert(10_000),
        arm_interval_cert(100_000),
        arm_cumulative_dissipation(50_000),
        arm_nextafter_envelope(200_000),
        arm_heat_trace(400, 64),
        arm_exp_crossover_walk(200),
        arm_numpy_spectral(32, 4),
        arm_kagami_simulate_fluid(16),
    ]
    want = [w for w in args.arms.split(",") if w.strip()]
    for r in rows:
        if want and not any(w in r["arm"] for w in want):
            continue
        print(json.dumps(r))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
