#!/usr/bin/env python3
"""Real-workload cProfile -> .folded + SVG flame-chart profiler for Navier.

Profiles unmodified (BEFORE) and optimized (AFTER) hot loops across:
  1. experiments/spectral_feedback.py (2D dealiased Galerkin NS, n=36 & n=48)
  2. experiments/curvature_fft.py (3D solver-coupled curvature FFT, numpy & qft)
  3. scripts/z8_navier_bridge.py (DeWitt-Betchov, Lamb, Laplace, heat trace)

Outputs:
  docs/perf/<phase>_python.folded
  docs/perf/<phase>_python.svg
  docs/perf/<phase>_python_timings.json
"""

from __future__ import annotations

import argparse
import contextlib
import cProfile
import html
import importlib
import io
import json
import math
import pstats
import sys
import time
from collections import defaultdict
from pathlib import Path
from typing import Any

import numpy as np

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "scripts"))
sys.path.insert(0, str(REPO / "experiments"))


def _make_3d_fields(n: int = 32):
    rng = np.random.default_rng(42)
    shape = (n, n, n)
    omega = rng.standard_normal((3, *shape)).astype(np.float32)
    strain = rng.standard_normal((6, *shape)).astype(np.float32)
    vel = rng.standard_normal((3, *shape)).astype(np.float32)
    return omega, strain, vel


def _make_laplace_problem(n_src: int = 256, n_tgt: int = 512):
    rng = np.random.default_rng(7)
    side = int(math.ceil(math.sqrt(n_src)))
    gx, gy = np.meshgrid(np.linspace(-1.0, 1.0, side), np.linspace(-1.0, 1.0, side))
    sources = (
        np.stack([gx.ravel(), gy.ravel()], axis=1)[:n_src]
        + 0.01 * rng.standard_normal((n_src, 2))
    ).astype(np.float32)
    charges = rng.standard_normal(n_src).astype(np.float32)
    targets = (rng.standard_normal((n_tgt, 2)) * 0.8 + 0.01).astype(np.float32)
    d = np.min(np.sum((targets[:, None, :] - sources[None, :, :]) ** 2, axis=2), axis=1)
    targets[d < 0.0004] += 0.05
    return sources, charges, targets


def _workload_spectral_feedback() -> dict[str, Any]:
    sf: Any = importlib.import_module("spectral_feedback")

    buf36 = io.StringIO()
    t0 = time.perf_counter()
    with contextlib.redirect_stdout(buf36):
        sf.run(n=36, dt=0.005, final_time=3.0)
    t1 = time.perf_counter()
    buf48 = io.StringIO()
    with contextlib.redirect_stdout(buf48):
        sf.run(n=48, dt=0.0025, final_time=3.0)
    t2 = time.perf_counter()
    return {
        "n36_ms": round((t1 - t0) * 1e3, 3),
        "n48_ms": round((t2 - t1) * 1e3, 3),
        "total_ms": round((t2 - t0) * 1e3, 3),
        "r36_stdout": buf36.getvalue().strip(),
        "r48_stdout": buf48.getvalue().strip(),
    }


def _workload_curvature_fft() -> dict[str, Any]:
    cf: Any = importlib.import_module("curvature_fft")

    buf = io.StringIO()
    t0 = time.perf_counter()
    with contextlib.redirect_stdout(buf):
        cf.controls()
    t1 = time.perf_counter()
    with contextlib.redirect_stdout(buf):
        cf.support_controls()
    t2 = time.perf_counter()

    # Solver-coupled 3D Taylor-Green field (n=24, cutoff=7) for both FFT and QFT paths
    ns: Any = importlib.import_module("navier_spectral_core")

    n = 24
    cutoff = (n - 1) // 3
    sp = ns.spectral(n)
    start = ns.leray(ns.forward(ns.taylor_green_field(n)), sp) * sp.dealias
    state = ns.evolve(start, sp, 0.1, 0.005, 50, True)
    modes = cf.solver_modes(state, cutoff)
    derivative = cf.solver_modes(-ns.nonlinear_hat(state, sp, True) - 0.1 * sp.k2 * state, cutoff)

    t3 = time.perf_counter()
    _, info_np = cf.curvature(modes, 0.1, derivative=derivative, simulate_qft=False)
    t4 = time.perf_counter()
    _, info_qft = cf.curvature(modes, 0.1, derivative=derivative, simulate_qft=True)
    t5 = time.perf_counter()

    return {
        "controls_ms": round((t1 - t0) * 1e3, 3),
        "support_controls_ms": round((t2 - t1) * 1e3, 3),
        "solver_modes_ms": round((t3 - t2) * 1e3, 3),
        "curvature_numpy_n24_ms": round((t4 - t3) * 1e3, 3),
        "curvature_qft_n24_ms": round((t5 - t4) * 1e3, 3),
        "total_ms": round((t5 - t0) * 1e3, 3),
        "checks": {
            "np_stretch": float(info_np["projection"]["stretch"]),
            "qft_stretch": float(info_qft["projection"]["stretch"]),
            "np_rms": float(info_np["rms"]),
            "qft_rms": float(info_qft["rms"]),
            "mom_np_rms": float(info_np["projection"]["momentum"]["rms"]),
            "mom_qft_rms": float(info_qft["projection"]["momentum"]["rms"]),
        },
    }


def _workload_z8_bridge() -> dict[str, Any]:
    bridge: Any = importlib.import_module("z8_navier_bridge")

    omega, strain, vel = _make_3d_fields(32)
    omega64, strain64 = omega.astype(np.float64), strain.astype(np.float64)
    sources, charges, targets = _make_laplace_problem(256, 512)
    # Warmup JIT / C caches once so timings measure hot execution.
    bridge.dewitt_betchov_diagnostics(
        omega, strain, precision="f32", backend="z8_jit", return_fields=False
    )
    bridge.dewitt_betchov_diagnostics(
        omega64, strain64, precision="f64", backend="c_kernel", return_fields=False
    )
    bridge.lamb_vector_batch(vel, omega, precision="f32", backend="z8_jit")
    bridge.laplace_direct_batch(sources, charges, targets, backend="z8_jit")
    bridge.heat_trace_two_sided(0.05, 0.5, 2000, backend="z8_jit")

    t0 = time.perf_counter()
    db_z8: dict[str, Any] = {}
    for _ in range(40):
        db_z8 = bridge.dewitt_betchov_diagnostics(
            omega, strain, precision="f32", backend="z8_jit", return_fields=False
        )
    t1 = time.perf_counter()
    db_c: dict[str, Any] = {}
    for _ in range(20):
        db_c = bridge.dewitt_betchov_diagnostics(
            omega64, strain64, precision="f64", backend="c_kernel", return_fields=False
        )
    t2 = time.perf_counter()
    lamb_z8: dict[str, Any] = {}
    for _ in range(40):
        lamb_z8 = bridge.lamb_vector_batch(vel, omega, precision="f32", backend="z8_jit")
    t3 = time.perf_counter()
    lap_z8: dict[str, Any] = {}
    for _ in range(20):
        lap_z8 = bridge.laplace_direct_batch(sources, charges, targets, backend="z8_jit")
    t4 = time.perf_counter()
    ht_z8: dict[str, Any] = {}
    for _ in range(200):
        ht_z8 = bridge.heat_trace_two_sided(0.05, 0.5, 2000, backend="z8_jit")
    t5 = time.perf_counter()

    return {
        "dewitt_z8_40x_ms": round((t1 - t0) * 1e3, 3),
        "dewitt_c_20x_ms": round((t2 - t1) * 1e3, 3),
        "lamb_z8_40x_ms": round((t3 - t2) * 1e3, 3),
        "laplace_z8_20x_ms": round((t4 - t3) * 1e3, 3),
        "heat_trace_z8_200x_ms": round((t5 - t4) * 1e3, 3),
        "total_ms": round((t5 - t0) * 1e3, 3),
        "checks": {
            "dewitt_z8_max_eff": float(db_z8["max_stretching_efficiency"]),
            "dewitt_c_max_eff": float(db_c["max_stretching_efficiency"]),
            "dewitt_z8_mean_stretch": float(db_z8["mean_stretch"]),
            "lamb_z8_l2": float(np.linalg.norm(lamb_z8["lamb"])),
            "laplace_z8_norm": float(np.linalg.norm(lap_z8["gradients"])),
            "heat_trace_z8_sum": float(ht_z8["partial_sum"]),
        },
    }


def _short_func(key: tuple[str, int, str]) -> str:
    filename, lineno, funcname = key
    if filename == "~":
        return funcname.strip("<>").replace(";", "_")
    p = Path(filename)
    try:
        rel = p.relative_to(REPO)
        mod = str(rel)
    except ValueError:
        mod = p.name
    return f"{mod}:{lineno}:{funcname}".replace(";", "_")


def _cprofile_to_folded(prof: cProfile.Profile) -> list[tuple[str, int]]:
    """Build folded call stacks weighted by self time (microseconds) from cProfile."""
    stats = pstats.Stats(prof)
    stats.calc_callees()
    raw = stats.stats  # func -> (cc, nc, tt, ct, callers)

    # Identify roots (callers empty or top workload drivers)
    roots = [f for f, v in raw.items() if not v[4]]
    if not roots:
        roots = sorted(raw.keys(), key=lambda k: raw[k][3], reverse=True)[:5]

    folded: dict[str, float] = defaultdict(float)

    def dfs(func, path: list[str], share: float, seen: set):
        if func not in raw or share <= 1e-6 or len(path) >= 18:
            return
        cc, nc, tt, ct, _ = raw[func]
        if ct * share < 1e-5:
            return
        label = _short_func(func)
        new_path = path + [label]
        self_us = tt * share * 1e6
        if self_us >= 1.0:
            folded[";".join(new_path)] += self_us
        callees = stats.all_callees.get(func, {})
        if not callees or func in seen:
            return
        next_seen = seen | {func}
        for callee, cinfo in callees.items():
            edge_ct = cinfo[3]
            if edge_ct <= 0.0:
                continue
            callee_total_ct = raw[callee][3] if callee in raw else 0.0
            if callee_total_ct <= 0.0:
                continue
            child_share = share * (edge_ct / callee_total_ct)
            if child_share * callee_total_ct < 1e-5:
                continue
            dfs(callee, new_path, min(child_share, 1.0), next_seen)

    for r in roots:
        dfs(r, [], 1.0, set())

    # If graph traversal missed any self time due to recursion/C frames, add flat residual.
    accounted_us = sum(folded.values())
    total_us = sum(v[2] for v in raw.values()) * 1e6
    if accounted_us < 0.5 * total_us:
        folded.clear()
        for f, (_, _, tt, _, callers) in raw.items():
            us = tt * 1e6
            if us < 1.0:
                continue
            if callers:
                top_caller = max(callers.items(), key=lambda kv: kv[1][3])[0]
                stack = f"{_short_func(top_caller)};{_short_func(f)}"
            else:
                stack = _short_func(f)
            folded[stack] += us

    rows = [(stack, int(round(us))) for stack, us in folded.items() if us >= 1.0]
    rows.sort(key=lambda kv: kv[0])
    return rows


def _render_flame_svg(
    folded_rows: list[tuple[str, int]], title: str, out_svg: Path
) -> None:
    """Render a standalone interactive SVG flame chart from folded stack rows."""
    width = 1280
    bar_h = 18
    pad_top = 48
    pad_bottom = 28
    pad_x = 12
    usable_w = width - 2 * pad_x

    total = sum(v for _, v in folded_rows)
    if total <= 0:
        total = 1

    # Build prefix tree
    class Node:
        __slots__ = ("name", "total", "children")

        def __init__(self, name: str):
            self.name = name
            self.total = 0
            self.children: dict[str, Node] = {}

    root = Node("all")
    for stack, val in folded_rows:
        root.total += val
        cur = root
        for frame in stack.split(";"):
            nxt = cur.children.get(frame)
            if nxt is None:
                nxt = Node(frame)
                cur.children[frame] = nxt
            nxt.total += val
            cur = nxt

    rects: list[tuple[int, float, float, str, int]] = []
    max_depth = 0

    def layout(node: Node, depth: int, x0: float):
        nonlocal max_depth
        if depth > max_depth:
            max_depth = depth
        w = (node.total / total) * usable_w
        if w >= 0.6:
            rects.append((depth, x0, w, node.name, node.total))
        cx = x0
        for name in sorted(node.children.keys()):
            child = node.children[name]
            layout(child, depth + 1, cx)
            cx += (child.total / total) * usable_w

    layout(root, 0, pad_x)
    height = pad_top + (max_depth + 1) * (bar_h + 1) + pad_bottom

    def color_for(name: str) -> str:
        # Deterministic warm flame / spectral palette based on module type
        h = sum((i + 1) * ord(ch) for i, ch in enumerate(name)) % 100
        if "z8_navier" in name or "e8" in name:
            r, g, b = 225 + (h % 25), 115 + (h % 55), 45 + (h % 30)
        elif "fft" in name or "pocketfft" in name:
            r, g, b = 240 + (h % 15), 160 + (h % 55), 55 + (h % 35)
        elif "spectral_feedback" in name or "curvature_fft" in name:
            r, g, b = 210 + (h % 35), 90 + (h % 45), 55 + (h % 35)
        else:
            r, g, b = 220 + (h % 30), 140 + (h % 60), 75 + (h % 40)
        return f"rgb({r},{g},{b})"

    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
        f'viewBox="0 0 {width} {height}">',
        "<style>"
        "text { font-family: ui-monospace, SFMono-Regular, Menlo, monospace; fill: #14171f; }"
        ".title { font-size: 16px; font-weight: 700; }"
        ".sub { font-size: 11px; fill: #4a5568; }"
        ".lbl { font-size: 11px; pointer-events: none; }"
        "rect.f { stroke: #ffffff; stroke-width: 0.6; rx: 2; }"
        "rect.f:hover { stroke: #111827; stroke-width: 1.2; }"
        "</style>",
        f'<rect width="{width}" height="{height}" fill="#f8fafc"/>',
        f'<text class="title" x="{width / 2:.1f}" y="22" text-anchor="middle">'
        f"{html.escape(title)}</text>",
        f'<text class="sub" x="{width / 2:.1f}" y="38" text-anchor="middle">'
        f"Total profiled self time: {total / 1e3:.2f} ms ({len(folded_rows)} stacks)</text>",
    ]

    base_y = height - pad_bottom - bar_h
    for depth, x0, w, name, val in rects:
        y = base_y - depth * (bar_h + 1)
        pct = 100.0 * val / total
        tip = f"{name} ({val / 1e3:.2f} ms, {pct:.2f}%)"
        fill = color_for(name)
        lines.append(
            f'<g><title>{html.escape(tip)}</title>'
            f'<rect class="f" x="{x0:.2f}" y="{y:.1f}" width="{w:.2f}" height="{bar_h}" '
            f'fill="{fill}"/>'
        )
        max_chars = int((w - 6) / 6.7)
        if max_chars >= 4:
            short = name if len(name) <= max_chars else name[: max_chars - 2] + ".."
            lines.append(
                f'<text class="lbl" x="{x0 + 3:.2f}" y="{y + 13:.1f}">'
                f"{html.escape(short)}</text>"
            )
        lines.append("</g>")

    lines.append("</svg>\n")
    out_svg.write_text("\n".join(lines), encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--phase", choices=("before", "after"), required=True)
    args = parser.parse_args()

    out_dir = REPO / "docs" / "perf"
    out_dir.mkdir(parents=True, exist_ok=True)

    # Pre-warm JIT/C once outside profiler so cProfile captures steady-state hot loops.
    bridge: Any = importlib.import_module("z8_navier_bridge")

    status = bridge.bridge_status()

    prof = cProfile.Profile()
    prof.enable()
    t0 = time.perf_counter()
    res_sf = _workload_spectral_feedback()
    res_cf = _workload_curvature_fft()
    res_z8 = _workload_z8_bridge()
    total_wall_ms = round((time.perf_counter() - t0) * 1e3, 3)
    prof.disable()

    folded_rows = _cprofile_to_folded(prof)
    folded_path = out_dir / f"{args.phase}_python.folded"
    folded_path.write_text(
        "\n".join(f"{stack} {us}" for stack, us in folded_rows) + "\n",
        encoding="utf-8",
    )

    svg_path = out_dir / f"{args.phase}_python.svg"
    _render_flame_svg(
        folded_rows,
        f"Navier Python/Z8 Flame Chart ({args.phase.upper()}) — Wall {total_wall_ms:.1f} ms",
        svg_path,
    )

    timings = {
        "phase": args.phase,
        "bridge_status": status,
        "total_wall_ms": total_wall_ms,
        "spectral_feedback": res_sf,
        "curvature_fft": res_cf,
        "z8_navier_bridge": res_z8,
        "folded_stacks": len(folded_rows),
        "top_10_self": [
            {"stack": s, "us": us}
            for s, us in sorted(folded_rows, key=lambda kv: kv[1], reverse=True)[:10]
        ],
    }
    timings_path = out_dir / f"{args.phase}_python_timings.json"
    timings_path.write_text(json.dumps(timings, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in timings.items() if k != "bridge_status"}, indent=2))


if __name__ == "__main__":
    main()
