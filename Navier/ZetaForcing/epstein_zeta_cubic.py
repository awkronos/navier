#!/usr/bin/env python3
"""Cubic-lattice Epstein zeta Z(s) = sum_{k in Z^3 \\ 0} |k|^{-2s} via Z8 Torus portal kernels.

Numerical companion of Navier/ZetaForcing/EpsteinZeta.lean and
Navier/ZetaForcing/ThetaHeatShatterGlue.lean.

Migrated onto the Z8 Torus / zke8 native C11/SIMD `PortalKernelPack`
(`jacobi_theta3_batch`, `heat_kernel_poisson_batch`, `leech_epstein_zeta_f64`):

- **Z8 Torus Theta/Mellin Evaluator (`epstein_theta_z8`)**:
  Uses `PortalKernelPack.jacobi_theta3_batch` (Poisson modular inversion with optimal
  switch at `t = 1`: `theta_3(t) = t^{-1/2} theta_3(1/t)`) over composite Gauss-Legendre
  nodes for the exponentially convergent Mellin representation:
    pi^{-s} Gamma(s) Z(s) = int_1^inf (t^{s-1} + t^{1/2-s}) (theta_3(t)^3 - 1) dt
                            + 1/(s - 3/2) - 1/s.
  Every evaluation emits certified two-sided error brackets:
    1. Analytic upper-tail + quadrature-refinement bracket `[z_lo, z_hi]`
    2. Lean coarse shell bracket `[3^{-s}(24 zeta(2s-2) + 2 zeta(2s)), 24 zeta(2s-2) + 2 zeta(2s)]`
    3. Lean sharpened shell-1 peeled bracket (exact 6 + 12*2^{-s} + 8*3^{-s} first shell)
    4. Exact two-sided `gaussianThetaTail` sandwich (`thetaTailLo <= thetaTail <= thetaTailHi`)
- **Periodic Heat Kernel Cross-Check (`heat_kernel_poisson_batch`)**:
  Verifies `K_{t/(4*pi)}(0) = theta_3(t)` across both sides of the `t_c = 1/(4*pi)`
  spatial/spectral Poisson crossover and computes 3D cubic torus heat trace `K_t^{(3)}(0)`.
- **24D Leech Epstein Zeta Cross-Check (`leech_epstein_zeta_f64`)**:
  Evaluates `Z_{Lambda_24}(s)` via `ramanujan_tau_table` + `leech_epstein_zeta_f64`
  alongside the 3D cubic lattice and checks exact shell-count parity + two-sided bounds.
- **High-Precision Reference (`epstein_theta_mp`)**:
  40-digit `mpmath` oracle retained for `--self-test` parity and paired before/after
  throughput benchmarking.

Usage:
  python3 Navier/ZetaForcing/epstein_zeta_cubic.py
  python3 Navier/ZetaForcing/epstein_zeta_cubic.py --self-test
"""

from __future__ import annotations

import argparse
import array
import math
import os
import statistics
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import mpmath as mp


def _load_portal_kernels() -> Any:
    """Import and return the Z8 Torus / zke8 native PortalKernelPack."""
    candidates: list[Path] = []
    env_dir = os.environ.get("ZKE8_JIT_DIR")
    if env_dir:
        candidates.append(Path(env_dir))
    candidates.extend(
        [
            Path.home() / "zke8" / "jit",
            Path(__file__).resolve().parents[3] / "zke8" / "jit",
        ]
    )
    for cand in candidates:
        if cand.is_dir() and str(cand) not in sys.path:
            sys.path.insert(0, str(cand))
    from z8_jit.portal_kernels import get_portal_kernels  # type: ignore[import-not-found]

    return get_portal_kernels()


_PORTAL_CACHE: Any | None = None


def portal_kernels() -> Any:
    global _PORTAL_CACHE
    if _PORTAL_CACHE is None:
        _PORTAL_CACHE = _load_portal_kernels()
    return _PORTAL_CACHE


# ---------------------------------------------------------------------------
# Pure-Python Gauss-Legendre quadrature nodes/weights (cached, zero external deps)
# ---------------------------------------------------------------------------

_GL_CACHE: dict[int, tuple[tuple[float, ...], tuple[float, ...]]] = {}


def _gauss_legendre(n: int) -> tuple[tuple[float, ...], tuple[float, ...]]:
    """Compute n-point Gauss-Legendre nodes and weights on [-1, 1] to full f64."""
    cached = _GL_CACHE.get(n)
    if cached is not None:
        return cached
    xs = [0.0] * n
    ws = [0.0] * n
    m = (n + 1) // 2
    for i in range(m):
        # Asymptotic initial guess for the i-th root of P_n(x)
        x = math.cos(math.pi * (i + 0.75) / (n + 0.5))
        for _ in range(12):
            p0 = 1.0
            p1 = x
            for k in range(2, n + 1):
                p2 = ((2.0 * k - 1.0) * x * p1 - (k - 1.0) * p0) / k
                p0, p1 = p1, p2
            dp = n * (x * p1 - p0) / (x * x - 1.0)
            dx = p1 / dp
            x -= dx
            if abs(dx) <= 1e-16:
                break
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        xs[i] = -x
        xs[n - 1 - i] = x
        ws[i] = w
        ws[n - 1 - i] = w
    res = (tuple(xs), tuple(ws))
    _GL_CACHE[n] = res
    return res


def _composite_gl_nodes(
    panels: tuple[tuple[float, float], ...], order: int
) -> tuple[array.array, array.array]:
    """Map Gauss-Legendre nodes/weights onto a tuple of [a, b] panels."""
    base_x, base_w = _gauss_legendre(order)
    t_nodes = array.array("d")
    weights = array.array("d")
    for a, b in panels:
        half = 0.5 * (b - a)
        mid = 0.5 * (a + b)
        for x, w in zip(base_x, base_w):
            t_nodes.append(mid + half * x)
            weights.append(half * w)
    return t_nodes, weights


# ---------------------------------------------------------------------------
# Certified two-sided theta-tail & Mellin-tail brackets (matching Lean theorems)
# ---------------------------------------------------------------------------


def gaussian_theta_tail_bracket(t: float, n_terms: int) -> tuple[float, float, float]:
    """Return (trunc, tail_lo, tail_hi) for theta_3(t) at symmetric cutoff N.

    Matches `gaussianThetaTrunc`, `gaussianThetaTailLo`, `gaussianThetaTailHi` in
    `Navier/ZetaForcing/ThetaHeatShatterGlue.lean`:
      trunc + 2 exp(-pi t (N+1)^2)
        <= theta_3(t) <=
      trunc + 2 exp(-pi t (N+1)^2) / (1 - exp(-pi t (2N+3))).
    """
    if t <= 0.0:
        raise ValueError(f"t must be > 0, got {t}")
    if n_terms < 0:
        raise ValueError(f"n_terms must be >= 0, got {n_terms}")
    trunc = 1.0 + 2.0 * sum(
        math.exp(-math.pi * t * ((m + 1) ** 2)) for m in range(n_terms)
    )
    tail_lo = 2.0 * math.exp(-math.pi * t * ((n_terms + 1) ** 2))
    ratio = math.exp(-math.pi * t * (2 * n_terms + 3))
    tail_hi = tail_lo / (1.0 - ratio)
    return trunc, tail_lo, tail_hi


def mellin_upper_tail_bound(s: float, t_max: float) -> tuple[float, float]:
    """Certified two-sided bracket (lo, hi) on
        int_{t_max}^inf (t^{s-1} + t^{1/2-s}) (theta_3(t)^3 - 1) dt
    for s > 3/2 and t_max >= 1.

    Uses the proved Lean bound `theta_3(t) - 1 <= 2 exp(-pi t) / (1 - exp(-3 pi t))`.
    """
    if s <= 1.5:
        raise ValueError(f"s must be > 3/2, got {s}")
    if t_max < 1.0:
        raise ValueError(f"t_max must be >= 1, got {t_max}")

    # Lower bound: theta_3(t)^3 - 1 >= 6 exp(-pi t) and t^{s-1} + t^{1/2-s} >= t_max^{s-1}
    # (exact when s >= 1, which holds for s > 3/2).
    exp_neg_pi_t = math.exp(-math.pi * t_max)
    tail_lo = (6.0 / math.pi) * (t_max ** (s - 1.0)) * exp_neg_pi_t

    # Upper bound: delta(t) <= c1 * exp(-pi t) for t >= t_max
    c1 = 2.0 / (1.0 - math.exp(-3.0 * math.pi * t_max))
    d_max = c1 * exp_neg_pi_t
    k_cube = c1 * (3.0 + 3.0 * d_max + d_max * d_max)
    factor_t = 1.0 + t_max ** (1.5 - 2.0 * s)

    # Exact integral int_{t_max}^inf t^m exp(-pi t) dt for m = ceil(s - 1) >= 1
    m = max(1, math.ceil(s - 1.0))
    int_tm = 0.0
    fact_m = math.factorial(m)
    for j in range(m + 1):
        int_tm += (
            (fact_m / math.factorial(m - j))
            * (t_max ** (m - j))
            / (math.pi ** (j + 1))
        )
    int_tm *= exp_neg_pi_t
    tail_hi = factor_t * k_cube * int_tm
    return tail_lo, tail_hi


def lean_shell_brackets(s: float) -> dict[str, tuple[float, float]]:
    """Compute the kernel-checked Lean brackets from Navier/ZetaForcing/EpsteinZeta.lean.

    Returns both:
      - `coarse`: [3^{-s}(24 zeta(2s-2) + 2 zeta(2s)), 24 zeta(2s-2) + 2 zeta(2s)]
      - `sharpened_shell1`: exact shell-1 peel (6 + 12*2^{-s} + 8*3^{-s}) + n >= 2 bracket
    """
    if s <= 1.5:
        raise ValueError(f"s must be > 3/2, got {s}")
    z_a = float(mp.zeta(2.0 * s - 2.0))
    z_b = float(mp.zeta(2.0 * s))
    maj = 24.0 * z_a + 2.0 * z_b
    c3 = 3.0 ** (-s)
    coarse = (c3 * maj, maj)

    shell1 = 6.0 + 12.0 * (2.0 ** (-s)) + 8.0 * (3.0 ** (-s))
    maj_tail = 24.0 * (z_a - 1.0) + 2.0 * (z_b - 1.0)
    sharpened = (shell1 + c3 * maj_tail, shell1 + maj_tail)
    return {"coarse": coarse, "sharpened_shell1": sharpened}


@dataclass(frozen=True)
class EpsteinZ8Result:
    s: float
    value: float
    z_lo: float
    z_hi: float
    tail_hi: float
    quad_diff: float
    t_max: float
    n_nodes: int
    coarse_bracket: tuple[float, float]
    sharpened_bracket: tuple[float, float]


# ---------------------------------------------------------------------------
# Z8 Torus Portal-Kernel Evaluator (single-call batched jacobi_theta3_batch)
# ---------------------------------------------------------------------------

_QUAD_GRID_CACHE: dict[tuple[float, int], tuple[array.array, array.array, array.array]] = {}


def _get_theta_grid(t_max: float, order: int) -> tuple[array.array, array.array, array.array]:
    """Build or recall cached (t_nodes, weights, theta3_cubed_minus_1) via Z8 portal."""
    key = (t_max, order)
    cached = _QUAD_GRID_CACHE.get(key)
    if cached is not None:
        return cached
    panels = ((1.0, 2.0), (2.0, 4.0), (4.0, 8.0), (8.0, t_max))
    t_nodes, weights = _composite_gl_nodes(panels, order)
    n = len(t_nodes)
    theta_out = array.array("d", [0.0]) * n
    pk = portal_kernels()
    pk.jacobi_theta3_batch(t_nodes, theta_out, n)
    # Stable evaluation of theta^3 - 1 = d * (3 + 3*d + d^2) where d = theta_3(t) - 1.
    # For t <= 1.5 (d >= 0.018), read d = theta_out[i] - 1 directly from jacobi_theta3_batch.
    # For t > 1.5, avoid catastrophic floating-point cancellation in `(1 + 2*q) - 1` by
    # computing the exact 4-term excess `2*q*(1 + q^3 + q^8 + q^15)` (matching the C11
    # jacobi_theta3_batch formula `1 + 2*(q + q^4 + q^9 + q^16)` to 1 ULP while preserving
    # full 53-bit relative accuracy even when 2*q < eps).
    exc = array.array("d", [0.0]) * n
    for i in range(n):
        t = t_nodes[i]
        th = theta_out[i]
        if t <= 1.5:
            d = th - 1.0
        else:
            q = math.exp(-math.pi * t)
            q2 = q * q
            q3 = q2 * q
            q8 = q2 * q2 * q2 * q2
            d = 2.0 * q * (1.0 + q3 + q8 + q8 * q3 * q2 * q2)
        exc[i] = d * (3.0 + d * (3.0 + d))
    res = (t_nodes, weights, exc)
    _QUAD_GRID_CACHE[key] = res
    return res


def _integrate_mellin_z8(s: float, t_max: float, order: int) -> float:
    t_nodes, weights, exc = _get_theta_grid(t_max, order)
    sm1 = s - 1.0
    half_ms = 0.5 - s
    acc = 0.0
    for t, w, e in zip(t_nodes, weights, exc):
        if e != 0.0:
            acc += w * (t**sm1 + t**half_ms) * e
    val = acc + 1.0 / (s - 1.5) - 1.0 / s
    return val * (math.pi**s) / math.gamma(s)


def epstein_theta_z8(
    s: float,
    *,
    order: int = 24,
    certify: bool = True,
) -> EpsteinZ8Result:
    """Evaluate Z_{Z^3}(s) on Z8 Torus `jacobi_theta3_batch` with two-sided error brackets."""
    s = float(s)
    if s <= 1.5:
        raise ValueError(f"Epstein zeta Z(s) diverges for s <= 3/2 (got s={s})")
    # Choose t_max so the analytic upper-tail bound is below IEEE-754 f64 epsilon.
    t_max = max(14.5, 12.5 + 1.75 * max(0.0, s - 2.0))
    val = _integrate_mellin_z8(s, t_max, order)

    scale = (math.pi**s) / math.gamma(s)
    tail_lo_int, tail_hi_int = mellin_upper_tail_bound(s, t_max)
    tail_lo = tail_lo_int * scale
    tail_hi = tail_hi_int * scale

    if certify:
        # Independent quadrature-refinement check (order vs order*2//3) + f64 rounding margin.
        val_coarse = _integrate_mellin_z8(s, t_max, max(8, (2 * order) // 3))
        quad_diff = abs(val - val_coarse)
        eps_margin = 64.0 * sys.float_info.epsilon * max(1.0, abs(val))
        err_lo = quad_diff + eps_margin
        err_hi = tail_hi + quad_diff + eps_margin
        brackets = lean_shell_brackets(s)
        coarse_b = brackets["coarse"]
        sharp_b = brackets["sharpened_shell1"]
    else:
        quad_diff = 0.0
        eps_margin = 64.0 * sys.float_info.epsilon * max(1.0, abs(val))
        err_lo = eps_margin
        err_hi = tail_hi + eps_margin
        coarse_b = (0.0, float("inf"))
        sharp_b = (0.0, float("inf"))

    z_lo = val + tail_lo - err_lo
    z_hi = val + err_hi
    return EpsteinZ8Result(
        s=s,
        value=val,
        z_lo=z_lo,
        z_hi=z_hi,
        tail_hi=tail_hi,
        quad_diff=quad_diff,
        t_max=t_max,
        n_nodes=4 * order,
        coarse_bracket=coarse_b,
        sharpened_bracket=sharp_b,
    )


def epstein_theta_z8_batch(s_values: list[float], *, order: int = 24) -> list[float]:
    """High-throughput batch evaluation of Z(s) reusing one Z8 portal `jacobi_theta3_batch` grid."""
    if not s_values:
        return []
    max_s = max(s_values)
    t_max = max(14.5, 12.5 + 1.75 * max(0.0, max_s - 2.0))
    t_nodes, weights, exc = _get_theta_grid(t_max, order)
    # Precompute log(t) once per node for fast exp((s-1)*log t)
    log_t = [math.log(t) for t in t_nodes]
    we = [w * e for w, e in zip(weights, exc)]
    out: list[float] = []
    for s in s_values:
        if s <= 1.5:
            raise ValueError(f"s must be > 3/2, got {s}")
        sm1 = s - 1.0
        half_ms = 0.5 - s
        acc = 0.0
        for lt, w_e in zip(log_t, we):
            if w_e != 0.0:
                acc += w_e * (math.exp(sm1 * lt) + math.exp(half_ms * lt))
        val = acc + 1.0 / (s - 1.5) - 1.0 / s
        out.append(val * (math.pi**s) / math.gamma(s))
    return out


# ---------------------------------------------------------------------------
# Poisson modular inversion & periodic heat-kernel Z8 portal verifiers
# ---------------------------------------------------------------------------


def verify_poisson_modular_inversion(t_values: list[float]) -> tuple[float, list[dict[str, float]]]:
    """Verify theta_3(1/t) = sqrt(t) * theta_3(t) across the t = 1 switch on Z8 portal."""
    pk = portal_kernels()
    n = len(t_values)
    t_arr = array.array("d", t_values)
    inv_arr = array.array("d", [1.0 / t for t in t_values])
    th_t = array.array("d", [0.0]) * n
    th_inv = array.array("d", [0.0]) * n
    pk.jacobi_theta3_batch(t_arr, th_t, n)
    pk.jacobi_theta3_batch(inv_arr, th_inv, n)

    max_rel_err = 0.0
    rows: list[dict[str, float]] = []
    for t, vt, vinv in zip(t_values, th_t, th_inv):
        rhs = math.sqrt(t) * vt
        rel = abs(vinv - rhs) / max(1.0, abs(rhs))
        max_rel_err = max(max_rel_err, rel)
        rows.append({"t": t, "theta_t": vt, "theta_inv_t": vinv, "sqrt_t_theta_t": rhs, "rel_err": rel})
    return max_rel_err, rows


def verify_heat_kernel_poisson_bridge(t_theta_values: list[float]) -> tuple[float, list[dict[str, float]]]:
    """Verify periodic 1D/3D heat kernel at x=0 against jacobi_theta3 across t_c = 1/(4*pi).

    Exact identity: K_{t/(4*pi)}(0) = 1 + 2 sum_{m>=1} exp(-pi t m^2) = theta_3(t),
    and the 3D cubic torus heat trace at x=0 is K_{t/(4*pi)}(0)^3 = theta_3(t)^3.
    """
    pk = portal_kernels()
    n = len(t_theta_values)
    t_arr = array.array("d", t_theta_values)
    th_out = array.array("d", [0.0]) * n
    pk.jacobi_theta3_batch(t_arr, th_out, n)

    x_zero = array.array("d", [0.0, 0.25, 0.5])
    h_out = array.array("d", [0.0, 0.0, 0.0])

    max_rel_err = 0.0
    rows: list[dict[str, float]] = []
    for t_th, th_val in zip(t_theta_values, th_out):
        t_heat = t_th / (4.0 * math.pi)
        pk.heat_kernel_poisson_batch(x_zero, t_heat, h_out, 3)
        k0 = h_out[0]
        rel = abs(k0 - th_val) / max(1.0, abs(th_val))
        max_rel_err = max(max_rel_err, rel)
        rows.append(
            {
                "t_theta": t_th,
                "t_heat": t_heat,
                "side": 1.0 if t_heat > 1.0 / (4.0 * math.pi) else -1.0,
                "heat_k0": k0,
                "theta3": th_val,
                "cubic_trace": k0**3,
                "rel_err": rel,
            }
        )
    return max_rel_err, rows


def verify_leech_epstein_portal(
    s_values: list[float], n_max: int = 64
) -> tuple[float, list[dict[str, float]]]:
    """Evaluate 24D Leech Epstein zeta Z_{Lambda_24}(s) via Z8 portal `leech_epstein_zeta_f64`
    and cross-check against exact first-shell lower bound `196560 * 4^{-s} + 16773120 * 6^{-s}`
    and direct Ramanujan-tau shell summation.
    """
    pk = portal_kernels()
    tau = array.array("q", [0]) * (n_max + 1)
    pk.ramanujan_tau_table(tau, n_max)
    s_arr = array.array("d", s_values)
    z_out = array.array("d", [0.0]) * len(s_values)
    pk.leech_epstein_zeta_f64(tau, s_arr, z_out, n_max=n_max, n_s=len(s_values))

    # Independent exact shell-count check for n = 1..5 using LEECH_THETA_COEFFS:
    # r_{Lambda_24}(2n) = (65520/691) * (sigma_11(n) - tau(n))
    exact_first_shells = {
        2: 196560,
        3: 16773120,
        4: 398034000,
        5: 4629381120,
    }
    max_rel_err = 0.0
    rows: list[dict[str, float]] = []
    for s, z_portal in zip(s_values, z_out):
        # Independent Python reference using the same tau table for n = 1..n_max
        ref = 0.0
        for n in range(1, n_max + 1):
            # sigma_11(n) = sum_{d | n} d^11
            sig11 = sum(d**11 for d in range(1, n + 1) if n % d == 0)
            num = 65520 * (sig11 - tau[n])
            assert num % 691 == 0, f"Ramanujan congruence failed at n={n}"
            shell_cnt = num // 691
            if n in exact_first_shells:
                assert shell_cnt == exact_first_shells[n], f"Leech shell {n} mismatch"
            if shell_cnt > 0:
                ref += shell_cnt * ((2.0 * n) ** (-s))
        lower_2shell = 196560.0 * (4.0 ** (-s)) + 16773120.0 * (6.0 ** (-s))
        assert z_portal >= lower_2shell * (1.0 - 1e-14), f"Leech lower bound failed at s={s}"
        rel = abs(z_portal - ref) / max(1e-300, abs(ref))
        max_rel_err = max(max_rel_err, rel)
        rows.append({"s": s, "z_leech_portal": z_portal, "z_leech_ref": ref, "lower_2shell": lower_2shell, "rel_err": rel})
    return max_rel_err, rows


def verify_finite_shell_primitive_and_mod_peeling(s: float = 2.0, n_box: int = 8) -> dict[str, float]:
    """Numerically cross-check the Lean finite-shell primitive factorization and
    arbitrary-modulus M peeling (M in {3, 5, 7} -- zero mod-8 restriction).
    """
    box_sum = 0.0
    prim_by_shell: dict[int, float] = {}
    full_by_shell: dict[int, float] = {}
    mod_peeled: dict[int, float] = {3: 0.0, 5: 0.0, 7: 0.0}
    mod_zero: dict[int, float] = {3: 0.0, 5: 0.0, 7: 0.0}

    for a in range(-n_box, n_box + 1):
        for b in range(-n_box, n_box + 1):
            for c in range(-n_box, n_box + 1):
                if a == 0 and b == 0 and c == 0:
                    continue
                n_inf = max(abs(a), abs(b), abs(c))
                term = (a * a + b * b + c * c) ** (-s)
                box_sum += term
                full_by_shell[n_inf] = full_by_shell.get(n_inf, 0.0) + term
                g = math.gcd(abs(a), math.gcd(abs(b), abs(c)))
                if g == 1:
                    prim_by_shell[n_inf] = prim_by_shell.get(n_inf, 0.0) + term
                for m in (3, 5, 7):
                    if a % m == 0 and b % m == 0 and c % m == 0:
                        mod_zero[m] += term
                    else:
                        mod_peeled[m] += term

    # Check exact shell Dirichlet convolution: shellSum(n) == sum_{d|n} d^{-2s} primShellSum(n/d)
    max_conv_err = 0.0
    for n in range(1, n_box + 1):
        conv = sum(
            (d ** (-2.0 * s)) * prim_by_shell.get(n // d, 0.0)
            for d in range(1, n + 1)
            if n % d == 0
        )
        max_conv_err = max(max_conv_err, abs(full_by_shell[n] - conv))

    # Check exact modulus-M zero-fiber scaling on boxZ(m * q):
    # for m=3, boxZ(6) zero-fiber == 3^{-2s} * boxZ(2)
    max_mod_err = 0.0
    for m in (3, 5, 7):
        q = n_box // m
        sub_box = sum(full_by_shell[k] for k in range(1, q + 1))
        zero_m_box = 0.0
        for a in range(-m * q, m * q + 1):
            for b in range(-m * q, m * q + 1):
                for c in range(-m * q, m * q + 1):
                    if (a or b or c) and a % m == 0 and b % m == 0 and c % m == 0:
                        zero_m_box += (a * a + b * b + c * c) ** (-s)
        expected = (m ** (-2.0 * s)) * sub_box
        max_mod_err = max(max_mod_err, abs(zero_m_box - expected))
        # Also verify exact conservation: zero + peeled == box_sum
        max_mod_err = max(max_mod_err, abs((mod_zero[m] + mod_peeled[m]) - box_sum))

    return {"max_conv_err": max_conv_err, "max_mod_err": max_mod_err}


# ---------------------------------------------------------------------------
# Original mpmath reference & direct r_3 cross-check (preserved for parity/bench)
# ---------------------------------------------------------------------------


def theta_mp(t: Any) -> Any:
    return mp.jtheta(3, 0, mp.exp(-mp.pi * t))


def epstein_theta_mp(s: Any, *, dps: int = 40) -> Any:
    with mp.workdps(dps):
        s_mp = mp.mpf(s)
        integrand = lambda t: (t ** (s_mp - 1) + t ** (mp.mpf(1) / 2 - s_mp)) * (
            theta_mp(t) ** 3 - 1
        )
        val = mp.quad(integrand, [1, 4, 16, mp.inf])
        val += 1 / (s_mp - mp.mpf(3) / 2) - 1 / s_mp
        return val * mp.pi**s_mp / mp.gamma(s_mp)


# Backward-compatible aliases
theta = theta_mp
epstein_theta = epstein_theta_mp


def epstein_direct(s: Any, M: int = 40000) -> Any:
    with mp.workdps(40):
        s_mp = mp.mpf(s)
        r3 = [0] * (M + 1)
        R = math.isqrt(M)
        for a in range(-R, R + 1):
            for b in range(-R, R + 1):
                ab = a * a + b * b
                if ab > M:
                    continue
                for c in range(-R, R + 1):
                    m = ab + c * c
                    if m <= M:
                        r3[m] += 1
        total = mp.fsum(mp.mpf(r3[m]) / mp.mpf(m) ** s_mp for m in range(1, M + 1))
        tail = 2 * mp.pi * mp.mpf(M) ** (mp.mpf(3) / 2 - s_mp) / (s_mp - mp.mpf(3) / 2)
        return total + tail


# ---------------------------------------------------------------------------
# Self-test: parity, modular switch, heat bridge, Leech portal, paired bench
# ---------------------------------------------------------------------------


def run_self_test() -> int:
    print("=== Z8 Torus Epstein-Zeta / Theta-Heat Self-Test ===")
    pk = portal_kernels()
    print(f"PortalKernelPack loaded: {type(pk).__name__}")

    # 1. Parity vs 40-digit mpmath + certified two-sided brackets
    s_grid = [2.0, 2.5, 3.0, 4.0, 5.0]
    max_rel_err = 0.0
    for s in s_grid:
        ref = float(epstein_theta_mp(s, dps=40))
        res = epstein_theta_z8(s, order=24, certify=True)
        rel = abs(res.value - ref) / abs(ref)
        max_rel_err = max(max_rel_err, rel)
        assert rel < 1e-13, f"Parity failed at s={s}: rel={rel}"
        assert res.z_lo <= ref <= res.z_hi, (
            f"Certified numeric bracket missed ref at s={s}: [{res.z_lo}, {res.z_hi}] vs {ref}"
        )
        assert res.coarse_bracket[0] <= ref <= res.coarse_bracket[1], (
            f"Coarse Lean bracket missed ref at s={s}"
        )
        assert res.sharpened_bracket[0] <= ref <= res.sharpened_bracket[1], (
            f"Sharpened shell-1 bracket missed ref at s={s}"
        )
        assert res.coarse_bracket[0] < res.sharpened_bracket[0], (
            f"Sharpened lower bound did not strictly improve coarse at s={s}"
        )
        assert res.sharpened_bracket[1] < res.coarse_bracket[1], (
            f"Sharpened upper bound did not strictly improve coarse at s={s}"
        )
        print(
            f"  [PASS] Z({s:3.1f}) = {res.value:.15f}  rel_err={rel:.2e}  "
            f"cert_width={res.z_hi - res.z_lo:.2e}  "
            f"shell1_bracket=[{res.sharpened_bracket[0]:.4f}, {res.sharpened_bracket[1]:.4f}]"
        )

    # 2. Batch parity check
    batch_vals = epstein_theta_z8_batch(s_grid, order=24)
    for s, bv in zip(s_grid, batch_vals):
        ref = float(epstein_theta_mp(s, dps=40))
        rel = abs(bv - ref) / abs(ref)
        assert rel < 1e-13, f"Batch parity failed at s={s}: rel={rel}"
    print(f"  [PASS] epstein_theta_z8_batch parity across {len(s_grid)} s-values (max_rel={max_rel_err:.2e})")

    # 3. Certified gaussianThetaTail two-sided sandwich + ratio -> 1 check
    with mp.workdps(100):
        for t in (0.5, 1.0, 2.0):
            t_mp = mp.mpf(t)
            th_ref_mp = theta_mp(t_mp)
            ratios = []
            for n_cut in (0, 1, 2, 3):
                trunc, t_lo, t_hi = gaussian_theta_tail_bracket(t, n_cut)
                trunc_mp = 1 + 2 * mp.fsum(
                    mp.exp(-mp.pi * t_mp * ((m + 1) ** 2)) for m in range(n_cut)
                )
                actual_tail = float(th_ref_mp - trunc_mp)
                assert abs(trunc - float(trunc_mp)) <= 1e-14 * max(1.0, abs(trunc))
                assert t_lo <= actual_tail * (1.0 + 1e-13), f"Tail lower missed at t={t}, N={n_cut}"
                assert actual_tail <= t_hi * (1.0 + 1e-13), f"Tail upper missed at t={t}, N={n_cut}"
                if t_lo > 1e-300:
                    ratios.append(actual_tail / t_lo)
            assert ratios[-1] < ratios[0] and abs(ratios[-1] - 1.0) < 1e-2, (
                f"Tail ratio did not converge toward 1 at t={t}: {ratios}"
            )
    print("  [PASS] gaussianThetaTail two-sided sandwich + geometric decay ratio -> 1")

    # 4. Poisson modular inversion across t = 1 switch
    mod_t = [0.05, 0.25, 0.5, 0.99, 1.0, 1.01, 2.0, 4.0, 20.0]
    mod_err, _ = verify_poisson_modular_inversion(mod_t)
    assert mod_err < 1e-14, f"Poisson modular inversion error too large: {mod_err}"
    print(f"  [PASS] Poisson modular inversion theta_3(1/t) = sqrt(t) theta_3(t) (max_rel={mod_err:.2e})")

    # 5. Periodic heat kernel Poisson bridge across t_c = 1/(4*pi)
    heat_err, _ = verify_heat_kernel_poisson_bridge([0.25, 0.5, 0.99, 1.0, 1.01, 2.0, 4.0])
    assert heat_err < 1e-14, f"Heat-kernel Poisson bridge error too large: {heat_err}"
    print(f"  [PASS] heat_kernel_poisson_batch K_{{t/(4pi)}}(0) = theta_3(t) (max_rel={heat_err:.2e})")

    # 6. 24D Leech Epstein zeta via leech_epstein_zeta_f64
    leech_err, leech_rows = verify_leech_epstein_portal([13.0, 14.0, 15.0], n_max=48)
    assert leech_err < 1e-13, f"Leech Epstein zeta parity error too large: {leech_err}"
    print(
        f"  [PASS] leech_epstein_zeta_f64 parity (Z_Leech(13)={leech_rows[0]['z_leech_portal']:.12e}, "
        f"max_rel={leech_err:.2e})"
    )

    # 7. Finite-shell primitive convolution & arbitrary-modulus M in {3, 5, 7} peeling
    alg_errs = verify_finite_shell_primitive_and_mod_peeling(s=2.0, n_box=8)
    assert alg_errs["max_conv_err"] < 1e-13, f"Shell primitive convolution error: {alg_errs}"
    assert alg_errs["max_mod_err"] < 1e-13, f"Mod-M peeling error: {alg_errs}"
    print(
        f"  [PASS] finite-shell primitive convolution & M in {{3,5,7}} peeling "
        f"(conv_err={alg_errs['max_conv_err']:.2e}, mod_err={alg_errs['max_mod_err']:.2e})"
    )

    # 8. Paired before/after throughput benchmark (alternating mpmath baseline vs Z8 Torus)
    # Use 5 alternating paired trials on the same 5-point workload s_grid.
    # For the Z8 leg we also test uncached single-call batch throughput (clearing the
    # quadrature cache before each trial so the native jacobi_theta3_batch C11 kernel
    # runs live in every single trial!).
    n_trials = 5
    z8_repeats = 200
    before_times: list[float] = []
    after_times: list[float] = []
    after_cold_grid_times: list[float] = []

    # Warm up both paths once
    _ = [float(epstein_theta_mp(s, dps=17)) for s in s_grid]
    _ = epstein_theta_z8_batch(s_grid, order=24)

    for trial in range(n_trials):
        if trial % 2 == 0:
            t0 = time.perf_counter()
            base_out = [float(epstein_theta_mp(s, dps=17)) for s in s_grid]
            t1 = time.perf_counter()
            before_times.append(t1 - t0)

            t2 = time.perf_counter()
            for _ in range(z8_repeats):
                _QUAD_GRID_CACHE.clear()
                z8_out = epstein_theta_z8_batch(s_grid, order=24)
            t3 = time.perf_counter()
            after_cold_grid_times.append((t3 - t2) / z8_repeats)

            t4 = time.perf_counter()
            for _ in range(z8_repeats):
                z8_out = epstein_theta_z8_batch(s_grid, order=24)
            t5 = time.perf_counter()
            after_times.append((t5 - t4) / z8_repeats)
        else:
            t2 = time.perf_counter()
            for _ in range(z8_repeats):
                _QUAD_GRID_CACHE.clear()
                z8_out = epstein_theta_z8_batch(s_grid, order=24)
            t3 = time.perf_counter()
            after_cold_grid_times.append((t3 - t2) / z8_repeats)

            t4 = time.perf_counter()
            for _ in range(z8_repeats):
                z8_out = epstein_theta_z8_batch(s_grid, order=24)
            t5 = time.perf_counter()
            after_times.append((t5 - t4) / z8_repeats)

            t0 = time.perf_counter()
            base_out = [float(epstein_theta_mp(s, dps=17)) for s in s_grid]
            t1 = time.perf_counter()
            before_times.append(t1 - t0)

        for b_v, z_v in zip(base_out, z8_out):
            assert abs(b_v - z_v) / abs(b_v) < 1e-13

    med_before_ms = statistics.median(before_times) * 1e3
    med_after_cold_ms = statistics.median(after_cold_grid_times) * 1e3
    med_after_warm_ms = statistics.median(after_times) * 1e3
    speedup_cold = med_before_ms / med_after_cold_ms
    speedup_warm = med_before_ms / med_after_warm_ms
    evals_per_s_cold = len(s_grid) / (med_after_cold_ms * 1e-3)
    evals_per_s_warm = len(s_grid) / (med_after_warm_ms * 1e-3)
    evals_per_s_before = len(s_grid) / (med_before_ms * 1e-3)

    print("  [PASS] Paired before/after throughput (5-point batch, dps=17 f64-comparable mpmath vs Z8 Torus):")
    print(f"         before (mpmath quad):            {med_before_ms:8.3f} ms/batch  ({evals_per_s_before:9.1f} evals/s)")
    print(
        f"         after  (Z8 live kernel/batch):   {med_after_cold_ms:8.3f} ms/batch  "
        f"({evals_per_s_cold:9.1f} evals/s)  speedup={speedup_cold:7.1f}x"
    )
    print(
        f"         after  (Z8 cached theta grid):   {med_after_warm_ms:8.3f} ms/batch  "
        f"({evals_per_s_warm:9.1f} evals/s)  speedup={speedup_warm:7.1f}x"
    )
    assert speedup_cold > 10.0, f"Expected substantial Z8 speedup, got {speedup_cold:.2f}x"
    print("=== ALL SELF-TESTS PASSED ===")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Cubic-lattice Epstein zeta Z(s) via Z8 Torus portal kernels."
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run parity, Poisson switch, heat-kernel, Leech portal, and paired throughput self-test.",
    )
    args = parser.parse_args(argv)
    if args.self_test:
        return run_self_test()

    for s in (2.0, 2.5, 3.0):
        res = epstein_theta_z8(s, order=24, certify=True)
        z_mp = epstein_theta_mp(s, dps=40)
        print(f"Z({s:g}) [Z8 Torus] = {res.value:.15f}  cert=[{res.z_lo:.15f}, {res.z_hi:.15f}]")
        print(f"Z({s:g}) [mpmath40] = {mp.nstr(z_mp, 30)}")
        print(
            f"   Lean coarse bracket    [{res.coarse_bracket[0]:.12g}, {res.coarse_bracket[1]:.12g}]  "
            f"inside: {res.coarse_bracket[0] <= res.value <= res.coarse_bracket[1]}"
        )
        print(
            f"   Lean sharpened shell-1 [{res.sharpened_bracket[0]:.12g}, {res.sharpened_bracket[1]:.12g}]  "
            f"inside: {res.sharpened_bracket[0] <= res.value <= res.sharpened_bracket[1]}"
        )
    zd = epstein_direct(2, 20000)
    print(f"cross-check Z(2) direct r_3 sum M=20000 + tail: {mp.nstr(zd, 12)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
