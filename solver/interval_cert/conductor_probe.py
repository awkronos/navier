#!/usr/bin/env python3
"""OBSERVATION SURFACE + INTERVAL CERTIFICATES: the regularity conductor probe.

Lane REGCOND-1213.  The conductor functional of `Navier/Analysis/
RegularityConductor.lean`: for one level of the periodic Galerkin tower the
enstrophy identity `Z' = S - nu*D` (`Navier.Analysis.PeriodicEnstrophyControl`)
is controlled by the scale-free ratio

    C := S / (Z**(3/4) * D**(3/4)),    Z = 1/2 * int|w|^2,
    D = int|grad w|^2,                 S = int <w, (w.grad) u>,

and the criterion (`Criterion.subcriticalConductor_uniformBound`) reads

    C**4 * Z(0)**2  <  nu**4 * poi          (Poincare: D >= poi * Z).

This file computes C numerically per FAMILY per LEVEL and certifies the
contraction arithmetic:

* family datum + short spectral trajectory -> the trajectory ratio sup,
  enclosed with the outward-rounded float64 interval algebra of
  `float64_cert.py` (1-ulp widening; contractions only; the declared input
  radius covers the grid values feeding the ratio — FFT-internal uncertainty
  is an INPUT declaration, not re-derived here);
* random sphere search -> a LOWER bound on the level-k sphere sup of the
  conductor (the Lean `Tower.conductor` is the attained sup; the search only
  samples, so every value reported is a certificate of size, never of bound);
* the subcritical flag per family/level with the exact gap margin:
  a family whose trajectory curve stays subcritical is REGULAR-ON-WINDOW —
  the grid-sample sup + declared radii + time modulus are the named residual,
  and nothing here passes h -> 0.

Estate dichotomy (with `lamb_class.py`, HODGENS-1213, both sides of the same
Hodge quantity):
* `lamb_class.py` (necessity): a blow-up witness needs large F = ||P_df(u x w)||.
* here (sufficiency): small C bounds the enstrophy.  Shear / 2-D embedded /
  true-Beltrami fields have S = 0 pointwise or by energy-cancellation, hence
  C = 0: conductor-0 classes, regular with a certificate and NO smallness
  condition on the datum (`regularFamily_of_conductorZero`).

F-026 note: the conductor is tower/trajectory-side weak-type control; it does
not close F-026's whole-space datum-level energy-inequality gap (checked,
not advanced).

Run:  python3 solver/interval_cert/conductor_probe.py [--out PATH] [--levels 1,2,3]
Deps: numpy; a python-flint Arb availability probe runs through `uv run` and
degrades to a typed absence note when the environment is dark.
"""
from __future__ import annotations

import json
import math
import os
import subprocess
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from float64_cert import Interval, i_div, i_mul  # noqa: E402

TWO_PI = 2.0 * math.pi
POI = TWO_PI ** 2  # zero-mode-excluded Poincare constant on the unit cell


def _widen(i: Interval) -> Interval:
    """One guaranteed outward ulp on an already-exact real pair."""
    return Interval(math.nextafter(i.lo, -math.inf), math.nextafter(i.hi, math.inf))


def enclose_rel(x: float, radius: float) -> Interval:
    """Enclose a float64 value with a declared RELATIVE input radius, then widen."""
    r = abs(x) * max(radius, 0.0)
    return _widen(Interval(x - r, x + r))


class Lattice:
    """Level-n spectral carrier on the unit torus [0,1]^3, cubic cutoff.

    Grid m = 6n+1: the band-3n spectrum of the cubic product both (a) integrates
    exactly under the grid trapezoid and (b) aliases no mode into the band-n
    output of the Galerkin RHS. Up to the declared float64 radius.
    """

    def __init__(self, n: int):
        self.n = int(n)
        # m >= 6n+1: the CUBIC RHS (product spectrum to 3n) stays alias-free when
        # the result is cut to band n; 3n+1 would only integrate the contraction.
        self.m = 6 * self.n + 1
        kk = np.fft.fftfreq(self.m) * self.m  # integer mode indices, fft order
        self.kx, self.ky, self.kz = np.meshgrid(kk, kk, kk, indexing="ij")
        self.k2 = self.kx ** 2 + self.ky ** 2 + self.kz ** 2
        self.band = (np.abs(self.kx) <= self.n) & (np.abs(self.ky) <= self.n) \
            & (np.abs(self.kz) <= self.n)
        self.band[0, 0, 0] = False

    def project(self, u_hat: np.ndarray) -> np.ndarray:
        """Band cutoff + Leray projection, exact integer symbols, no eigensolve."""
        u = u_hat.copy()
        u[~self.band] = 0.0
        k2 = np.where(self.k2 == 0, 1.0, self.k2)
        div = self.kx * u[..., 0] + self.ky * u[..., 1] + self.kz * u[..., 2]
        u[..., 0] -= self.kx * div / k2
        u[..., 1] -= self.ky * div / k2
        u[..., 2] -= self.kz * div / k2
        u[0, 0, 0] = 0.0
        u[~self.band] = 0.0
        return u

    def real_field_hat(self, grid: np.ndarray) -> np.ndarray:
        """FFT of a real grid field -> Hermitian coefficient array."""
        return np.fft.fftn(grid, axes=(0, 1, 2))

    def quantities(self, u_hat: np.ndarray):
        """(Z, D, S) for a divergence-free band-limited u_hat.

        w_hat = 2*pi*i (k x u_hat); Plancherel sums over the full fft grid;
        S by grid contraction (dealised at m = 3n+1).
        """
        kx, ky, kz = self.kx, self.ky, self.kz
        wx = TWO_PI * 1j * (ky * u_hat[..., 2] - kz * u_hat[..., 1])
        wy = TWO_PI * 1j * (kz * u_hat[..., 0] - kx * u_hat[..., 2])
        wz = TWO_PI * 1j * (kx * u_hat[..., 1] - ky * u_hat[..., 0])
        w_hat = np.stack([wx, wy, wz], axis=-1)
        w2c = np.abs(w_hat) ** 2
        w2 = w2c.sum(axis=-1)
        # Parseval for numpy's unnormalized pair: mean|f|^2 = (1/N) sum |f_hat|^2,
        # N = m^3, so the unit-cell integrals carry the 1/m^6 factor.
        Z = 0.5 * float(w2.sum()) / (self.m ** 6)
        D = float((TWO_PI ** 2 * self.k2 * w2).sum()) / (self.m ** 6)
        u = np.fft.ifftn(u_hat, axes=(0, 1, 2)).real
        w = np.fft.ifftn(w_hat, axes=(0, 1, 2)).real
        fhat = np.fft.fftn(u, axes=(0, 1, 2))
        du = np.empty(u.shape + (3,))
        for axis, k in enumerate((kx, ky, kz)):
            du[..., axis] = np.fft.ifftn(1j * TWO_PI * k[..., None] * fhat,
                               axes=(0, 1, 2)).real
        conv = np.einsum("...a,...ca->...c", w, du)
        S = float((w * conv).sum()) / (self.m ** 3)
        return Z, D, S

    def cert_ratio(self, u_hat: np.ndarray, radius: float) -> dict:
        """Interval-enclose C = S * Z**(-3/4) * D**(-3/4) at one state.

        The enclosing covers the fixed-order arithmetic of the ratio from the
        three declared grid quantities; the quantities themselves (FFT sums)
        carry the declared relative `radius` as an INPUT radius.
        """
        Z, D, S = self.quantities(u_hat)
        if not all(map(math.isfinite, (Z, D, S))):
            return {"ok": False, "why": "nonfinite"}
        if Z <= 0.0 or D <= 0.0:
            return {"ok": True, "degenerate": True, "Z": Z, "D": D, "S": S,
                    "C_point": (0.0 if Z <= 0 else None)}
        ZI, DI, SI = (enclose_rel(x, radius) for x in (Z, D, S))

        def rpow34(i: Interval) -> Interval:
            # x ** 0.75 is monotone on x > 0
            return _widen(Interval(i.lo ** 0.75, i.hi ** 0.75))

        C = i_div(SI, i_mul(rpow34(ZI), rpow34(DI)))
        return {"ok": True, "Z": Z, "D": D, "S": S,
                "C_point": S / (Z ** 0.75 * D ** 0.75),
                "C_interval": [C.lo, C.hi], "input_radius": radius}

    def rhs(self, u_hat: np.ndarray, nu: float) -> np.ndarray:
        """Galerkin RHS: -P[(w.grad)u] + nu * L u, dealiased, exact symbols."""
        kx, ky, kz = self.kx, self.ky, self.kz
        # NS momentum RHS: du/dt = -(u.grad)u + nu*Lap u  (advection by u itself;
        # the w-advection contraction belongs to the ENSTROPHY identity only)
        u = np.fft.ifftn(u_hat, axes=(0, 1, 2)).real
        fhat = np.fft.fftn(u, axes=(0, 1, 2))
        du = np.empty(u.shape + (3,))
        for axis, k in enumerate((kx, ky, kz)):
            du[..., axis] = np.fft.ifftn(1j * TWO_PI * k[..., None] * fhat,
                               axes=(0, 1, 2)).real
        conv = np.einsum("...a,...ca->...c", u, du)
        c_hat = np.fft.fftn(conv, axes=(0, 1, 2))
        k2 = np.where(self.k2 == 0, 1.0, self.k2)
        div = (kx * c_hat[..., 0] + ky * c_hat[..., 1] + kz * c_hat[..., 2]) / k2
        for axis, k in enumerate((kx, ky, kz)):
            c_hat[..., axis] -= k * div
        visc = -(TWO_PI ** 2) * self.k2[..., None] * u_hat
        return -c_hat + nu * visc

    def rk4(self, u_hat: np.ndarray, nu: float, dt: float) -> np.ndarray:
        k1 = self.rhs(u_hat, nu)
        k2 = self.rhs(u_hat + 0.5 * dt * k1, nu)
        k3 = self.rhs(u_hat + 0.5 * dt * k2, nu)
        k4 = self.rhs(u_hat + dt * k3, nu)
        return self.project(u_hat + dt / 6.0 * (k1 + 2 * k2 + 2 * k3 + k4))


# ---------------------------------------------------------------- families

def abc_grid(lat: Lattice, A=1.0, B=1.0, C=1.0) -> np.ndarray:
    x = np.arange(lat.m) / lat.m
    X, Y, Zg = np.meshgrid(x, x, x, indexing="ij")
    u = np.empty(X.shape + (3,))
    u[..., 0] = A * np.sin(TWO_PI * Zg) + C * np.cos(TWO_PI * Y)
    u[..., 1] = B * np.sin(TWO_PI * X) + A * np.cos(TWO_PI * Zg)
    u[..., 2] = B * np.cos(TWO_PI * X) + C * np.sin(TWO_PI * Y)
    return np.fft.fftn(u, axes=(0, 1, 2))


def tg_grid(lat: Lattice, variant="standard") -> np.ndarray:
    x = np.arange(lat.m) / lat.m
    X, Y, Zg = np.meshgrid(x, x, x, indexing="ij")
    u = np.empty(X.shape + (3,))
    if variant == "standard":
        u[..., 0] = np.sin(TWO_PI * X) * np.cos(TWO_PI * Y) * np.cos(TWO_PI * Zg)
        u[..., 1] = -np.cos(TWO_PI * X) * np.sin(TWO_PI * Y) * np.cos(TWO_PI * Zg)
        u[..., 2] = 0.0
    else:  # helical variant: adds a z-dependent swirl (generic 3-D)
        u[..., 0] = np.sin(TWO_PI * X) * np.cos(TWO_PI * Y) * np.cos(TWO_PI * Zg)
        u[..., 1] = -np.cos(TWO_PI * X) * np.sin(TWO_PI * Y) * np.cos(TWO_PI * Zg)
        u[..., 2] = 0.5 * np.sin(TWO_PI * Zg) * np.sin(TWO_PI * X)
    return np.fft.fftn(u, axes=(0, 1, 2))


def shear_grid(lat: Lattice) -> np.ndarray:
    x = np.arange(lat.m) / lat.m
    X, Y, Zg = np.meshgrid(x, x, x, indexing="ij")
    u = np.empty(X.shape + (3,))
    u[..., 0] = np.sin(TWO_PI * Y) + 0.5 * np.cos(TWO_PI * Zg)
    u[..., 1] = 0.0
    u[..., 2] = 0.0
    return np.fft.fftn(u, axes=(0, 1, 2))


def triad_field_hat(lat: Lattice, rng: np.random.Generator) -> np.ndarray:
    """Non-planar closed triad (1,0,0)+(0,1,1)+(-1,-1,-1)=0 — a family with
    GENUINE vortex stretching: the positive control that the conductor is not
    structurally zero. S != 0 here (see test_conductor_probe)."""
    m = lat.m
    u_hat = np.zeros((m, m, m, 3), dtype=complex)
    for k in ((1, 0, 0), (0, 1, 1), (-1, -1, -1)):
        kv = np.array(k, dtype=float)
        a = rng.standard_normal(3) + 1j * rng.standard_normal(3)
        a = a - kv * (np.dot(a, kv) / np.dot(kv, kv))  # per-mode divergence-free
        u_hat[k[0] % m, k[1] % m, k[2] % m] = a
        u_hat[(-k[0]) % m, (-k[1]) % m, (-k[2]) % m] = np.conj(a)
    return lat.project(u_hat)


def two_d_grid_hat(lat: Lattice, rng: np.random.Generator) -> np.ndarray:
    """Random 2-D embedded divergence-free state: u = (d_y psi, -d_x psi, 0)."""
    u_hat = np.zeros((lat.m, lat.m, lat.m, 3), dtype=complex)
    sel = lat.band & (lat.kz == 0) & ((lat.kx != 0) | (lat.ky != 0))
    idx = np.argwhere(sel)
    for a, b, _c in idx:
        amp = rng.normal() + 1j * rng.normal()
        scale = math.hypot(a, b)
        if scale == 0:
            continue
        u_hat[a, b, 0, 0] = 1j * b * amp / scale
        u_hat[a, b, 0, 1] = -1j * a * amp / scale
        # conjugate mirror for real field
        ma, mb = (-a) % lat.m, (-b) % lat.m
        u_hat[ma, mb, 0, 0] = np.conj(u_hat[a, b, 0, 0])
        u_hat[ma, mb, 0, 1] = np.conj(u_hat[a, b, 0, 1])
    return u_hat


# ---------------------------------------------------------------- search

def conductor_search(lat: Lattice, rng: np.random.Generator, reps: int = 12,
                     ascent: int = 10):
    """Sampled lower bound on the level-k conductor sup (never an upper bound)."""
    k2 = np.where(lat.k2 == 0, 1.0, lat.k2)

    def random_dir() -> np.ndarray:
        u = np.zeros((lat.m, lat.m, lat.m, 3), dtype=complex)
        for axis in range(3):
            u[..., axis] = (rng.standard_normal((lat.m,) * 3)
                            + 1j * rng.standard_normal((lat.m,) * 3))
        u = lat.project(u)
        u = u + np.conj(u[::-1, ::-1, ::-1])  # real field (Hermitian)
        return lat.project(u)

    def ratio(u_hat: np.ndarray) -> float:
        Z, D, S = lat.quantities(u_hat)
        if Z <= 0 or D <= 0 or not np.isfinite(Z + D + S):
            return -math.inf
        return S / (Z ** 0.75 * D ** 0.75)

    best = -math.inf
    for _ in range(max(1, reps)):
        u = random_dir()
        r = ratio(u)
        s = 0.08
        for _a in range(ascent):
            cand = lat.project(u + s * random_dir())
            rc = ratio(cand)
            if rc > r:
                u, r = cand, rc
            else:
                s *= 0.5
        best = max(best, r)
    return float(best) if math.isfinite(best) else None


# ---------------------------------------------------------------- curves

def stable_dt(lat: Lattice, nu: float, margin: float = 0.8) -> float:
    """RK4 real-axis stability 2.78 against the stiffest damped mode
    nu*(2*pi*kmax)^2 with kmax^2 = 3*n^2."""
    lam = max(nu, 1e-9) * TWO_PI ** 2 * 3.0 * lat.n ** 2
    return min(2e-2, margin * 2.78 / lam)


def family_curve(lat: Lattice, u0_hat: np.ndarray, nu: float, t_end: float,
                 dt: float, radius: float):
    """Trajectory ratio samples + envelope sup over the grid window."""
    u = u0_hat.copy()
    pts = []
    sup_pt = -math.inf
    sup_hi = -math.inf
    dt = min(dt, stable_dt(lat, nu))
    n_steps = max(1, int(round(t_end / dt)))
    dt = t_end / n_steps
    for it in range(n_steps + 1):
        Z, D, S = lat.quantities(u)
        if Z > 0 and D > 0 and all(map(math.isfinite, (Z, D, S))):
            r = S / (Z ** 0.75 * D ** 0.75)
            cert = lat.cert_ratio(u, radius)
            pts.append({"t": round(it * dt, 10), "Z": Z, "D": D, "S": S,
                        "C": r, "C_interval": cert.get("C_interval")})
            sup_pt = max(sup_pt, r)
            if cert.get("ok") and cert.get("C_interval"):
                sup_hi = max(sup_hi, cert["C_interval"][1])
        if it < n_steps:
            u = lat.rk4(u, nu, dt)
    return pts, sup_pt, sup_hi


def run(out: str | None = None, levels=(1, 2, 3), nu: float = 1.0,
        t_end: float = 0.4, reps: int = 12, radius: float = 1e-12):
    rng = np.random.default_rng(1213)
    rows = []
    for n in levels:
        lat = Lattice(n)
        families = {
            "shear": lat.project(shear_grid(lat)),
            "abc_beltrami_equal": lat.project(abc_grid(lat, 1.0, 1.0, 1.0)),
            "abc_heterogeneous": lat.project(abc_grid(lat, 1.0, 1.0, 0.7)),
            "taylor_green": lat.project(tg_grid(lat, "standard")),
            "taylor_green_helical": lat.project(tg_grid(lat, "helical")),
            "two_d_random": lat.project(two_d_grid_hat(lat, rng)),
            "nonplanar_triad": triad_field_hat(lat, rng),
        }
        for fam, u0 in families.items():
            Z0, D0, S0 = lat.quantities(u0)
            c0 = lat.cert_ratio(u0, radius)
            pts, sup_pt, sup_hi = family_curve(lat, u0, nu, t_end,
                                               dt=min(1e-2, t_end / 40),
                                               radius=radius)
            sphere_lb = conductor_search(lat, rng, reps=reps)
            C_dat = sup_pt if math.isfinite(sup_pt) else (S0 / (Z0 ** 0.75 * D0 ** 0.75)
                                                           if Z0 > 0 and D0 > 0 else 0.0)
            C_hi = sup_hi if math.isfinite(sup_hi) else None
            gap_lhs = C_dat ** 4 * Z0 ** 2
            gap_rhs = nu ** 4 * POI
            rows.append({
                "family": fam, "level": n, "nu": nu, "grid": lat.m,
                "Z0": Z0, "D0": D0, "S0": S0,
                "C_data": c0.get("C_point"), "C_data_interval": c0.get("C_interval"),
                "C_traj_sup_point": None if not math.isfinite(sup_pt) else sup_pt,
                "C_traj_sup_certified_hi": C_hi,
                "C_sphere_lower_sampled": sphere_lb,
                "gap_lhs": gap_lhs, "gap_rhs": gap_rhs,
                "subcritical_datum": gap_lhs < gap_rhs,
                "margin": (gap_rhs - gap_lhs) / gap_rhs,
                "curve": pts[:: max(1, len(pts) // 12)],
            })
    payload = {
        "kind": "regcond_1213_conductor_curves",
        "lane": "REGCOND-1213",
        "generated": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "criterion": "C^4 * Z0^2 < nu^4 * poi  "
                     "(Navier/Analysis/RegularityConductor.lean, "
                     "Criterion.subcriticalConductor_uniformBound)",
        "poi": POI,
        "levels": list(levels), "nu": nu, "t_end": t_end,
        "arb_probe": _arb_probe(),
        "residual": "grid-sample sup with declared relative input radius; "
                    "time-discretization modulus not enclosed; h->0 not claimed; "
                    "sphere values are lower bounds (search samples the attained sup)",
        "rows": rows,
    }
    text = json.dumps(payload, indent=1, sort_keys=True)
    if out:
        with open(out, "w") as f:
            f.write(text + "\n")
    print(text[:4000] + ("\n... [truncated preview; full payload "
                         + ("written to " + out if out else "on stdout") + "]"))
    return payload


def _arb_probe() -> dict:
    """Typed availability note for the python-flint Arb leg (degrades honestly)."""
    probe = ("from flint import arb; print('arb', arb('0.5') ** arb('0.75'))")
    try:
        r = subprocess.run(
            ["uv", "run", "--no-project", "--python", "3.12", "--with",
             "python-flint", "--quiet", "python3", "-I", "-c", probe],
            capture_output=True, text=True, timeout=180,
        )
        if r.returncode == 0:
            return {"available": True, "detail": r.stdout.strip()[:120]}
        return {"available": False, "detail": (r.stderr or r.stdout)[-160:]}
    except Exception as e:  # noqa: BLE001
        return {"available": False, "detail": repr(e)[:160]}


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=None)
    ap.add_argument("--levels", default="1,2,3")
    ap.add_argument("--nu", type=float, default=1.0)
    ap.add_argument("--t-end", type=float, default=0.4)
    ap.add_argument("--reps", type=int, default=12)
    ap.add_argument("--radius", type=float, default=1e-12)
    a = ap.parse_args()
    run(out=a.out, levels=tuple(int(x) for x in a.levels.split(",")),
        nu=a.nu, t_end=a.t_end, reps=a.reps, radius=a.radius)
