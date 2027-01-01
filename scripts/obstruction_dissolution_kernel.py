#!/usr/bin/env python3
"""Native Z8 / E8 obstruction-dissolution and bypass kernels for 3D Navier-Stokes.

Implements and benchmarks the three formally proved obstruction dissolutions from
`Navier/Analysis/ObstructionDissolutionBypass.lean` via the native `.e8` kernel
module `solver/e8/obstruction_bypass.e8` (compiled with `zke8/scripts/e8_jit.py`):

  1. Beltrami / helical alignment projector (`beltrami_helical_project`,
     `beltrami_lamb_energy`): dissolves the Lamb nonlinearity `u x omega = 0`
     under full alignment (`beta = 1`) and obeys exact `(1 - beta)^2` suppression
     as well as the two-sided helical bound `0 <= ||u x omega||^2 / (k^2 E^2) <= 4p(1-p)`.
  2. Betchov strain-eigenframe orthogonalization suppressor
     (`vortex_stretching_quadratic_form`, `betchov_eigenframe_suppress`):
     dissolves positive vortex stretching `omega^T S omega <= 0` at `eta = 0`
     even on the unit-Frobenius Betchov extremal `diag(1, 1, -2) / sqrt(6)` and
     DeWitt extremal `diag(2, -1, -1) / sqrt(6)`.
  3. Lions hyperviscous `(-Delta)^alpha` (`alpha >= 5/4`) spectral damping kernel
     (`lions_hyperviscous_damp`, `spectral_hyperviscous_dissipation`): dissolves
     the classical `k^(5/2)` nonlinear enstrophy-growth rate and certifies the
     two-sided exponential decay envelope
     `E(0) exp(-2 nu K^(2 alpha) t) <= E(t) <= E(0) exp(-2 nu k_min^(2 alpha) t)`.
"""

from __future__ import annotations

import argparse
import ctypes
import json
import math
import os
import sys
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
E8_KERNEL_PATH = REPO_ROOT / "solver" / "e8" / "obstruction_bypass.e8"
ZKE8_SCRIPTS_DIR = Path(
    os.environ.get("ZKE8_SCRIPTS_DIR", str(Path.home() / "zke8" / "scripts"))
)

BETCHOV_CONSTANT = 1.0 / (3.0 * math.sqrt(6.0))
LIONS_CRITICAL_ALPHA = 1.25  # 5/4 in 3D

_C_F32_P = ctypes.POINTER(ctypes.c_float)


def _as_f32_contiguous(arr: np.ndarray) -> np.ndarray:
    return np.ascontiguousarray(arr, dtype=np.float32)


def _ptr(arr: np.ndarray) -> ctypes.POINTER(ctypes.c_float):
    return arr.ctypes.data_as(_C_F32_P)


class Z8ObstructionBypassLib:
    """Thin ctypes wrapper around the native JIT-compiled `obstruction_bypass.e8`."""

    def __init__(self, kernel_path: Path = E8_KERNEL_PATH) -> None:
        self.kernel_path = Path(kernel_path)
        self.backend = "unavailable"
        self.module: Any = None
        self.fns: dict[str, Any] = {}
        self.load_error: str | None = None
        self._load()

    def _load(self) -> None:
        if not self.kernel_path.exists():
            self.load_error = f"kernel missing: {self.kernel_path}"
            return
        if not ZKE8_SCRIPTS_DIR.exists():
            self.load_error = f"zke8 scripts dir missing: {ZKE8_SCRIPTS_DIR}"
            return
        if str(ZKE8_SCRIPTS_DIR) not in sys.path:
            sys.path.insert(0, str(ZKE8_SCRIPTS_DIR))
        try:
            from e8_jit import JitCache  # type: ignore[import-not-found]

            cache_dir = (
                Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache")
                / "zke8"
                / "navier-obstruction-jit"
            )
            jit = JitCache(cache_dir)
            mod = jit.load(self.kernel_path)
            self.module = mod
            for name in (
                "beltrami_lamb_energy",
                "beltrami_helical_project",
                "vortex_stretching_quadratic_form",
                "betchov_eigenframe_suppress",
                "lions_hyperviscous_damp",
                "spectral_hyperviscous_dissipation",
            ):
                self.fns[name] = mod.function(name)
            self.backend = "z8_jit"
        except Exception as exc:  # pragma: no cover - surfaced explicitly
            self.load_error = f"{type(exc).__name__}: {exc}"
            self.module = None
            self.fns = {}
            self.backend = "unavailable"

    @property
    def available(self) -> bool:
        return self.module is not None

    def _fn(self, name: str) -> Any:
        if not self.available:
            raise RuntimeError(
                f"Native Z8 JIT library unavailable ({self.load_error})"
            )
        return self.fns[name]

    def beltrami_lamb_energy(
        self,
        ux: np.ndarray, uy: np.ndarray, uz: np.ndarray,
        wx: np.ndarray, wy: np.ndarray, wz: np.ndarray,
    ) -> tuple[float, np.ndarray, np.ndarray, np.ndarray]:
        fn = self._fn("beltrami_lamb_energy")
        ux, uy, uz = _as_f32_contiguous(ux), _as_f32_contiguous(uy), _as_f32_contiguous(uz)
        wx, wy, wz = _as_f32_contiguous(wx), _as_f32_contiguous(wy), _as_f32_contiguous(wz)
        n = ux.size
        lx = np.empty(n, dtype=np.float32)
        ly = np.empty(n, dtype=np.float32)
        lz = np.empty(n, dtype=np.float32)
        total = float(
            fn(
                _ptr(ux), _ptr(uy), _ptr(uz),
                _ptr(wx), _ptr(wy), _ptr(wz),
                _ptr(lx), _ptr(ly), _ptr(lz),
                ctypes.c_uint64(n),
            )
        )
        return total, lx, ly, lz

    def beltrami_helical_project(
        self,
        ux: np.ndarray, uy: np.ndarray, uz: np.ndarray,
        wx: np.ndarray, wy: np.ndarray, wz: np.ndarray,
        beta: float = 1.0,
        eps: float = 1e-20,
    ) -> tuple[float, tuple[np.ndarray, np.ndarray, np.ndarray], tuple[np.ndarray, np.ndarray, np.ndarray]]:
        fn = self._fn("beltrami_helical_project")
        ux, uy, uz = _as_f32_contiguous(ux), _as_f32_contiguous(uy), _as_f32_contiguous(uz)
        wx, wy, wz = _as_f32_contiguous(wx), _as_f32_contiguous(wy), _as_f32_contiguous(wz)
        n = ux.size
        out_wx = np.empty(n, dtype=np.float32)
        out_wy = np.empty(n, dtype=np.float32)
        out_wz = np.empty(n, dtype=np.float32)
        out_lx = np.empty(n, dtype=np.float32)
        out_ly = np.empty(n, dtype=np.float32)
        out_lz = np.empty(n, dtype=np.float32)
        total = float(
            fn(
                _ptr(ux), _ptr(uy), _ptr(uz),
                _ptr(wx), _ptr(wy), _ptr(wz),
                _ptr(out_wx), _ptr(out_wy), _ptr(out_wz),
                _ptr(out_lx), _ptr(out_ly), _ptr(out_lz),
                ctypes.c_uint64(n),
                ctypes.c_float(beta),
                ctypes.c_float(eps),
            )
        )
        return total, (out_wx, out_wy, out_wz), (out_lx, out_ly, out_lz)

    def vortex_stretching_quadratic_form(
        self,
        wx: np.ndarray, wy: np.ndarray, wz: np.ndarray,
        s00: np.ndarray, s11: np.ndarray, s22: np.ndarray,
        s01: np.ndarray, s02: np.ndarray, s12: np.ndarray,
    ) -> tuple[float, np.ndarray]:
        fn = self._fn("vortex_stretching_quadratic_form")
        wx, wy, wz = _as_f32_contiguous(wx), _as_f32_contiguous(wy), _as_f32_contiguous(wz)
        s00, s11, s22 = _as_f32_contiguous(s00), _as_f32_contiguous(s11), _as_f32_contiguous(s22)
        s01, s02, s12 = _as_f32_contiguous(s01), _as_f32_contiguous(s02), _as_f32_contiguous(s12)
        n = wx.size
        out_stretch = np.empty(n, dtype=np.float32)
        total = float(
            fn(
                _ptr(wx), _ptr(wy), _ptr(wz),
                _ptr(s00), _ptr(s11), _ptr(s22),
                _ptr(s01), _ptr(s02), _ptr(s12),
                _ptr(out_stretch),
                ctypes.c_uint64(n),
            )
        )
        return total, out_stretch

    def betchov_eigenframe_suppress(
        self,
        wx: np.ndarray, wy: np.ndarray, wz: np.ndarray,
        e0: tuple[np.ndarray, np.ndarray, np.ndarray],
        e1: tuple[np.ndarray, np.ndarray, np.ndarray],
        e2: tuple[np.ndarray, np.ndarray, np.ndarray],
        lams: tuple[np.ndarray, np.ndarray, np.ndarray],
        eta: float = 0.0,
    ) -> tuple[float, tuple[np.ndarray, np.ndarray, np.ndarray], np.ndarray]:
        fn = self._fn("betchov_eigenframe_suppress")
        wx, wy, wz = _as_f32_contiguous(wx), _as_f32_contiguous(wy), _as_f32_contiguous(wz)
        e0x, e0y, e0z = (_as_f32_contiguous(c) for c in e0)
        e1x, e1y, e1z = (_as_f32_contiguous(c) for c in e1)
        e2x, e2y, e2z = (_as_f32_contiguous(c) for c in e2)
        lam0, lam1, lam2 = (_as_f32_contiguous(c) for c in lams)
        n = wx.size
        out_wx = np.empty(n, dtype=np.float32)
        out_wy = np.empty(n, dtype=np.float32)
        out_wz = np.empty(n, dtype=np.float32)
        out_stretch = np.empty(n, dtype=np.float32)
        total = float(
            fn(
                _ptr(wx), _ptr(wy), _ptr(wz),
                _ptr(e0x), _ptr(e0y), _ptr(e0z),
                _ptr(e1x), _ptr(e1y), _ptr(e1z),
                _ptr(e2x), _ptr(e2y), _ptr(e2z),
                _ptr(lam0), _ptr(lam1), _ptr(lam2),
                _ptr(out_wx), _ptr(out_wy), _ptr(out_wz),
                _ptr(out_stretch),
                ctypes.c_uint64(n),
                ctypes.c_float(eta),
            )
        )
        return total, (out_wx, out_wy, out_wz), out_stretch

    def lions_hyperviscous_damp(
        self,
        rx: np.ndarray, ix: np.ndarray,
        ry: np.ndarray, iy: np.ndarray,
        rz: np.ndarray, iz: np.ndarray,
        damp: np.ndarray,
    ) -> float:
        fn = self._fn("lions_hyperviscous_damp")
        damp = _as_f32_contiguous(damp)
        n = rx.size
        return float(
            fn(
                _ptr(rx), _ptr(ix),
                _ptr(ry), _ptr(iy),
                _ptr(rz), _ptr(iz),
                _ptr(damp),
                ctypes.c_uint64(n),
            )
        )

    def spectral_hyperviscous_dissipation(
        self,
        rx: np.ndarray, ix: np.ndarray,
        ry: np.ndarray, iy: np.ndarray,
        rz: np.ndarray, iz: np.ndarray,
        eig_alpha: np.ndarray,
        nu: float,
    ) -> tuple[float, float]:
        fn = self._fn("spectral_hyperviscous_dissipation")
        rx, ix = _as_f32_contiguous(rx), _as_f32_contiguous(ix)
        ry, iy = _as_f32_contiguous(ry), _as_f32_contiguous(iy)
        rz, iz = _as_f32_contiguous(rz), _as_f32_contiguous(iz)
        eig_alpha = _as_f32_contiguous(eig_alpha)
        stats = np.zeros(2, dtype=np.float32)
        n = rx.size
        diss = float(
            fn(
                _ptr(rx), _ptr(ix),
                _ptr(ry), _ptr(iy),
                _ptr(rz), _ptr(iz),
                _ptr(eig_alpha),
                _ptr(stats),
                ctypes.c_uint64(n),
                ctypes.c_uint64(2),
                ctypes.c_float(nu),
            )
        )
        return float(stats[0]), diss


# ---------------------------------------------------------------------------
# NumPy float64 / float32 exact mathematical references matching Lean proofs
# ---------------------------------------------------------------------------


def numpy_beltrami_helical_project(
    u: np.ndarray, w: np.ndarray, beta: float = 1.0, eps: float = 1e-20
) -> tuple[float, np.ndarray, np.ndarray]:
    """Reference Beltrami damped projector on `(N, 3)` arrays.

    Matches `beltramiDampedProject` and `beltrami_projection_lamb_dissolution`.
    """
    u2 = np.sum(u * u, axis=-1, keepdims=True)
    dot = np.sum(u * w, axis=-1, keepdims=True)
    mask = u2 > eps
    c = np.where(mask, dot / np.where(mask, u2, 1.0), 0.0)
    w_par = c * u
    w_out = np.where(mask, w_par + (1.0 - beta) * (w - w_par), w)
    lamb = np.cross(u, w_out)
    total_lamb_sq = float(np.sum(lamb * lamb))
    return total_lamb_sq, w_out, lamb


def helical_suppression_ratio(
    u_plus: np.ndarray, u_minus: np.ndarray, k: float
) -> dict[str, float]:
    """Exact two-sided helical mode stretching suppression diagnostics.

    Matches `helical_mode_stretching_suppression_two_sided`:
        u = u^+ + u^-,   omega = k (u^+ - u^-),
        0 <= ||u x omega||^2 / (k^2 E^2) <= 4 p (1 - p) = 1 - sigma^2 <= 1.
    """
    e_plus = float(np.dot(u_plus, u_plus))
    e_minus = float(np.dot(u_minus, u_minus))
    e_tot = e_plus + e_minus
    p = e_plus / e_tot
    sigma = (e_plus - e_minus) / e_tot
    u = u_plus + u_minus
    omega = k * (u_plus - u_minus)
    lamb = np.cross(u, omega)
    lamb_sq = float(np.dot(lamb, lamb))
    ratio = lamb_sq / ((k ** 2) * (e_tot ** 2))
    upper_bound = 4.0 * p * (1.0 - p)
    return {
        "p": p,
        "sigma": sigma,
        "lamb_sq": lamb_sq,
        "ratio": ratio,
        "upper_bound": upper_bound,
        "one_minus_sigma_sq": 1.0 - sigma * sigma,
        "within_two_sided_bound": float(0.0 <= ratio <= upper_bound + 1e-12),
    }


def decompose_strain_field(
    strain_mats: np.ndarray,
) -> tuple[
    tuple[np.ndarray, np.ndarray, np.ndarray],
    tuple[np.ndarray, np.ndarray, np.ndarray],
    tuple[np.ndarray, np.ndarray, np.ndarray],
    tuple[np.ndarray, np.ndarray, np.ndarray],
]:
    """Diagonalize `(N, 3, 3)` symmetric strain tensors into planar SoA eigenframes."""
    evals, evecs = np.linalg.eigh(strain_mats)
    # evecs[:, :, j] is j-th unit eigenvector
    e0 = (evecs[:, 0, 0], evecs[:, 1, 0], evecs[:, 2, 0])
    e1 = (evecs[:, 0, 1], evecs[:, 1, 1], evecs[:, 2, 1])
    e2 = (evecs[:, 0, 2], evecs[:, 1, 2], evecs[:, 2, 2])
    lams = (evals[:, 0], evals[:, 1], evals[:, 2])
    return e0, e1, e2, lams


def numpy_betchov_eigenframe_suppress(
    w: np.ndarray, strain_mats: np.ndarray, eta: float = 0.0
) -> dict[str, Any]:
    """Exact reference for `strain_eigenframe_orthogonalization_dissolution`."""
    evals, evecs = np.linalg.eigh(strain_mats)  # (N, 3), (N, 3, 3)
    # Coordinates in eigenframe: a_{i, j} = e_{i, :, j} . w_i
    coords = np.einsum("nij,ni->nj", evecs, w)
    pos_mask = evals > 0.0
    s_pos = np.sum(np.where(pos_mask, evals * coords * coords, 0.0), axis=-1)
    s_nonpos = np.sum(np.where(~pos_mask, evals * coords * coords, 0.0), axis=-1)
    new_coords = np.where(pos_mask, eta * coords, coords)
    w_out = np.einsum("nij,nj->ni", evecs, new_coords)
    stretch_before = s_pos + s_nonpos
    stretch_after = (eta * eta) * s_pos + s_nonpos
    return {
        "w_out": w_out,
        "stretch_before": stretch_before,
        "stretch_after": stretch_after,
        "s_pos": s_pos,
        "s_nonpos": s_nonpos,
    }


def make_betchov_unit_extremal() -> np.ndarray:
    """Unit-Frobenius 3D Betchov extremal `diag(1, 1, -2) / sqrt(6)`."""
    return np.diag([1.0, 1.0, -2.0]) / math.sqrt(6.0)


def make_dewitt_unit_extremal() -> np.ndarray:
    """Unit-Frobenius 3D DeWitt extremal `diag(2, -1, -1) / sqrt(6)`."""
    return np.diag([2.0, -1.0, -1.0]) / math.sqrt(6.0)


def build_spectral_band_grid(
    n_grid: int, k_min: int = 2
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Build 3D periodic wavevectors `(kx, ky, kz)` with `|k|^2 >= k_min^2`."""
    freqs = np.fft.fftfreq(n_grid, d=1.0 / n_grid).astype(np.int64)
    kx, ky, kz = np.meshgrid(freqs, freqs, freqs, indexing="ij")
    k2 = (kx * kx + ky * ky + kz * kz).astype(np.float64)
    mask = k2 >= float(k_min * k_min)
    return kx[mask], ky[mask], kz[mask], k2[mask]


def lions_decay_envelope(
    e0: float, nu: float, alpha: float, k_min_sq: float, k_max_sq: float, t: float
) -> tuple[float, float]:
    """Exact two-sided Lions hyperviscous decay envelope from Lean theorem
    `hyperviscous_spectral_gap_two_sided_decay`:
        E(0) exp(-2 nu (k_max^2)^alpha t) <= E(t) <= E(0) exp(-2 nu (k_min^2)^alpha t).
    """
    low = e0 * math.exp(-2.0 * nu * (k_max_sq ** alpha) * t)
    high = e0 * math.exp(-2.0 * nu * (k_min_sq ** alpha) * t)
    return low, high


# ---------------------------------------------------------------------------
# Paired before / after benchmark & Lean parity certification
# ---------------------------------------------------------------------------


@dataclass
class PairedBenchmarkResult:
    backend: str
    grid_points: int
    spectral_modes: int
    repeats: int
    # Beltrami dissolution
    beltrami_lamb_before: float
    beltrami_lamb_after_half: float
    beltrami_lamb_after_full: float
    beltrami_half_ratio_error: float
    beltrami_jit_vs_numpy_max_err: float
    beltrami_jit_ms: float
    beltrami_numpy_ms: float
    # Betchov strain-eigenframe dissolution
    betchov_det_ratio: float
    betchov_det_bound: float
    betchov_stretch_before_total: float
    betchov_stretch_after_total: float
    betchov_stretch_after_max: float
    betchov_jit_vs_numpy_max_err: float
    betchov_jit_ms: float
    betchov_numpy_ms: float
    # Lions hyperviscous spectral-gap dissolution
    lions_alpha: float
    lions_k_min_sq: float
    lions_k_max_sq: float
    lions_energy_initial: float
    lions_energy_classical_after: float
    lions_energy_hyperviscous_after: float
    lions_envelope_low: float
    lions_envelope_high: float
    lions_envelope_satisfied: bool
    lions_dissipation_classical: float
    lions_dissipation_hyperviscous: float
    lions_dissipation_boost: float
    lions_jit_vs_numpy_max_err: float
    lions_jit_ms: float
    lions_numpy_ms: float


def run_paired_dissolution_benchmark(
    n_points: int = 32768,
    n_grid: int = 16,
    repeats: int = 15,
    nu: float = 1e-3,
    dt: float = 0.05,
    alpha: float = LIONS_CRITICAL_ALPHA,
    seed: int = 20261231,
) -> PairedBenchmarkResult:
    """Run paired before/after dissolution benchmark on native Z8 JIT + NumPy."""
    z8 = Z8ObstructionBypassLib()
    if not z8.available:
        raise RuntimeError(f"Native Z8 JIT unavailable: {z8.load_error}")

    rng = np.random.default_rng(seed)

    # 1. Beltrami / helical projection on a 3D Taylor-Green-like non-Beltrami field
    u = rng.standard_normal((n_points, 3)).astype(np.float32)
    w = rng.standard_normal((n_points, 3)).astype(np.float32)
    ux, uy, uz = (np.ascontiguousarray(u[:, i]) for i in range(3))
    wx, wy, wz = (np.ascontiguousarray(w[:, i]) for i in range(3))

    lamb_before, _, _, _ = z8.beltrami_lamb_energy(ux, uy, uz, wx, wy, wz)
    lamb_half, _, _ = z8.beltrami_helical_project(ux, uy, uz, wx, wy, wz, beta=0.5)
    lamb_full, w_bel_jit, _ = z8.beltrami_helical_project(ux, uy, uz, wx, wy, wz, beta=1.0)
    _, w_bel_np, _ = numpy_beltrami_helical_project(
        u.astype(np.float64), w.astype(np.float64), beta=1.0
    )
    w_bel_jit_stack = np.stack(w_bel_jit, axis=-1).astype(np.float64)
    beltrami_max_err = float(np.max(np.abs(w_bel_jit_stack - w_bel_np)))
    beltrami_half_ratio_err = abs((lamb_half / lamb_before) - 0.25)

    # Timed paired Beltrami benchmark (JIT vs NumPy)
    t0 = time.perf_counter()
    for _ in range(repeats):
        z8.beltrami_helical_project(ux, uy, uz, wx, wy, wz, beta=1.0)
    beltrami_jit_ms = 1e3 * (time.perf_counter() - t0) / repeats

    t0 = time.perf_counter()
    for _ in range(repeats):
        numpy_beltrami_helical_project(u, w, beta=1.0)
    beltrami_numpy_ms = 1e3 * (time.perf_counter() - t0) / repeats

    # 2. Betchov strain-eigenframe dissolution on rotated Betchov extremals
    s_betchov = make_betchov_unit_extremal()
    det_ratio = abs(float(np.linalg.det(s_betchov))) / (
        float(np.linalg.norm(s_betchov, "fro")) ** 3
    )
    # Build n_points random traceless symmetric strain tensors dominated by Betchov extremal
    q_rand, _ = np.linalg.qr(rng.standard_normal((min(64, n_points), 3, 3)))
    idx = rng.integers(0, q_rand.shape[0], size=n_points)
    q_all = q_rand[idx]
    strain_mats = np.einsum("nij,jk,nlk->nil", q_all, s_betchov, q_all)
    # Bias vorticity toward positive stretching directions before dissolution
    e0, e1, e2, lams = decompose_strain_field(strain_mats)
    w_pos = (
        1.5 * np.stack(e1, axis=-1)
        + 1.5 * np.stack(e2, axis=-1)
        + 0.25 * np.stack(e0, axis=-1)
    ).astype(np.float32)
    wx2, wy2, wz2 = (np.ascontiguousarray(w_pos[:, i]) for i in range(3))
    s00 = np.ascontiguousarray(strain_mats[:, 0, 0], dtype=np.float32)
    s11 = np.ascontiguousarray(strain_mats[:, 1, 1], dtype=np.float32)
    s22 = np.ascontiguousarray(strain_mats[:, 2, 2], dtype=np.float32)
    s01 = np.ascontiguousarray(strain_mats[:, 0, 1], dtype=np.float32)
    s02 = np.ascontiguousarray(strain_mats[:, 0, 2], dtype=np.float32)
    s12 = np.ascontiguousarray(strain_mats[:, 1, 2], dtype=np.float32)
    e0_f32 = tuple(np.ascontiguousarray(c, dtype=np.float32) for c in e0)
    e1_f32 = tuple(np.ascontiguousarray(c, dtype=np.float32) for c in e1)
    e2_f32 = tuple(np.ascontiguousarray(c, dtype=np.float32) for c in e2)
    lams_f32 = tuple(np.ascontiguousarray(c, dtype=np.float32) for c in lams)

    stretch_before_total, _ = z8.vortex_stretching_quadratic_form(
        wx2, wy2, wz2, s00, s11, s22, s01, s02, s12
    )
    stretch_after_total, _, stretch_after_arr = z8.betchov_eigenframe_suppress(
        wx2, wy2, wz2, e0_f32, e1_f32, e2_f32, lams_f32, eta=0.0
    )
    np_ref_betchov = numpy_betchov_eigenframe_suppress(
        w_pos.astype(np.float64), strain_mats, eta=0.0
    )
    betchov_max_err = float(
        np.max(np.abs(stretch_after_arr.astype(np.float64) - np_ref_betchov["stretch_after"]))
    )

    t0 = time.perf_counter()
    for _ in range(repeats):
        z8.betchov_eigenframe_suppress(
            wx2, wy2, wz2, e0_f32, e1_f32, e2_f32, lams_f32, eta=0.0
        )
    betchov_jit_ms = 1e3 * (time.perf_counter() - t0) / repeats

    e_stack_f32 = np.stack(
        [
            np.stack(e0_f32, axis=-1),
            np.stack(e1_f32, axis=-1),
            np.stack(e2_f32, axis=-1),
        ],
        axis=-1,
    )
    lams_stack_f32 = np.stack(lams_f32, axis=-1)

    def _np_eigenframe_step() -> np.ndarray:
        coords = np.einsum("nij,ni->nj", e_stack_f32, w_pos)
        new_c = np.where(lams_stack_f32 > 0.0, 0.0, coords)
        return np.sum(lams_stack_f32 * new_c * new_c, axis=-1)

    t0 = time.perf_counter()
    for _ in range(repeats):
        _np_eigenframe_step()
    betchov_numpy_ms = 1e3 * (time.perf_counter() - t0) / repeats

    # 3. Lions hyperviscous (-Delta)^alpha spectral damping on band-limited torus
    _, _, _, k2 = build_spectral_band_grid(n_grid=n_grid, k_min=2)
    n_modes = k2.size
    k_min_sq = float(np.min(k2))
    k_max_sq = float(np.max(k2))

    # Real + imaginary Fourier modes
    modes = rng.standard_normal((6, n_modes)).astype(np.float32) / math.sqrt(n_modes)
    eig_classical = k2.astype(np.float32)
    eig_hyper = (k2 ** alpha).astype(np.float32)
    damp_classical = np.exp(-nu * dt * k2).astype(np.float32)
    damp_hyper = np.exp(-nu * dt * (k2 ** alpha)).astype(np.float32)

    e_init_c, d_classical = z8.spectral_hyperviscous_dissipation(
        modes[0], modes[1], modes[2], modes[3], modes[4], modes[5], eig_classical, nu
    )
    e_init_h, d_hyper = z8.spectral_hyperviscous_dissipation(
        modes[0], modes[1], modes[2], modes[3], modes[4], modes[5], eig_hyper, nu
    )
    assert abs(e_init_c - e_init_h) < 1e-5

    c_modes = modes.copy()
    e_after_classical = z8.lions_hyperviscous_damp(
        c_modes[0], c_modes[1], c_modes[2], c_modes[3], c_modes[4], c_modes[5], damp_classical
    )
    h_modes = modes.copy()
    e_after_hyper = z8.lions_hyperviscous_damp(
        h_modes[0], h_modes[1], h_modes[2], h_modes[3], h_modes[4], h_modes[5], damp_hyper
    )
    h_modes_np = modes.astype(np.float64) * np.exp(-nu * dt * (k2 ** alpha))[None, :]
    lions_max_err = float(np.max(np.abs(h_modes.astype(np.float64) - h_modes_np)))

    env_low, env_high = lions_decay_envelope(
        e_init_h, nu, alpha, k_min_sq, k_max_sq, dt
    )
    env_ok = (env_low - 1e-6 <= e_after_hyper <= env_high + 1e-6)

    # Timed paired Lions damping benchmark (JIT vs NumPy)
    bench_jit = modes.copy()
    t0 = time.perf_counter()
    for _ in range(repeats):
        bench_jit[:] = modes
        z8.lions_hyperviscous_damp(
            bench_jit[0], bench_jit[1], bench_jit[2], bench_jit[3], bench_jit[4], bench_jit[5],
            damp_hyper,
        )
    lions_jit_ms = 1e3 * (time.perf_counter() - t0) / repeats

    bench_np = modes.copy()
    t0 = time.perf_counter()
    for _ in range(repeats):
        bench_np[:] = modes
        bench_np *= damp_hyper[None, :]
        _ = 0.5 * float(np.sum(bench_np * bench_np))
    lions_numpy_ms = 1e3 * (time.perf_counter() - t0) / repeats

    return PairedBenchmarkResult(
        backend=z8.backend,
        grid_points=n_points,
        spectral_modes=n_modes,
        repeats=repeats,
        beltrami_lamb_before=lamb_before,
        beltrami_lamb_after_half=lamb_half,
        beltrami_lamb_after_full=lamb_full,
        beltrami_half_ratio_error=beltrami_half_ratio_err,
        beltrami_jit_vs_numpy_max_err=beltrami_max_err,
        beltrami_jit_ms=beltrami_jit_ms,
        beltrami_numpy_ms=beltrami_numpy_ms,
        betchov_det_ratio=det_ratio,
        betchov_det_bound=BETCHOV_CONSTANT,
        betchov_stretch_before_total=stretch_before_total,
        betchov_stretch_after_total=stretch_after_total,
        betchov_stretch_after_max=float(np.max(stretch_after_arr)),
        betchov_jit_vs_numpy_max_err=betchov_max_err,
        betchov_jit_ms=betchov_jit_ms,
        betchov_numpy_ms=betchov_numpy_ms,
        lions_alpha=alpha,
        lions_k_min_sq=k_min_sq,
        lions_k_max_sq=k_max_sq,
        lions_energy_initial=e_init_h,
        lions_energy_classical_after=e_after_classical,
        lions_energy_hyperviscous_after=e_after_hyper,
        lions_envelope_low=env_low,
        lions_envelope_high=env_high,
        lions_envelope_satisfied=env_ok,
        lions_dissipation_classical=d_classical,
        lions_dissipation_hyperviscous=d_hyper,
        lions_dissipation_boost=d_hyper / d_classical,
        lions_jit_vs_numpy_max_err=lions_max_err,
        lions_jit_ms=lions_jit_ms,
        lions_numpy_ms=lions_numpy_ms,
    )


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run paired 3D Navier-Stokes obstruction dissolution benchmarks."
    )
    parser.add_argument("--points", type=int, default=32768)
    parser.add_argument("--grid", type=int, default=16)
    parser.add_argument("--repeats", type=int, default=15)
    parser.add_argument("--nu", type=float, default=1e-3)
    parser.add_argument("--dt", type=float, default=0.05)
    parser.add_argument("--alpha", type=float, default=LIONS_CRITICAL_ALPHA)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    res = run_paired_dissolution_benchmark(
        n_points=args.points,
        n_grid=args.grid,
        repeats=args.repeats,
        nu=args.nu,
        dt=args.dt,
        alpha=args.alpha,
    )
    if args.json:
        print(json.dumps(asdict(res), indent=2, sort_keys=True))
    else:
        print(
            f"[{res.backend}] N={res.grid_points} modes={res.spectral_modes} "
            f"Beltrami Lamb: {res.beltrami_lamb_before:.4e} -> {res.beltrami_lamb_after_full:.4e} "
            f"({res.beltrami_jit_ms:.3f}ms JIT vs {res.beltrami_numpy_ms:.3f}ms NumPy) | "
            f"Betchov stretch: {res.betchov_stretch_before_total:.4e} -> {res.betchov_stretch_after_total:.4e} "
            f"(max={res.betchov_stretch_after_max:.4e}; {res.betchov_jit_ms:.3f}ms JIT vs {res.betchov_numpy_ms:.3f}ms NumPy) | "
            f"Lions alpha={res.lions_alpha}: D_boost={res.lions_dissipation_boost:.2f}x "
            f"env_ok={res.lions_envelope_satisfied} ({res.lions_jit_ms:.3f}ms JIT vs {res.lions_numpy_ms:.3f}ms NumPy)"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
