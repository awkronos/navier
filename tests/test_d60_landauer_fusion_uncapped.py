"""Directive 60 & 61 verification: uncapped Z8 JIT + multi-core GCD C +
Apple Metal GPU + Landauer-optimal fused spectral/diagnostic/Torus kernels.
"""

from __future__ import annotations

import math
from pathlib import Path
import sys

import numpy as np
import pytest

_REPO_ROOT = Path(__file__).resolve().parents[1]
_SCRIPTS = _REPO_ROOT / "scripts"
if str(_SCRIPTS) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS))

import z8_navier_bridge as br  # noqa: E402


def _taylor_green_fields(n: int = 32):
    coords = np.linspace(0.0, 2.0 * np.pi, n, endpoint=False)
    x, y, z = np.meshgrid(coords, coords, coords, indexing="ij")
    sx, cx = np.sin(x), np.cos(x)
    sy, cy = np.sin(y), np.cos(y)
    sz, cz = np.sin(z), np.cos(z)

    u = np.stack([sx * cy * cz, -cx * sy * cz, np.zeros_like(x)], axis=0)
    # Vorticity + nontrivial symmetric strain (including shear perturbation)
    omega = np.stack([-cx * sy * sz, -sx * cy * sz, 2.0 * sx * sy * cz], axis=0)
    strain = np.stack(
        [
            cx * cy * cz,
            -cx * cy * cz,
            0.05 * sx * sy * sz,
            0.25 * sx * sy * cz,
            -0.5 * sx * cy * sz,
            0.5 * cx * sy * sz,
        ],
        axis=0,
    )
    return u, omega, strain


def test_torus_protocol_and_uncapped_carriers():
    assert br.TORUS_PROTOCOL == "z8.multisensory-hopf-exptime/1"
    assert br.TORUS_SLOT_LIMIT is None
    assert br.TORUS_RESIDENT_SLOTS == 16
    assert br.TORUS_FREY_SLICE == (12, 16)

    assert math.isclose(br.torus_carrier_frequency("e"), math.e, rel_tol=1e-15)
    assert math.isclose(br.torus_carrier_frequency("pi"), math.pi, rel_tol=1e-15)
    assert math.isclose(br.torus_carrier_frequency("odd_zeta", order=3), 1.2020569031595942, rel_tol=1e-12)
    assert math.isclose(br.torus_carrier_frequency("odd_zeta", order=5), 1.0369277551433699, rel_tol=1e-12)
    assert math.isclose(br.torus_carrier_frequency("odd_zeta", order=7), 1.0083492773819228, rel_tol=1e-12)
    # Uncapped high odd zeta orders and large primes
    z15 = br.torus_carrier_frequency("odd_zeta", order=15)
    assert 1.0 + 2.0**-15 <= z15 < 1.0 + 2.0**-14
    z99 = br.torus_carrier_frequency("odd_zeta", order=99)
    assert math.isfinite(z99) and z99 >= 1.0
    assert math.isclose(br.torus_carrier_frequency("prime_log", prime=104729), math.log(104729.0), rel_tol=1e-15)

    with pytest.raises(ValueError):
        br.torus_carrier_frequency("odd_zeta", order=4)
    with pytest.raises(ValueError):
        br.torus_carrier_frequency("prime_log", prime=15)


def test_torus_fused_multispectral_weld_parity_all_backends():
    rng = np.random.default_rng(20261231)
    n_modes = 4096  # far beyond 16 resident slots (uncapped logical modes)
    amps = rng.standard_normal(n_modes) + 1j * rng.standard_normal(n_modes)
    lam = np.abs(rng.standard_normal(n_modes)) + 0.1
    weights = np.abs(rng.standard_normal(n_modes)) + 0.5
    ghost_mask = np.zeros(n_modes, dtype=np.float64)
    ghost_mask[32::17] = 1.0

    ref = br.torus_spectral_heat_step(
        amps, lam, 0.05, weights=weights, ghost_mask=ghost_mask, backend="numpy"
    )
    assert ref["protocol"] == "z8.multisensory-hopf-exptime/1"
    assert ref["slot_limit"] is None
    assert ref["logical_modes"] == n_modes
    assert ref["ghost_blindspot_energy"] > 0.0
    assert ref["frey_slot_energy"] > 0.0
    assert ref["cbf_safe"]
    assert ref["envelope_satisfied"]

    status = br.bridge_status()
    backends = ["c_kernel"] if status["c_kernel_available"] else []
    if status["z8_jit_available"]:
        backends.append("z8_jit")
    if status["metal_available"]:
        backends.append("metal")

    for bk in backends:
        got = br.torus_spectral_heat_step(
            amps, lam, 0.05, weights=weights, ghost_mask=ghost_mask, backend=bk
        )
        tol = 1e-12 if bk == "c_kernel" else 2e-4
        assert got["backend"] == bk
        assert np.allclose(got["damped"], ref["damped"], rtol=tol, atol=tol)
        assert math.isclose(got["energy_before"], ref["energy_before"], rel_tol=tol)
        assert math.isclose(got["energy_after"], ref["energy_after"], rel_tol=tol)
        assert math.isclose(got["frey_slot_energy"], ref["frey_slot_energy"], rel_tol=tol)
        assert math.isclose(got["ghost_blindspot_energy"], ref["ghost_blindspot_energy"], rel_tol=tol)
        assert got["cbf_safe"]


def test_dewitt_betchov_l1_tiled_and_gpu_parity():
    _, omega, strain = _taylor_green_fields(32)
    ref64 = br.dewitt_betchov_diagnostics(omega, strain, backend="numpy", precision="f64")
    ref32 = br.dewitt_betchov_diagnostics(omega, strain, backend="numpy", precision="f32")
    assert ref64["dewitt_bound_satisfied"]
    assert ref64["betchov_bound_satisfied"]

    status = br.bridge_status()
    if status["c_kernel_available"]:
        got_c64 = br.dewitt_betchov_diagnostics(omega, strain, backend="c_kernel", precision="f64")
        assert np.max(np.abs(got_c64["stretch"] - ref64["stretch"])) < 1e-12
        assert np.max(np.abs(got_c64["eff"] - ref64["eff"])) < 1e-12
        assert np.max(np.abs(got_c64["betchov"] - ref64["betchov"])) < 1e-12
        assert math.isclose(got_c64["enstrophy"], ref64["enstrophy"], rel_tol=1e-12)

    for bk in ("z8_jit", "metal"):
        if not status[f"{bk}_available"]:
            continue
        got_full = br.dewitt_betchov_diagnostics(
            omega, strain, backend=bk, precision="f32", return_fields=True
        )
        got_sum = br.dewitt_betchov_diagnostics(
            omega, strain, backend=bk, precision="f32", return_fields=False
        )
        assert got_full["backend"] == bk
        assert got_sum["backend"] == bk
        assert np.max(np.abs(got_full["stretch"] - ref32["stretch"])) < 1e-4
        assert np.max(np.abs(got_full["eff"] - ref32["eff"])) < 2e-4
        assert np.max(np.abs(got_full["betchov"] - ref32["betchov"])) < 2e-4
        assert math.isclose(got_full["enstrophy"], ref32["enstrophy"], rel_tol=1e-4)
        assert math.isclose(got_sum["enstrophy"], ref32["enstrophy"], rel_tol=1e-4)
        assert math.isclose(got_sum["max_stretching_efficiency"], ref32["max_stretching_efficiency"], rel_tol=2e-4)


def test_lamb_and_rotational_cross_parity():
    u, omega, _ = _taylor_green_fields(32)
    ref_l = br.lamb_vector_batch(u, omega, backend="numpy", precision="f32")
    ref_c = br.rotational_cross_batch(u, omega, backend="numpy", precision="f32")
    status = br.bridge_status()
    for bk in ("c_kernel", "z8_jit", "metal"):
        if not status[f"{bk}_available"]:
            continue
        got_l = br.lamb_vector_batch(u, omega, backend=bk, precision="f32")
        got_c = br.rotational_cross_batch(u, omega, backend=bk, precision="f32")
        assert np.max(np.abs(got_l["lamb"] - ref_l["lamb"])) < 1e-5
        assert np.max(np.abs(got_c["cross"] - ref_c["cross"])) < 1e-5


def test_fused_spectral_leray_dissipate_parity_and_landauer():
    n = 32
    rng = np.random.default_rng(6061)
    vhat = rng.standard_normal((3, n, n, n // 2 + 1)) + 1j * rng.standard_normal((3, n, n, n // 2 + 1))
    k1 = np.fft.fftfreq(n, d=1.0 / n)
    kz1 = np.fft.rfftfreq(n, d=1.0 / n)
    kx, ky, kz = np.meshgrid(k1, k1, kz1, indexing="ij")
    k2 = kx**2 + ky**2 + kz**2
    inv_k2 = np.where(k2 > 0.0, 1.0 / np.where(k2 > 0.0, k2, 1.0), 0.0)
    decay = np.exp(-0.05 * 0.01 * k2)
    cut = n // 3
    mask = ((np.abs(kx) <= cut) & (np.abs(ky) <= cut) & (np.abs(kz) <= cut)).astype(np.float64)

    ref64 = br.fused_spectral_leray_dissipate(
        vhat, kx, ky, kz, inv_k2, decay, mask, backend="numpy", precision="f64"
    )
    ref32 = br.fused_spectral_leray_dissipate(
        vhat, kx, ky, kz, inv_k2, decay, mask, backend="numpy", precision="f32"
    )
    assert ref64["max_divergence"] < 1e-11
    assert ref64["landauer"]["landauer_bit_reduction_pct"] == pytest.approx(62.5, abs=1e-6)
    assert ref64["landauer"]["arithmetic_intensity_gain"] > 2.5

    status = br.bridge_status()
    if status["c_kernel_available"]:
        got_c64 = br.fused_spectral_leray_dissipate(
            vhat, kx, ky, kz, inv_k2, decay, mask, backend="c_kernel", precision="f64"
        )
        assert np.max(np.abs(got_c64["vhat"] - ref64["vhat"])) < 1e-12
        assert math.isclose(got_c64["sum_energy_sq"], ref64["sum_energy_sq"], rel_tol=1e-12)
        assert math.isclose(got_c64["sum_enstrophy_sq"], ref64["sum_enstrophy_sq"], rel_tol=1e-12)
        assert math.isclose(got_c64["sum_palinstrophy_sq"], ref64["sum_palinstrophy_sq"], rel_tol=1e-12)
        assert got_c64["max_divergence"] < 1e-11

    for bk in ("c_kernel", "z8_jit", "metal"):
        if not status[f"{bk}_available"]:
            continue
        got32 = br.fused_spectral_leray_dissipate(
            vhat, kx, ky, kz, inv_k2, decay, mask, backend=bk, precision="f32"
        )
        assert got32["backend"] == bk
        assert np.max(np.abs(got32["vhat"] - ref32["vhat"])) < 1e-4
        assert math.isclose(got32["sum_energy_sq"], ref32["sum_energy_sq"], rel_tol=2e-4)
        assert math.isclose(got32["sum_enstrophy_sq"], ref32["sum_enstrophy_sq"], rel_tol=2e-4)
        assert math.isclose(got32["sum_palinstrophy_sq"], ref32["sum_palinstrophy_sq"], rel_tol=2e-4)
        assert got32["max_divergence"] < 1e-3
