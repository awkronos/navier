"""Unit and differential equivalence tests for Z8 JIT + C + NumPy Navier-Stokes
DeWitt-Betchov, Lamb-vector, and Osgood/Leray blow-up monitor kernels.
"""

from __future__ import annotations

import json
import math
import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "scripts"
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

try:
    import numpy as np
    import pytest

    import navier_spectral_core as core  # noqa: E402
    import z8_navier_bridge as bridge  # noqa: E402
except ImportError as exc:
    raise unittest.SkipTest(f"solver stack unavailable: {exc}") from exc


def _evolved_taylor_green(n: int = 32, steps: int = 3, dt: float = 0.01, nu: float = 0.05):
    sp = core.spectral(n)
    vhat = core.leray(core.forward(core.taylor_green_field(n)), sp)
    vhat = core.evolve(vhat, sp, nu, dt, steps, True)
    u = np.ascontiguousarray(core.inverse(vhat, n))
    omega, strain, _ = bridge.spectral_vorticity_and_strain(vhat, sp, backend="numpy")
    return sp, vhat, u, omega, strain


def test_e8_kernels_lint_clean():
    zke8_root = Path(os.environ.get("ZKE8_ROOT") or Path.home() / "zke8").expanduser().resolve()
    lint_script = zke8_root / "scripts" / "e8_lint.py"
    if not lint_script.is_file():
        pytest.skip(f"e8_lint.py not found at {lint_script}")
    e8_src = SCRIPTS / "z8_navier_kernels.e8"
    assert e8_src.is_file()
    proc = subprocess.run(
        [sys.executable, str(lint_script), str(e8_src)],
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    assert proc.returncode == 0, f"e8_lint failed:\n{proc.stdout}\n{proc.stderr}"
    payload = json.loads(proc.stdout.strip().splitlines()[-1])
    assert payload["verdict"] == "clean"
    assert payload["clean_claim"] is True
    assert payload["findings"] == 0


def test_bridge_status_honest_reporting_and_refusal(monkeypatch):
    status = bridge.bridge_status()
    assert status["default_f32_backend"] in {"z8_jit", "c_kernel", "numpy"}
    assert status["default_f64_backend"] in {"c_kernel", "numpy"}
    assert Path(status["e8_source"]).is_file()
    assert Path(status["c_source"]).is_file()

    # z8_jit is strictly f32; f64 request must fail explicitly.
    with pytest.raises(ValueError, match="f32"):
        bridge.dewitt_betchov_diagnostics(
            np.zeros((3, 2, 2, 2)),
            np.zeros((6, 2, 2, 2)),
            backend="z8_jit",
            precision="f64",
        )

    # Disabling Z8 via env must cause explicit refusal, never silent faking.
    monkeypatch.setenv("NAVIER_Z8_DISABLE", "1")
    disabled_status = bridge.bridge_status(force_reload_z8=True)
    assert disabled_status["z8_jit_available"] is False
    assert disabled_status["z8_jit_reason"] == "disabled_by_env"
    assert disabled_status["default_f32_backend"] != "z8_jit"

    with pytest.raises(RuntimeError, match="z8_jit"):
        bridge.dewitt_betchov_diagnostics(
            np.zeros((3, 2, 2, 2), dtype=np.float32),
            np.zeros((6, 2, 2, 2), dtype=np.float32),
            backend="z8_jit",
            precision="f32",
        )

    auto_res = bridge.dewitt_betchov_diagnostics(
        np.zeros((3, 2, 2, 2), dtype=np.float32),
        np.zeros((6, 2, 2, 2), dtype=np.float32),
        backend="auto",
        precision="f32",
    )
    assert auto_res["backend"] in {"c_kernel", "numpy"}

    # Restore state after monkeypatch cleanup
    monkeypatch.delenv("NAVIER_Z8_DISABLE", raising=False)
    bridge.bridge_status(force_reload_z8=True)


def test_dewitt_betchov_analytic_sharp_saturation_and_traceless_invariance():
    # Axisymmetric extensional strain D = diag(2, -1, -1) + isotropic shift 5*I:
    #   |D|_F = sqrt(6)
    #   tr(D^3) = 8 - 1 - 1 = 6 = 3 * det(D) => |tr(D^3)| / |D|_F^3 = 1/sqrt(6)
    #   omega = (3, 0, 0) => omega^T D omega = 18 => eff = 18 / (9 * sqrt(6)) = sqrt(2/3)
    shape = (4, 4, 4)
    omega = np.zeros((3, *shape), dtype=np.float64)
    omega[0] = 3.0
    strain = np.zeros((6, *shape), dtype=np.float64)
    strain[0] = 2.0 + 5.0
    strain[1] = -1.0 + 5.0
    strain[2] = -1.0 + 5.0

    status = bridge.bridge_status()
    cases: list[tuple[str, str, float]] = [("numpy", "f64", 1e-13), ("numpy", "f32", 1e-6)]
    if status["c_kernel_available"]:
        cases.extend([("c_kernel", "f64", 1e-13), ("c_kernel", "f32", 1e-6)])
    if status["z8_jit_available"]:
        cases.append(("z8_jit", "f32", 1e-6))

    for backend, precision, tol in cases:
        res = bridge.dewitt_betchov_diagnostics(
            omega, strain, backend=backend, precision=precision, return_fields=True
        )
        assert res["backend"] == backend
        assert res["dewitt_bound_satisfied"] is True
        assert res["betchov_bound_satisfied"] is True
        assert abs(res["max_stretching_efficiency"] - bridge.DEWITT_CEILING) < tol
        assert abs(res["max_betchov_ratio"] - bridge.BETCHOV_CEILING) < tol
        assert abs(res["max_strain_frob"] - math.sqrt(6.0)) < tol * 10.0
        assert abs(res["mean_stretch"] - 18.0) < tol * 20.0
        assert abs(res["mean_tr_s3"] - 6.0) < tol * 20.0


def test_differential_equivalence_on_evolved_taylor_green_32():
    sp, vhat, u64, omega64, strain64 = _evolved_taylor_green(n=32, steps=3)
    u32 = np.ascontiguousarray(u64, dtype=np.float32)
    omega32 = np.ascontiguousarray(omega64, dtype=np.float32)
    strain32 = np.ascontiguousarray(strain64, dtype=np.float32)

    status = bridge.bridge_status()

    # Spectral vorticity + strain C kernel vs NumPy
    if status["c_kernel_available"]:
        w_c, s_c, bk = bridge.spectral_vorticity_and_strain(vhat, sp, backend="c_kernel")
        assert bk == "c_kernel"
        assert float(np.max(np.abs(w_c - omega64))) < 1e-13
        assert float(np.max(np.abs(s_c - strain64))) < 1e-13

    # DeWitt-Betchov f64 reference + physical invariants
    ref64 = bridge.dewitt_betchov_diagnostics(omega64, strain64, backend="numpy", precision="f64")
    assert ref64["backend"] == "numpy"
    assert ref64["dewitt_bound_satisfied"] is True
    assert ref64["betchov_bound_satisfied"] is True
    assert ref64["max_stretching_efficiency"] <= bridge.DEWITT_CEILING + 1e-11
    assert ref64["max_betchov_ratio"] <= bridge.BETCHOV_CEILING + 1e-11
    assert abs(ref64["betchov_integral_residual"]) < 1e-12

    if status["c_kernel_available"]:
        got_c64 = bridge.dewitt_betchov_diagnostics(
            omega64, strain64, backend="c_kernel", precision="f64", return_fields=True
        )
        assert got_c64["backend"] == "c_kernel"
        assert float(np.max(np.abs(got_c64["stretch"] - ref64["stretch"]))) < 1e-12
        assert float(np.max(np.abs(got_c64["eff"] - ref64["eff"]))) < 1e-12
        assert float(np.max(np.abs(got_c64["betchov"] - ref64["betchov"]))) < 1e-12
        assert float(np.max(np.abs(got_c64["strain_frob"] - ref64["strain_frob"]))) < 1e-12
        assert abs(got_c64["betchov_integral_residual"] - ref64["betchov_integral_residual"]) < 1e-12

        # Summary-only path must match full-field summary scalars
        got_c64_sum = bridge.dewitt_betchov_diagnostics(
            omega64, strain64, backend="c_kernel", precision="f64", return_fields=False
        )
        assert "stretch" not in got_c64_sum
        assert abs(got_c64_sum["max_stretching_efficiency"] - got_c64["max_stretching_efficiency"]) < 1e-14
        assert abs(got_c64_sum["betchov_integral_residual"] - got_c64["betchov_integral_residual"]) < 1e-14

    # DeWitt-Betchov f32 reference + C / Z8 JIT differential checks
    ref32 = bridge.dewitt_betchov_diagnostics(omega32, strain32, backend="numpy", precision="f32")
    assert ref32["dewitt_bound_satisfied"] is True
    assert ref32["betchov_bound_satisfied"] is True

    for bk in ("c_kernel", "z8_jit"):
        if bk == "c_kernel" and not status["c_kernel_available"]:
            continue
        if bk == "z8_jit" and not status["z8_jit_available"]:
            continue
        got32 = bridge.dewitt_betchov_diagnostics(
            omega32, strain32, backend=bk, precision="f32", return_fields=True
        )
        assert got32["backend"] == bk
        assert float(np.max(np.abs(got32["stretch"] - ref32["stretch"]))) < 1e-5
        assert float(np.max(np.abs(got32["eff"] - ref32["eff"]))) < 1e-5
        assert float(np.max(np.abs(got32["betchov"] - ref32["betchov"]))) < 1e-5
        assert float(np.max(np.abs(got32["strain_frob"] - ref32["strain_frob"]))) < 1e-5

        got32_sum = bridge.dewitt_betchov_diagnostics(
            omega32, strain32, backend=bk, precision="f32", return_fields=False
        )
        assert got32_sum["backend"] == bk
        assert "stretch" not in got32_sum
        assert abs(got32_sum["max_stretching_efficiency"] - got32["max_stretching_efficiency"]) < 1e-6
        assert abs(got32_sum["max_betchov_ratio"] - got32["max_betchov_ratio"]) < 1e-6

    # Lamb vector & rotational cross differential checks + skew symmetry
    ref_lamb64 = bridge.lamb_vector_batch(u64, omega64, backend="numpy", precision="f64")
    ref_cross64 = bridge.rotational_cross_batch(u64, omega64, backend="numpy", precision="f64")
    assert float(np.max(np.abs(ref_lamb64["lamb"] + ref_cross64["cross"]))) < 1e-14

    if status["c_kernel_available"]:
        got_lamb64 = bridge.lamb_vector_batch(u64, omega64, backend="c_kernel", precision="f64")
        assert got_lamb64["backend"] == "c_kernel"
        assert float(np.max(np.abs(got_lamb64["lamb"] - ref_lamb64["lamb"]))) < 1e-13

    ref_lamb32 = bridge.lamb_vector_batch(u32, omega32, backend="numpy", precision="f32")
    for bk in ("c_kernel", "z8_jit"):
        if bk == "c_kernel" and not status["c_kernel_available"]:
            continue
        if bk == "z8_jit" and not status["z8_jit_available"]:
            continue
        got_l32 = bridge.lamb_vector_batch(u32, omega32, backend=bk, precision="f32")
        got_c32 = bridge.rotational_cross_batch(u32, omega32, backend=bk, precision="f32")
        assert got_l32["backend"] == bk
        assert got_c32["backend"] == bk
        assert float(np.max(np.abs(got_l32["lamb"] - ref_lamb32["lamb"]))) < 1e-5
        assert float(np.max(np.abs(got_l32["lamb"] + got_c32["cross"]))) < 1e-5


def test_osgood_blowup_monitor_bkm_and_critical_mild():
    t_star = 2.0

    # Exact BKM scaling: ||omega(t)||_inf = 1 / (T* - t)
    bkm = bridge.OsgoodBlowupMonitor(safety=0.25, dt_max=0.05)
    o1 = bkm.observe(0.5, 1.0 / (t_star - 0.5), 1.0, bridge.DEWITT_CEILING, 0.2)
    assert o1.bkm_t_star_estimate is None
    o2 = bkm.observe(1.0, 1.0 / (t_star - 1.0), 2.0, bridge.DEWITT_CEILING, 0.2)
    assert o2.bkm_t_star_estimate is not None
    assert abs(o2.bkm_t_star_estimate - t_star) < 1e-12
    assert o2.vorticity_growth_rate > 0.0
    assert o2.bkm_integral > 0.0
    assert 0.0 < o2.dt_osgood <= 0.05

    # Exact CriticalMild scaling: ||omega(t)||_inf = (T* - t)^(-1/4)
    cm = bridge.OsgoodBlowupMonitor(safety=0.25, dt_max=0.05)
    cm.observe(0.5, (t_star - 0.5) ** -0.25, 1.0, bridge.DEWITT_CEILING, 0.2)
    c2 = cm.observe(1.0, (t_star - 1.0) ** -0.25, 2.0, bridge.DEWITT_CEILING, 0.2)
    assert c2.critical_mild_t_star_estimate is not None
    assert abs(c2.critical_mild_t_star_estimate - t_star) < 1e-12

    # Non-monotone time must be rejected
    with pytest.raises(ValueError, match="non-decreasing"):
        cm.observe(0.9, 1.0, 1.0, 0.5, 0.1)

    # Summary shape check
    summary = bkm.summary()
    assert summary["samples"] == 2
    assert summary["final_time"] == 1.0
    assert abs(summary["final_bkm_t_star_estimate"] - t_star) < 1e-12


def test_heat_trace_two_sided_encloses_oracle():
    status = bridge.bridge_status()
    if not status["z8_jit_available"]:
        pytest.skip(f"z8_jit unavailable in this environment ({status['z8_jit_reason']})")
    for a, t in [(0.05, 0.5), (0.1, 1.0), (0.4, 2.0)]:
        z8 = bridge.heat_trace_two_sided(a, t, 400, backend="z8_jit")
        np_res = bridge.heat_trace_two_sided(a, t, 400, backend="numpy")
        assert z8["encloses_oracle"] is True
        assert abs(z8["partial_sum"] - np_res["partial_sum"]) < 1e-4
        assert z8["lower"] <= np_res["partial_sum"] <= z8["upper"] + 1e-4


def test_laplace_direct_matches_numpy():
    status = bridge.bridge_status()
    if not status["z8_jit_available"]:
        pytest.skip(f"z8_jit unavailable in this environment ({status['z8_jit_reason']})")
    rng = np.random.default_rng(7)
    # Grid sources + offset targets: fully random pairs create
    # near-coincidences whose f32 cancellation dominates the digest.
    side = int(math.ceil(math.sqrt(128)))
    gx, gy = np.meshgrid(np.linspace(-1, 1, side), np.linspace(-1, 1, side))
    sources = (np.stack([gx.ravel(), gy.ravel()], axis=1)[:128]
               + 0.01 * rng.standard_normal((128, 2))).astype(np.float32)
    charges = rng.standard_normal(128).astype(np.float32)
    targets = (rng.standard_normal((256, 2)) * 0.8 + 0.01).astype(np.float32)
    d = np.min(np.sum((targets[:, None, :] - sources[None, :, :]) ** 2, axis=2), axis=1)
    targets[d < 0.0004] += 0.05
    z8 = bridge.laplace_direct_batch(sources, charges, targets, backend="z8_jit")
    ref = bridge.laplace_direct_batch(sources, charges, targets, backend="numpy")
    assert z8["backend"] == "z8_jit"
    assert float(np.max(np.abs(z8["gradients"] - ref["gradients"]))) < 1e-4


def test_z8_jit_live_execution_when_available():
    status = bridge.bridge_status()
    if not status["z8_jit_available"]:
        pytest.skip(f"z8_jit unavailable in this environment ({status['z8_jit_reason']})")

    z8, reason = bridge._ensure_z8()
    assert z8 is not None and reason == "ok"
    # Verify f32_sqrt across wide dynamic range (sub-quarter, normal, large)
    for x in (0.0, 1e-6, 0.01, 0.25, 1.0, 2.0, 3.99, 4.0, 100.0, 1e6):
        got = float(z8.sqrt_fn(x))
        ref = math.sqrt(x)
        assert abs(got - ref) <= max(1e-6, 1e-5 * ref), f"f32_sqrt({x})={got} vs {ref}"


def test_solver_e8_spectral_step_lint_clean():
    zke8_root = Path(os.environ.get("ZKE8_ROOT") or Path.home() / "zke8").expanduser().resolve()
    lint_script = zke8_root / "scripts" / "e8_lint.py"
    if not lint_script.is_file():
        pytest.skip(f"e8_lint.py not found at {lint_script}")
    e8_src = ROOT / "solver" / "e8" / "spectral_step.e8"
    assert e8_src.is_file()
    proc = subprocess.run(
        [sys.executable, str(lint_script), str(e8_src)],
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    assert proc.returncode == 0, f"e8_lint failed:\n{proc.stdout}\n{proc.stderr}"
    payload = json.loads(proc.stdout.strip().splitlines()[-1])
    assert payload["verdict"] == "clean"
    assert payload["clean_claim"] is True
    assert payload["findings"] == 0


def test_dewitt_betchov_reduce_matches_full_fields_non_tile_aligned():
    status = bridge.bridge_status()
    if not status["z8_jit_available"]:
        pytest.skip(f"z8_jit unavailable ({status['z8_jit_reason']})")
    rng = np.random.default_rng(123)
    for shape in ((5, 5, 5), (10, 10, 10), (16, 16, 16)):
        omega = rng.standard_normal((3, *shape)).astype(np.float32)
        strain = rng.standard_normal((6, *shape)).astype(np.float32)
        full = bridge.dewitt_betchov_diagnostics(
            omega, strain, backend="z8_jit", precision="f32", return_fields=True
        )
        reduced = bridge.dewitt_betchov_diagnostics(
            omega, strain, backend="z8_jit", precision="f32", return_fields=False
        )
        assert reduced["backend"] == "z8_jit"
        assert "stretch" not in reduced
        for key in (
            "max_stretching_efficiency",
            "max_betchov_ratio",
            "max_strain_frob",
            "mean_stretch",
            "mean_tr_s3",
            "betchov_integral_residual",
        ):
            assert abs(reduced[key] - full[key]) <= max(1e-5, 1e-5 * abs(full[key])), (
                f"mismatch on {key} for {shape}: {reduced[key]} vs {full[key]}"
            )


def test_heat_trace_geom_ds_matches_f64_oracle_and_closed_form():
    status = bridge.bridge_status()
    if not status["z8_jit_available"]:
        pytest.skip(f"z8_jit unavailable ({status['z8_jit_reason']})")
    for a, t, kmax in [(0.05, 0.5, 400), (0.1, 1.0, 400), (0.4, 2.0, 200)]:
        z8 = bridge.heat_trace_two_sided(a, t, kmax, backend="z8_jit")
        np_res = bridge.heat_trace_two_sided(a, t, kmax, backend="numpy")
        # sum_{j>=1} exp(-a*t*j) = exp(-a*t) / (1 - exp(-a*t))
        exact = math.exp(-a * t) / (-math.expm1(-a * t))
        assert abs(z8["partial_sum"] - np_res["partial_sum"]) < 1e-11
        assert z8["encloses_oracle"] is True
        assert np_res["encloses_oracle"] is True
        assert z8["lower"] <= exact <= z8["upper"]
        assert np_res["lower"] <= exact <= np_res["upper"]


def test_torus_spectral_heat_step_uncapped_and_frey_barrier():
    status = bridge.bridge_status()
    rng = np.random.default_rng(2026)
    n_modes = 48  # Strictly > 16 resident slots to verify uncapped logical scaling
    amps = rng.standard_normal(n_modes) + 1j * rng.standard_normal(n_modes)
    carrier_names = ("e", "pi", "zeta3", "zeta5", "zeta7")
    eigs = np.array(
        [
            bridge.TORUS_CARRIER_CONSTANTS[carrier_names[i % len(carrier_names)]]
            * (1.0 + 0.1 * i)
            for i in range(n_modes)
        ],
        dtype=np.float64,
    )
    dt = 0.25

    ref = bridge.torus_spectral_heat_step(amps, eigs, dt, backend="numpy")
    assert ref["logical_modes"] == n_modes
    assert ref["resident_slots"] == 16
    assert ref["frey_slots"] == (12, 16)
    assert ref["cbf_safe"] is True
    assert ref["cbf_barrier_h"] >= 0.0
    assert ref["envelope_satisfied"] is True
    assert ref["energy_after"] < ref["energy_before"]
    assert ref["frey_slot_energy"] >= 0.0

    # Negative dt must be refused explicitly.
    with pytest.raises(ValueError, match=">= 0"):
        bridge.torus_spectral_heat_step(amps, eigs, -0.1, backend="numpy")

    if status["z8_jit_available"]:
        got = bridge.torus_spectral_heat_step(amps, eigs, dt, backend="z8_jit")
        assert got["backend"] == "z8_jit"
        assert got["logical_modes"] == n_modes
        assert got["cbf_safe"] is True
        assert got["envelope_satisfied"] is True
        assert float(np.max(np.abs(got["damped"] - ref["damped"]))) < 1e-5
        assert abs(got["energy_after"] - ref["energy_after"]) < 1e-4
        assert abs(got["frey_slot_energy"] - ref["frey_slot_energy"]) < 1e-4
        assert abs(got["cbf_barrier_h"] - ref["cbf_barrier_h"]) < 1e-4


def test_curvature_fft_controls_pass():
    experiments_dir = ROOT / "experiments"
    if str(experiments_dir) not in sys.path:
        sys.path.insert(0, str(experiments_dir))
    import curvature_fft  # noqa: E402

    curvature_fft.controls()
    curvature_fft.support_controls()

