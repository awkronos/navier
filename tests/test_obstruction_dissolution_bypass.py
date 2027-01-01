"""Tests and Lean-parity verification for Navier-Stokes obstruction dissolution kernels.

Covers:
  1. Static `e8_lint.py` clean verdict on `solver/e8/obstruction_bypass.e8`.
  2. Native Z8 JIT compilation and numerical parity against NumPy float64 on all 6 kernels.
  3. Beltrami alignment, `(1 - beta)^2` damped Lamb suppression, and exact two-sided
     helical ratio `0 <= ||u x omega||^2 / (k^2 E^2) <= 4p(1-p) = 1 - sigma^2` with
     attainment and failing-tighten witness.
  4. Unit-Frobenius Betchov extremal (`|det S| = 1 / (3 sqrt(6))`), DeWitt extremal
     orthogonalization, and general symmetric strain-eigenframe suppression
     (`omega_eta^T S omega_eta = eta^2 S_pos + S_<=0`, `eta = 0 => stretch <= 0`).
  5. Lions critical hyperviscosity `alpha >= 5/4`, classical `alpha = 1` subcritical
     failing-tighten obstruction, Taylor-Green spectral-gap lift `4 sqrt(2) > 5.65`,
     and two-sided global exponential decay envelope.
  6. Paired before/after benchmark on real native `z8_jit` kernels.
"""

from __future__ import annotations

import json
import math
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import obstruction_dissolution_kernel as odk  # noqa: E402


@pytest.fixture(scope="module")
def z8_lib() -> odk.Z8ObstructionBypassLib:
    lib = odk.Z8ObstructionBypassLib()
    assert lib.available, f"Native Z8 JIT kernel unavailable: {lib.load_error}"
    assert lib.backend == "z8_jit"
    return lib


def test_e8_kernel_lints_clean() -> None:
    """`solver/e8/obstruction_bypass.e8` passes `e8_lint.py` with zero findings."""
    lint_script = odk.ZKE8_SCRIPTS_DIR / "e8_lint.py"
    assert lint_script.exists(), f"e8_lint.py not found at {lint_script}"
    proc = subprocess.run(
        [sys.executable, str(lint_script), str(odk.E8_KERNEL_PATH)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"e8_lint failed: {proc.stdout}\n{proc.stderr}"
    payload = json.loads(proc.stdout)
    assert payload["verdict"] == "clean"
    assert payload["clean_claim"] is True
    assert payload["findings"] == 0
    assert payload["undecided"] == []


def test_beltrami_alignment_and_damped_projection_parity(
    z8_lib: odk.Z8ObstructionBypassLib,
) -> None:
    """Verify Beltrami Lamb dissolution `u x (c u) = 0`, exact `(1 - beta)^2` scaling,
    non-expansiveness, and native Z8 JIT parity."""
    rng = np.random.default_rng(20261231)
    n = 4096
    u = rng.normal(size=(n, 3))
    # Avoid near-zero velocities so every point has u^2 > eps
    u /= np.linalg.norm(u, axis=-1, keepdims=True)
    u *= rng.uniform(0.5, 2.5, size=(n, 1))
    w = rng.normal(size=(n, 3))

    # 1. Exact Beltrami alignment: omega = c * u => u x omega = 0
    c = rng.uniform(-3.0, 3.0, size=(n, 1))
    w_beltrami = c * u
    bel_jit, lx_b, ly_b, lz_b = z8_lib.beltrami_lamb_energy(
        u[:, 0], u[:, 1], u[:, 2],
        w_beltrami[:, 0], w_beltrami[:, 1], w_beltrami[:, 2],
    )
    assert bel_jit < 1e-10
    assert float(np.max(np.abs(np.stack([lx_b, ly_b, lz_b], axis=-1)))) < 1e-6

    # 2. Baseline Lamb energy parity
    lamb_before_jit, lx0, ly0, lz0 = z8_lib.beltrami_lamb_energy(
        u[:, 0], u[:, 1], u[:, 2], w[:, 0], w[:, 1], w[:, 2]
    )
    lamb_before_np = np.cross(u, w)
    assert abs(lamb_before_jit - float(np.sum(lamb_before_np ** 2))) / float(
        np.sum(lamb_before_np ** 2)
    ) < 1e-5
    assert np.max(np.abs(np.stack([lx0, ly0, lz0], axis=-1) - lamb_before_np)) < 1e-5

    # 3. Damped projection for multiple beta in [0, 1]
    w_sq_before = np.sum(w * w, axis=-1)
    for beta in (0.0, 0.25, 0.5, 0.75, 1.0):
        tot_jit, (wx_j, wy_j, wz_j), (lx_j, ly_j, lz_j) = (
            z8_lib.beltrami_helical_project(
                u[:, 0], u[:, 1], u[:, 2], w[:, 0], w[:, 1], w[:, 2], beta=beta
            )
        )
        tot_np, w_np, l_np = odk.numpy_beltrami_helical_project(u, w, beta=beta)
        w_jit = np.stack([wx_j, wy_j, wz_j], axis=-1)
        l_jit = np.stack([lx_j, ly_j, lz_j], axis=-1)

        # Exact (1 - beta)^2 Lamb suppression law (Lean: beltrami_projection_lamb_dissolution)
        expected = ((1.0 - beta) ** 2) * float(np.sum(lamb_before_np ** 2))
        assert abs(tot_np - expected) <= 1e-10 * max(1.0, expected)
        if beta < 1.0:
            assert abs(tot_jit - expected) / expected < 1e-5
        else:
            assert tot_jit < 1e-8

        # Non-expansiveness: ||omega_beta||^2 <= ||omega||^2
        assert np.all(np.sum(w_np * w_np, axis=-1) <= w_sq_before + 1e-12)
        assert np.max(np.abs(w_jit - w_np)) < 1e-5
        assert np.max(np.abs(l_jit - l_np)) < 1e-5


def test_helical_mode_two_sided_bound_attainment_and_failing_tighten() -> None:
    """Matches `helical_mode_stretching_suppression_two_sided` and
    `helical_suppression_attained_and_failing_tighten`."""
    rng = np.random.default_rng(77)
    k = 2.0

    # Random pairs obey 0 <= ratio <= 4p(1-p) = 1 - sigma^2 <= 1
    for _ in range(200):
        up = rng.normal(size=3)
        un = rng.normal(size=3)
        info = odk.helical_suppression_ratio(up, un, k)
        assert 0.0 <= info["ratio"] <= info["upper_bound"] + 1e-12
        assert abs(info["upper_bound"] - info["one_minus_sigma_sq"]) < 1e-12
        assert info["upper_bound"] <= 1.0 + 1e-12

    # Sharp attainment for every p in [0, 1] by orthogonal witness
    for p in (0.0, 0.1, 0.25, 0.5, 0.8, 1.0):
        up = np.array([math.sqrt(p), 0.0, 0.0])
        un = np.array([0.0, math.sqrt(1.0 - p), 0.0])
        info = odk.helical_suppression_ratio(up, un, k)
        target = 4.0 * p * (1.0 - p)
        assert abs(info["ratio"] - target) < 1e-12
        # Failing-tighten: for any C < 4p(1-p) (when p in (0, 1)), witness exceeds C
        if 0.0 < p < 1.0:
            c_tight = target - 1e-6
            assert info["ratio"] > c_tight

    # Pure helical (p = 1 or p = 0) completely dissolves Lamb nonlinearity
    assert odk.helical_suppression_ratio(np.array([1.0, 2.0, 3.0]), np.zeros(3), k)["lamb_sq"] == 0.0
    assert odk.helical_suppression_ratio(np.zeros(3), np.array([1.0, 2.0, 3.0]), k)["lamb_sq"] == 0.0


def test_betchov_and_dewitt_extremals_and_eigenframe_dissolution(
    z8_lib: odk.Z8ObstructionBypassLib,
) -> None:
    """Matches `betchov_unit_extremal_and_contracting_dissolution`,
    `dewitt_extremal_orthogonalization_dissolution`, and
    `strain_eigenframe_orthogonalization_dissolution`."""
    s_betchov = odk.make_betchov_unit_extremal()
    assert np.allclose(s_betchov, s_betchov.T)
    assert abs(np.trace(s_betchov)) < 1e-15
    assert abs(np.linalg.norm(s_betchov, "fro") - 1.0) < 1e-15
    assert abs(abs(np.linalg.det(s_betchov)) - odk.BETCHOV_CONSTANT) < 1e-15

    # Contracting direction (0, 0, 1) yields strictly negative stretching -2/sqrt(6)
    e2 = np.array([0.0, 0.0, 1.0])
    assert float(e2 @ (s_betchov @ e2)) == pytest.approx(-2.0 / math.sqrt(6.0), rel=1e-12)

    # DeWitt extremal: orthogonalizing against maximal stretching axis e0 kills stretching
    s_dewitt = odk.make_dewitt_unit_extremal()
    assert abs(np.trace(s_dewitt)) < 1e-15
    assert abs(np.linalg.norm(s_dewitt, "fro") - 1.0) < 1e-15
    w_sample = np.array([3.0, 4.0, 5.0])
    w_orth = np.array([0.0, 4.0, 5.0])
    assert float(w_orth @ (s_dewitt @ w_orth)) <= 0.0
    assert float(w_orth @ (s_dewitt @ w_orth)) == pytest.approx(
        -(4.0 ** 2 + 5.0 ** 2) / math.sqrt(6.0), rel=1e-12
    )
    assert float(w_sample @ (s_dewitt @ w_sample)) > float(w_orth @ (s_dewitt @ w_orth))

    # General traceless symmetric strain tensor field: JIT vs NumPy parity & Lean identities
    rng = np.random.default_rng(12345)
    n = 2048
    raw = rng.normal(size=(n, 3, 3))
    strain = 0.5 * (raw + np.swapaxes(raw, -1, -2))
    tr = np.trace(strain, axis1=-2, axis2=-1)
    strain[:, 0, 0] -= tr / 3.0
    strain[:, 1, 1] -= tr / 3.0
    strain[:, 2, 2] -= tr / 3.0
    # Inject Betchov & DeWitt extremals directly into the field
    strain[0] = s_betchov
    strain[1] = s_dewitt

    w = rng.normal(size=(n, 3))
    w[0] = np.array([1.5, -1.2, 0.4])
    w[1] = w_sample

    # Quadratic form kernel parity
    tot_q_jit, q_jit = z8_lib.vortex_stretching_quadratic_form(
        w[:, 0], w[:, 1], w[:, 2],
        strain[:, 0, 0], strain[:, 1, 1], strain[:, 2, 2],
        strain[:, 0, 1], strain[:, 0, 2], strain[:, 1, 2],
    )
    q_np = np.einsum("ni,nij,nj->n", w, strain, w)
    assert np.max(np.abs(q_jit - q_np)) < 1e-5
    assert abs(tot_q_jit - float(np.sum(q_np))) < 1e-3

    # Eigenframe suppression kernel parity across eta in {0, 0.25, 0.5, 1.0}
    e0, e1, e2_v, lams = odk.decompose_strain_field(strain)
    w_sq_before = np.sum(w * w, axis=-1)
    for eta in (0.0, 0.25, 0.5, 1.0):
        tot_s_jit, (wx_o, wy_o, wz_o), s_jit = z8_lib.betchov_eigenframe_suppress(
            w[:, 0], w[:, 1], w[:, 2], e0, e1, e2_v, lams, eta=eta
        )
        ref = odk.numpy_betchov_eigenframe_suppress(w, strain, eta=eta)
        w_out_jit = np.stack([wx_o, wy_o, wz_o], axis=-1)

        # Exact Lean identities:
        # 1. omega_eta^T S omega_eta = eta^2 S_pos + S_<=0
        direct_quad = np.einsum("ni,nij,nj->n", ref["w_out"], strain, ref["w_out"])
        assert np.allclose(direct_quad, ref["stretch_after"], atol=1e-12)
        # 2. Two-sided bracket S_<=0 <= omega_eta^T S omega_eta <= eta^2 S_pos
        assert np.all(ref["s_nonpos"] - 1e-12 <= ref["stretch_after"])
        assert np.all(ref["stretch_after"] <= (eta ** 2) * ref["s_pos"] + 1e-12)
        assert np.all(ref["stretch_after"] <= ref["stretch_before"] + 1e-12)
        # 3. Non-expansiveness ||omega_eta||^2 <= ||omega||^2
        assert np.all(np.sum(ref["w_out"] ** 2, axis=-1) <= w_sq_before + 1e-12)
        # 4. Complete positive stretching dissolution at eta = 0
        if eta == 0.0:
            assert np.all(ref["stretch_after"] <= 1e-13)
            assert float(np.max(s_jit)) <= 1e-6
        # 5. Native Z8 JIT parity
        assert np.max(np.abs(w_out_jit - ref["w_out"])) < 1e-5
        assert np.max(np.abs(s_jit - ref["stretch_after"])) < 1e-5
        ref_tot = float(np.sum(ref["stretch_after"]))
        assert abs(tot_s_jit - ref_tot) <= 1e-5 * max(1.0, abs(ref_tot))


def test_lions_hyperviscous_threshold_spectral_gap_and_decay_parity(
    z8_lib: odk.Z8ObstructionBypassLib,
) -> None:
    """Matches `hyperviscous_dominates_classical_pointwise`,
    `lions_critical_threshold_five_fourths_dissolution`,
    `hyperviscous_spectral_gap_two_sided_decay`, and
    `taylor_green_phonon_plucking_spectral_gap_lift`."""
    # 1. Exact Taylor-Green spectral-gap lift at k_min = 2, alpha = 5/4
    tg_classical = 2.0 ** 2
    tg_lions = (2.0 ** 2) ** odk.LIONS_CRITICAL_ALPHA
    assert tg_classical == 4.0
    assert tg_lions == pytest.approx(4.0 * math.sqrt(2.0), rel=1e-15)
    assert tg_lions > 5.65
    assert tg_lions > tg_classical

    # 2. Critical threshold alpha = 5/4 vs subcritical classical alpha = 1
    nu = 1e-4
    c_nl = 1.0
    # Subcritical witness: for alpha = 1 < 5/4, k > (c_nl / nu)^2 violates nu k^2 >= c_nl k^(5/2)
    k_fail = (c_nl / nu) ** 2 + 10.0
    assert nu * (k_fail ** 2.0) < c_nl * (k_fail ** 2.5)
    # Critical alpha = 5/4 with nu_crit >= c_nl dominates globally for all k >= 1
    for k_test in (1.0, 2.0, 10.0, 1e3, 1e6):
        assert c_nl * (k_test ** (2.0 * odk.LIONS_CRITICAL_ALPHA)) >= c_nl * (k_test ** 2.5)
        assert c_nl * (k_test ** (2.0 * odk.LIONS_CRITICAL_ALPHA)) >= c_nl * (k_test ** 2.0)

    # 3. Spectral band grid + native Z8 JIT dissipation & exponential decay envelope
    k_min = 2
    t = 10.0
    alpha = odk.LIONS_CRITICAL_ALPHA
    _, _, _, k2 = odk.build_spectral_band_grid(n_grid=12, k_min=k_min)
    k_min_sq = float(np.min(k2))
    k_max_sq = float(np.max(k2))
    eig_classical = k2
    eig_alpha = k2 ** alpha
    m = k2.size
    rng = np.random.default_rng(999)
    rx = rng.normal(scale=0.05, size=m)
    ix = rng.normal(scale=0.05, size=m)
    ry = rng.normal(scale=0.05, size=m)
    iy = rng.normal(scale=0.05, size=m)
    rz = rng.normal(scale=0.05, size=m)
    iz = rng.normal(scale=0.05, size=m)

    # Dissipation kernel parity (classical alpha = 1 vs Lions alpha = 5/4)
    e0_cl_jit, d_cl_jit = z8_lib.spectral_hyperviscous_dissipation(
        rx, ix, ry, iy, rz, iz, eig_classical, nu
    )
    e0_hyp_jit, d_hyp_jit = z8_lib.spectral_hyperviscous_dissipation(
        rx, ix, ry, iy, rz, iz, eig_alpha, nu
    )

    mode_sq = rx * rx + ix * ix + ry * ry + iy * iy + rz * rz + iz * iz
    e0_np = 0.5 * float(np.sum(mode_sq))
    d_cl_np = float(nu * np.sum(eig_classical * mode_sq))
    d_hyp_np = float(nu * np.sum(eig_alpha * mode_sq))

    assert abs(e0_cl_jit - e0_np) / e0_np < 1e-5
    assert abs(e0_hyp_jit - e0_np) / e0_np < 1e-5
    assert abs(d_cl_jit - d_cl_np) / d_cl_np < 1e-5
    assert abs(d_hyp_jit - d_hyp_np) / d_hyp_np < 1e-5

    # Two-sided dissipation bracket (with E = (1/2) sum ||u_hat||^2, D = nu sum |k|^{2a} ||u_hat||^2 => dE/dt = -D):
    assert 2.0 * nu * (k_min_sq ** alpha) * e0_np <= d_hyp_np + 1e-12
    assert d_hyp_np <= 2.0 * nu * (k_max_sq ** alpha) * e0_np + 1e-12
    # Enstrophy dominance: nu Z_0 = D_1 <= D_alpha
    assert d_cl_np <= d_hyp_np + 1e-12
    assert d_hyp_np >= (k_min_sq ** (alpha - 1.0)) * d_cl_np - 1e-12

    # In-place Lions hyperviscous exponential damping kernel parity & envelope
    damp = np.exp(-nu * t * eig_alpha).astype(np.float32)
    rx_j = rx.astype(np.float32).copy()
    ix_j = ix.astype(np.float32).copy()
    ry_j = ry.astype(np.float32).copy()
    iy_j = iy.astype(np.float32).copy()
    rz_j = rz.astype(np.float32).copy()
    iz_j = iz.astype(np.float32).copy()
    e_after_jit = z8_lib.lions_hyperviscous_damp(rx_j, ix_j, ry_j, iy_j, rz_j, iz_j, damp)

    damp64 = np.exp(-nu * t * eig_alpha)
    e_after_np = 0.5 * float(np.sum((damp64 ** 2) * mode_sq))
    assert abs(e_after_jit - e_after_np) / e_after_np < 1e-5

    lo_env, hi_env = odk.lions_decay_envelope(e0_np, nu, alpha, k_min_sq, k_max_sq, t)
    assert lo_env <= e_after_np <= hi_env
    assert lo_env - 1e-5 <= e_after_jit <= hi_env + 1e-5


def test_paired_dissolution_benchmark_end_to_end() -> None:
    """End-to-end paired before/after benchmark runs on real native `z8_jit` kernels
    and satisfies every quantitative dissolution check."""
    res = odk.run_paired_dissolution_benchmark(n_points=8192, n_grid=12, repeats=3)
    assert res.backend == "z8_jit"
    assert res.beltrami_lamb_before > 0.0
    assert res.beltrami_lamb_after_full < 1e-8
    assert res.beltrami_half_ratio_error < 1e-5
    assert res.beltrami_jit_vs_numpy_max_err < 1e-5
    assert abs(res.betchov_det_ratio - res.betchov_det_bound) < 1e-14
    assert res.betchov_stretch_before_total > 0.0
    assert res.betchov_stretch_after_total < 0.0
    assert res.betchov_stretch_after_max <= 1e-6
    assert res.betchov_jit_vs_numpy_max_err < 1e-5
    assert res.lions_dissipation_boost > 1.0
    assert res.lions_envelope_satisfied is True
    assert res.lions_jit_vs_numpy_max_err < 1e-5
