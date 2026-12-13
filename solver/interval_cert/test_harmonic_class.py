"""Tests for harmonic_class — Pythagorean identity, class minimality,
attainment, wire format, and the golden Beltrami class-floor numbers.

Golden values measured 2026-12-13 on lane HODGETOOLS-1213 (this module's
selftest) at targets I_TARGET=9.988e-3, DEFECT_BUDGET=2.648e-3, nu=1, c=1/2
(the CELLATTACK-1213 chain pins). Run:
    python3 -m pytest solver/interval_cert/test_harmonic_class.py -q
"""
import math
import sys
from fractions import Fraction

import numpy as np

sys.path.insert(0, __file__.rsplit("/", 1)[0])

from harmonic_class import (  # noqa: E402
    C_SCALING, DEFECT_BUDGET, I_TARGET, NU, block, beltrami_class_sweep,
    beltrami_profile, class_records, defect_residual, dirichlet_energy,
    harmonic_extension_fraction, harmonic_projection,
    harmonic_projection_exact, mint_projected_certificate,
    _edge_energy_fraction, unblock,
)

W_SP = {1: 1.0, 2: 1.0, 3: 1.0}


def test_block_wire_roundtrip_is_bit_exact():
    vals = [[i / 7.0, -(i % 3) / 11.0, float(i)] for i in range(10)]
    b = block("vector", vals, pointwise="1e-6", shape=(2, 1, 5, 1))
    assert b["kind"] == "vector" and b["period"] == "1"
    assert b["cell"] == ["1", "1", "1"] and b["shape"] == [2, 1, 5, 1]
    assert b["pointwise"] == "1e-6" and b["quadrature"] == "0"
    got = unblock(b)
    assert got.shape == (10, 3)
    for a, c in zip(vals, got.tolist()):
        for x, y in zip(a, c):
            assert np.float64(x) == np.float64(y)   # exact binary round trip


def test_pythagorean_float_torus():
    rng = np.random.default_rng(1213)
    u = rng.uniform(-2, 2, size=(6, 8, 8, 8, 3))
    cases = [((1, 2, 3), 0), ((0, 1, 2, 3), None)]
    w = {1: 1.0, 2: 1.0, 3: 1.0, 0: 0.7}
    for axes, sig in cases:
        pr = harmonic_projection(u, weights=w, axes=axes, sigma_axis=sig)
        scale = max(1.0, abs(pr["E_total"]))
        assert pr["pythagorean_residual"] < 1e-9 * scale


def test_zero_mode_part_is_harmonic():
    rng = np.random.default_rng(7)
    u = rng.uniform(-1, 1, size=(4, 6, 6, 6, 3))
    pr = harmonic_projection(u, weights=W_SP, axes=(1, 2, 3))
    hh = harmonic_projection(pr["harm"], weights=W_SP, axes=(1, 2, 3))
    assert np.allclose(hh["harm"], pr["harm"])          # H is a projection
    assert abs(hh["E_nonharm"]) < 1e-12                  # harmonic <=> E_y = 0
    assert abs(pr["E_harm"]) < 1e-12                     # spatial mean: no Ey


def test_pythagorean_exact_fraction_pinned():
    lat = (3, 3, 3)
    pins = {(0, 0, 0): Fraction(1), (1, 1, 1): Fraction(-1),
            (2, 2, 0): Fraction(1, 2)}
    Hu = harmonic_extension_fraction(lat, {}, pins)
    v = dict(Hu)
    v[(1, 0, 0)] += Fraction(2)          # bump at a free node only
    v[(2, 1, 2)] += Fraction(-1)
    eta = {k: v[k] - Hu[k] for k in v}
    E = lambda f: _edge_energy_fraction(lat, f)
    assert E(v) - (E(Hu) + E(eta)) == Fraction(0)     # exact Pythagoras
    assert E(v) > E(Hu)                                # strict minimality


def test_pinned_class_minimality_random_reps():
    lat = (4, 4, 4)
    pins = {(0, 0, 0): Fraction(3), (2, 1, 3): Fraction(-5),
            (1, 1, 1): Fraction(1, 3)}
    Hu = harmonic_extension_fraction(lat, {0: 1, 1: 2, 2: 1}, pins)
    rng = np.random.default_rng(21)
    E_H = _edge_energy_fraction(lat, Hu)
    free = [c for c in np.ndindex(*lat) if c not in pins]
    for _ in range(8):
        v = dict(Hu)
        for c in rng.choice(len(free), size=4, replace=False):
            v[free[c]] += Fraction(int(rng.integers(-6, 7)), 5)
        assert _edge_energy_fraction(lat, v) >= E_H


def test_harmonic_projection_exact_mean_split():
    u = [[[Fraction(i + j + k, 4) for k in range(2)]
          for j in range(2)] for i in range(2)]
    pr = harmonic_projection_exact(u, weights={0: 1, 1: 1, 2: 1},
                                   axes=(0, 1, 2))
    assert pr["pythagorean_residual"] == Fraction(0)
    assert pr["E_harm"] == Fraction(0)      # constant part has zero energy


def test_attainment_sigma_constant_represents_class_min():
    # sigma-CONSTANT Beltrami representative: measured defect equals the
    # class floor exactly (the q-arm of the surrogate vanishes) — the floor
    # is a MINIMUM, not just a bound.
    Wc, _A = beltrami_profile(2, nsigma=8, n=16, sigma_mode=0)
    rec = class_records(Wc, weights=W_SP, axes=(1, 2, 3), sigma_axis=0)
    shell = max(rec[:-1], key=lambda r: r["I_shell"])
    _R, d = defect_residual(Wc, sigma_axis=0, weights=W_SP)
    assert shell["lambda"] > 0
    assert abs(d - shell["defect_floor"]) < 1e-9 * shell["defect_floor"]


def test_class_records_schema_and_verdict():
    W, _A = beltrami_profile(1, nsigma=8, n=16)
    rec = class_records(W, weights=W_SP, axes=(1, 2, 3),
                        budget=DEFECT_BUDGET, sigma_axis=0)
    assert rec, "no class records emitted"
    for r in rec:
        for key in ("class", "harmonic_energy", "defect_floor", "budget",
                    "class_misses_budget", "proof"):
            assert key in r, key
        assert r["proof"] == "pythagorean"
        assert isinstance(r["class_misses_budget"], bool)
    # Beltrami shells at the chain target ALL miss the budget:
    assert all(r["class_misses_budget"] for r in rec if r["I_shell"] > 0)


def test_beltrami_sweep_golden_numbers():
    sw = beltrami_class_sweep(lams=[1, 2, 3, 4], nsigma=8, n=16)
    # targets hit exactly:
    for r in sw["rows"]:
        assert abs(r["I_measured"] - I_TARGET) < 1e-12
    ag = sw["am_gm"]
    assert abs(ag["lambda_star"] - math.sqrt(C_SCALING / NU)) < 1e-15
    # GOLDEN (measured 2026-12-13, selftest):
    assert abs(ag["am_gm_true_2sqrt_nu_c_I"] - 0.14133647795243803) < 1e-12
    assert abs(ag["attack_beltrami_stated_sqrt_2nu_c_I"]
               - 0.09993998198919189) < 1e-12
    assert abs(ag["ratio_true_to_stated"] - math.sqrt(2.0)) < 1e-12
    assert abs(ag["wall_stated_over_budget"] - 37.741685041235606) < 1e-9
    assert abs(ag["wall_true_over_budget"] - 53.374802852129164) < 1e-9
    # every swept shell class misses the budget, discrete floor ≥ stated AM-GM
    stated = ag["attack_beltrami_stated_sqrt_2nu_c_I"]
    for r in sw["rows"]:
        assert r["record"]["class_misses_budget"] is True
        assert r["class_floor_discrete"] >= stated * (1 - 1e-12)
        assert r["defect_measured"] >= r["class_floor_discrete"] * (1 - 1e-12)
        assert r["wall_measured_over_budget"] > 20.0
    # sigma-modulated rep sits ABOVE the floor (extra q-arm), consistent
    # with the CELLATTACK ~38 wall being a floor-vs-budget property:
    assert sw["rows"][1]["wall_floor_over_budget"] > 50.0


def test_mint_projected_certificate_wire():
    W, _A = beltrami_profile(2, nsigma=4, n=8)
    grids = mint_projected_certificate(W, weights=W_SP, axes=(1, 2, 3),
                                       sigma_axis=0, shape=(4, 8, 8, 8))
    assert set(grids) == {"harmonic_part", "nonharmonic_part",
                          "actuator_sum", "defect_norm"}
    for name, blk in grids.items():
        assert blk["kind"] == "vector" and blk["shape"] == [4, 8, 8, 8]
        got = unblock(blk)
        assert got.shape == (4 * 8 * 8 * 8, 3), name
    # the emitted nonharmonic rows ARE the projected profile, bit-exact:
    hp = harmonic_projection(W, weights=W_SP, axes=(1, 2, 3))
    got = unblock(grids["nonharmonic_part"])
    want = hp["nonharm"].reshape(-1, 3)
    assert np.array_equal(got, want)
    # harmonic part: spatially constant per sigma row
    harm = unblock(grids["harmonic_part"]).reshape(4, 8, 8, 8, 3)
    for s in range(4):
        ref = harm[s, 0, 0, 0]
        assert np.array_equal(harm[s], np.broadcast_to(ref, (8, 8, 8, 3)))


def test_rect_rule_bandlimited_shell_is_pure():
    # N >= 2*degree+1: the FFT of the sampled Beltrami ABC shell concentrates
    # on ONE symbol value — the class is a single shell, no spectral leak.
    W, _A = beltrami_profile(3, nsigma=16, n=16)
    rec = class_records(W, weights=W_SP, axes=(1, 2, 3), sigma_axis=0)
    shells = [r for r in rec if r["class"] != "union_all_shells"]
    nonzero = [r for r in shells if r["I_shell"] > 1e-9 * I_TARGET]
    assert len(nonzero) == 1
    lam = 2 * math.sin(math.pi * 3 / 16)   # discrete symbol sqrt(s(3,0,0))
    assert abs(nonzero[0]["lambda"] - lam) < 1e-6
    # zero mode carries no energy on the full lattice
    pr = harmonic_projection(W, weights=W_SP, axes=(1, 2, 3))
    assert abs(pr["E_harm"]) < 1e-12 * max(1.0, pr["E_total"])
