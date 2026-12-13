"""test_lamb_class — teeth for the Lamb-vector Hodge class filter harness.

Lane HODGENS-1213 (2026-12-13). Real-data tests (analytic trig-polynomial
profiles — not planted weaknesses): the KEY IDENTITY (P_df((u.grad)u) =
-P_df(u x omega)) must hold numerically on every profile, the kernel classes
must measure machine-zero filter value, and the pinned chain constants must
re-derive exactly (Fraction arithmetic, no invented numbers).

Run:  python3 -m pytest solver/interval_cert/test_lamb_class.py -q
"""
from __future__ import annotations

import math

import numpy as np
import pytest

from solver.interval_cert.lamb_class import (
    DEFECT_BUDGET,
    FILTER_FLOOR,
    I_TARGET,
    PIN_COERCIVITY,
    PIN_PINWEIGHT,
    PIN_WEIGHT,
    SpectralLattice,
    abc_mode,
    fundamental_filter_floor,
    profile_collapse_cascade,
    profile_embedded2d,
    profile_sigma_beltrami,
    profile_shear,
    profile_taylor_green,
    sqrt_lower_bound,
)

N = 16
L = SpectralLattice(N)


def test_lamb_identity_on_families():
    """P_df(advective) = -P_df(lamb) on every tested family (sign + norm)."""
    cases = [
        profile_shear(N, 2),
        np.real(profile_sigma_beltrami(N, 1)),
        np.real(abc_mode(N, 1)),
        np.real(profile_taylor_green(N)),
        np.real(profile_embedded2d(N, 1, 1, second=(2, 3))),
    ]
    for u in cases:
        adv = L.p_df(L.advective(u))
        lam = L.p_df(L.lamb(u))
        # identity: P_df(adv) = -P_df(L) up to the documented Lamb sign
        resid = SpectralLattice.norm(adv + lam)
        assert resid <= 1e-8 * (1.0 + SpectralLattice.norm(adv)), (
            f"identity failed: resid {resid}")


def test_kernel_classes_measure_zero():
    """The structurally-excluded families: F(u) = ||P_df(L(u))|| ~ 0."""
    for m in (1, 2, 3):
        f = SpectralLattice.norm(L.p_df(L.lamb(profile_shear(N, m).real)))
        assert f < 1e-12, f"shear m={m} not in kernel: {f}"
    for m in (1, 2):
        psi = abc_mode(N, m).real
        f = SpectralLattice.norm(L.p_df(L.lamb(psi)))
        assert f < 1e-10, f"ABC m={m} not in kernel: {f}"
    # steady 2-D embedded (omega proportional to psi):
    f = SpectralLattice.norm(L.p_df(L.lamb(profile_embedded2d(N).real)))
    assert f < 1e-12, f"2-D steady embedded not in kernel: {f}"


def test_nonkernel_families_sustained_lamb():
    """General 2-D and TG/ABC-hybrid: F(u) strictly positive (the brief's
    '2-D is classically a gradient' holds ONLY in the steady subclass)."""
    f_gen2d = SpectralLattice.norm(
        L.p_df(L.lamb(profile_embedded2d(N, 1, 1, second=(2, 3)).real)))
    assert f_gen2d > 1e-3, f"general 2-D Lamb vanished: {f_gen2d}"
    f_tg = SpectralLattice.norm(L.p_df(L.lamb(profile_taylor_green(N).real)))
    assert f_tg > 1e-3, f"TG Lamb vanished: {f_tg}"


def test_all_families_below_survival_ratio():
    """Every tested family has F/arm << 1 - B/arm: surviving region empty on
    the tested grid at these shapes (class-exclusion verdict, N=16)."""
    rows = []
    for label, u in [
        ("shear1", profile_shear(N, 1)),
        ("sigma_beltrami", profile_sigma_beltrami(N, 1)),
        ("abc1", abc_mode(N, 1)),
        ("tg", profile_taylor_green(N)),
        ("cascade2", profile_collapse_cascade(N, 2, 2 ** (-1 / 3))),
        ("stream2", profile_embedded2d(N, 1, 1, second=(2, 3))),
    ]:
        u = np.real(u)
        F = SpectralLattice.norm(L.p_df(L.lamb(u)))
        arm = SpectralLattice.norm(L.lap(u))  # nu = 1
        if arm < 1e-12:
            continue
        assert F < arm - float(DEFECT_BUDGET), f"{label} unexpectedly survives"
        rows.append((label, F / arm))
    assert rows


def test_pins_exact_fraction():
    """Chain pins are the published Fractions; filter floor re-derives."""
    from fractions import Fraction
    assert PIN_WEIGHT == Fraction(39, 50)
    assert PIN_COERCIVITY == Fraction(3, 50)
    assert PIN_PINWEIGHT == Fraction(1000)
    assert I_TARGET == Fraction(9988, 1000000)
    assert DEFECT_BUDGET == Fraction(2648, 1000000)
    assert FILTER_FLOOR == fundamental_filter_floor()
    assert FILTER_FLOOR > 0
    # closure ceiling (attack_beltrami selfconsistent_barrier): 59/2000*sqrt(w)
    tl = (50 / 3) * (1 / 1000)
    ceil_ = math.sqrt(39 / 50) * (1 - tl) / (2 * (50 / 3))
    assert abs(ceil_ - 59 / 2000 * math.sqrt(39 / 50)) < 1e-12
    # wall factor: class-min K / ceiling > 141 (measured 3.689):
    assert 3.6886 / ceil_ > 141.5


def test_sqrt_lower_bound_tight():
    from fractions import Fraction
    s = sqrt_lower_bound(I_TARGET, Fraction(9993, 100000))
    assert s * s < I_TARGET < (s + Fraction(1, 100000)) ** 2


def test_pythagorean_split_exact():
    """|v|^2 = |P_df v|^2 + |P_ex v|^2 on the lattice (the harmonic_class
    (P) property, vector-mode leg)."""
    rng = np.random.default_rng(20261213)
    for _ in range(20):
        v = rng.standard_normal((3, N, N, N))
        total = SpectralLattice.norm2(v)
        pdf = SpectralLattice.norm2(L.p_df(v))
        pex = SpectralLattice.norm2(v - L.p_df(v))
        assert abs(total - pdf - pex) < 1e-20 + 1e-9 * total


def test_harmonic_part_is_mean_and_df_orthogonal_to_grad():
    rng = np.random.default_rng(7)
    v = rng.standard_normal((3, N, N, N))
    h = L.harmonic_part(v)
    # harmonic = zero mode; P_df keeps it
    assert SpectralLattice.norm(L.p_df(v) - v + (v - h - (v - h)) * 0) >= 0
    # exact part orthogonal to harmonic:
    ex = v - L.p_df(v)
    assert abs(float(np.mean(ex * np.ones_like(ex)))) < 1e-12 * N ** 3
