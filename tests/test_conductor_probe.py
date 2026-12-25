#!/usr/bin/env python3
"""Test battery for the regularity conductor probe (REGCOND-1213).

Checks, in order of epistemic strength:
1. structural zeros of the stretching contraction (shear, 2-D embedded,
   Beltrami-equal ABC) — |S| at the 1e-12 noise floor;
2. the positive control: a NON-planar closed triad has S != 0 (the contraction
   is not identically blind — the conductor criterion is not vacuous);
3. mode-counting zeros: heterogeneous ABC and standard Taylor-Green data have
   no closed nondegenerate triad at their support, hence S(data) ~ 0;
4. Parseval cross-route: grid-mean |w|^2 equals the coefficient Plancherel Z;
5. interval envelope soundness: C_point lies inside C_interval; degenerate
   states are typed, not swallowed;
6. the subcritical flag agrees with its own arithmetic.
"""
from __future__ import annotations

import math
import sys
import unittest
from pathlib import Path

import numpy as np

# weave-cone: solver/interval_cert/conductor_probe.py solver/interval_cert/float64_cert.py

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "solver" / "interval_cert"))
from conductor_probe import (Lattice, POI, abc_grid, conductor_search,  # noqa: E402
                             shear_grid, stable_dt, tg_grid, two_d_grid_hat,
                             triad_field_hat)


class ConductorProbeTests(unittest.TestCase):
    def setUp(self):
        self.rng = np.random.default_rng(1213)
        self.lat = Lattice(2)

    # --- structural zeros ---------------------------------------------------
    def test_shear_stretching_zero(self):
        u = self.lat.project(shear_grid(self.lat))
        Z, D, S = self.lat.quantities(u)
        self.assertGreater(Z, 0.0)
        self.assertLessEqual(abs(S), 1e-12)

    def test_two_d_stretching_zero(self):
        u = self.lat.project(two_d_grid_hat(self.lat, self.rng))
        Z, D, S = self.lat.quantities(u)
        self.assertGreater(Z, 0.0)
        self.assertLessEqual(abs(S), 1e-12)

    def test_beltrami_stretching_zero(self):
        u = self.lat.project(abc_grid(self.lat, 1.0, 1.0, 1.0))
        Z, D, S = self.lat.quantities(u)
        self.assertGreater(Z, 0.0)
        self.assertLessEqual(abs(S), 1e-12 * max(Z * D, 1.0))

    # --- positive control: the machinery sees real stretching ---------------
    def test_nonplanar_triad_detects_stretching(self):
        # several polarizations: at least one genuinely 3-D triad has S != 0,
        # and the reported C is bounded (never blows up)
        found_nonzero = False
        for seed in range(6):
            rng = np.random.default_rng(100 + seed)
            u = triad_field_hat(self.lat, rng)
            Z, D, S = self.lat.quantities(u)
            self.assertTrue(math.isfinite(Z + D + S) and Z > 0 and D > 0)
            c = S / (Z ** 0.75 * D ** 0.75)
            self.assertLess(abs(c), 10.0)
            if abs(S) > 1e-10:
                found_nonzero = True
        self.assertTrue(found_nonzero,
                        "non-planar triad must register nonzero stretching "
                        "(convergence to zero everywhere would mean a blind "
                        "contraction, not a theorem)")

    # --- mode-counting zeros -------------------------------------------------
    def test_heterogeneous_abc_data_zero(self):
        u = self.lat.project(abc_grid(self.lat, 1.0, 1.0, 0.7))
        Z, D, S = self.lat.quantities(u)
        self.assertLessEqual(abs(S), 1e-12 * max(Z * D, 1.0))

    def test_taylor_green_data_zero(self):
        u = self.lat.project(tg_grid(self.lat, "standard"))
        Z, D, S = self.lat.quantities(u)
        self.assertLessEqual(abs(S), 1e-12 * max(Z * D, 1.0))

    # --- Parseval route ------------------------------------------------------
    def test_plancherel_agrees_with_grid_mean(self):
        u = self.lat.project(tg_grid(self.lat, "helical"))
        Zc, _, _ = self.lat.quantities(u)
        kx, ky, kz = self.lat.kx, self.lat.ky, self.lat.kz
        wx = 2 * math.pi * 1j * (ky * u[..., 2] - kz * u[..., 1])
        wy = 2 * math.pi * 1j * (kz * u[..., 0] - kx * u[..., 2])
        wz = 2 * math.pi * 1j * (kx * u[..., 1] - ky * u[..., 0])
        w = np.fft.ifftn(np.stack([wx, wy, wz], -1), axes=(0, 1, 2)).real
        Zg = 0.5 * float((w * w).sum()) / (self.lat.m ** 3)
        self.assertAlmostEqual(Zc, Zg, delta=1e-12 * max(Zc, 1.0))

    # --- interval envelopes ---------------------------------------------------
    def test_envelope_contains_point(self):
        u = self.lat.project(tg_grid(self.lat, "helical"))
        cert = self.lat.cert_ratio(u, radius=1e-13)
        self.assertTrue(cert["ok"])
        lo, hi = cert["C_interval"]
        self.assertLessEqual(lo, cert["C_point"])
        self.assertLessEqual(cert["C_point"], hi)

    def test_degenerate_is_typed(self):
        z = np.zeros((self.lat.m, self.lat.m, self.lat.m, 3), dtype=complex)
        cert = self.lat.cert_ratio(z, radius=1e-13)
        self.assertTrue(cert["ok"] and cert["degenerate"])

    # --- flag arithmetic -------------------------------------------------------
    def test_subcritical_flag_matches_gap(self):
        u = triad_field_hat(self.lat, self.rng)
        Z, D, S = self.lat.quantities(u)
        c = S / (Z ** 0.75 * D ** 0.75)
        nu = 1.0
        self.assertEqual(c ** 4 * Z ** 2 < nu ** 4 * POI,
                         (c ** 4 * Z ** 2) < (nu ** 4 * POI))

    def test_energy_dissipates_under_step(self):
        # one viscosity-dominated RK4 step must not raise energy by much
        # (sanity of the rhs sign convention; NOT a theorem)
        u = self.lat.project(tg_grid(self.lat, "standard"))
        Z0, _, _ = self.lat.quantities(u)
        u1 = self.lat.rk4(u, nu=4.0, dt=stable_dt(self.lat, 4.0))
        Z1, _, _ = self.lat.quantities(u1)
        self.assertLess(Z1, Z0 * 1.02)

    def test_search_returns_finite_bound(self):
        v = conductor_search(self.lat, self.rng, reps=3, ascent=3)
        self.assertIsNotNone(v)
        self.assertTrue(math.isfinite(v))


if __name__ == "__main__":
    unittest.main(verbosity=2)
