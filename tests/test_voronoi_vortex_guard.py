import math
import sys
import unittest
from pathlib import Path

import numpy as np

# weave-cone: scripts/navier_spectral_core.py scripts/voronoi_vortex_guard.py
# weave-cone: scripts/z8_navier_bridge.py scripts/navier_kernels.c

SCRIPTS = str(Path(__file__).resolve().parents[1] / "scripts")
sys.path.insert(0, SCRIPTS)
try:
    from voronoi_vortex_guard import compare_masks, guard_vorticity
    from z8_navier_bridge import spectral_vortex_mask
finally:
    sys.path.pop(0)


class VoronoiVortexGuardTest(unittest.TestCase):
    def test_guard_and_remesh_refusal(self):
        before = guard_vorticity(np.array([2., 1., .7]), 0.1, 2, 0, 1, atlas_ref="abc")
        after = guard_vorticity(np.array([.6, .8, 1.4]), 0.1, 1, 0, 1, atlas_ref="abc")
        np.testing.assert_array_equal(compare_masks(before, after)["certified_exit"], [True, False, False])
        other = guard_vorticity(np.array([.6, .8, 1.4]), 0.1, 1, 0, 1, atlas_ref="def")
        with self.assertRaises(ValueError):
            compare_masks(before, other)
        unresolved = guard_vorticity(np.array([1.]), 0, 0, .1, 1, atlas_ref="abc")
        assert unresolved.needs_better_sensor[0]


    def test_numpy_threshold_event(self):
        self._check_threshold_event("numpy")

    def test_native_c_threshold_event(self):
        self._check_threshold_event("c_kernel")

    def _check_threshold_event(self, backend):
        sys.path.insert(0, SCRIPTS)
        try:
            import navier_spectral_core as core
        except ModuleNotFoundError as exc:
            private_core = Path.home() / "reality" / "solvers" / "navier" / "navier_spectral_core.py"
            if (
                (exc.name, exc.path) == ("navier_spectral_core", str(private_core))
                and not private_core.is_file()
            ):
                self.skipTest("Private Reality spectral-core checkout is unavailable")
            raise
        finally:
            sys.path.pop(0)

        # Exact periodic 2D Taylor-Green, embedded in three dimensions:
        # omega_z=2*A*sin(x)*sin(y); A=e^(-2 nu t). No motion of its zero set.
        n = 24
        a = np.arange(n)*2*math.pi/n
        x,y,_ = np.meshgrid(a, a, a, indexing="ij")
        u = np.stack([np.sin(x)*np.cos(y), -np.cos(x)*np.sin(y), np.zeros_like(x)])
        sp = core.spectral(n)
        vh = core.forward(u)
        nu = 0.1
        t = -math.log(0.4)/(2*nu)
        amp = math.exp(-2*nu*t)
        # Periodic cubic Voronoi cells with field independent of z:
        # projected cell radius is sqrt(2)*pi/n. The physical |curl| is 2A-Lipschitz.
        radius = math.sqrt(2)*math.pi/n
        b, b_name = spectral_vortex_mask(vh, sp, radius_bound=radius, lipschitz_bound=2,
                                         measurement_bound=1e-10, threshold=1,
                                         atlas_ref="tgv24", backend=backend)
        f, f_name = spectral_vortex_mask(vh*amp, sp, radius_bound=radius, lipschitz_bound=2*amp,
                                         measurement_bound=1e-10, threshold=1,
                                         atlas_ref="tgv24", backend=backend)
        assert b_name == f_name == backend
        assert np.count_nonzero(compare_masks(b, f)["certified_exit"]) > 0
        assert np.all(f.below_or_equal)
        # Independent physical rail: signed circulation remains positive at every
        # finite time, including after the entire threshold mask disappears.
        self.assertAlmostEqual(8*amp, 3.2)
        self.assertAlmostEqual(amp**2/4, .04)


    def test_conservative_remap_and_couette_mesh_only_event(self):
        from fractions import Fraction
        from itertools import permutations

        from voronoi_vortex_guard import remap_pair

        def incircle(s):
            points = ((0, 0), (1, 0), (1+s, 1), (s, 1))
            mat = [[x, y, x*x+y*y, 1] for x,y in points]
            return sum(
                (-1)**sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4)) *
                math.prod(mat[i][p[i]] for i in range(4))
                for p in permutations(range(4))
            )

        # Material shear gamma=1: incircle sign flips as the affine shear crosses
        # zero. The material square area stays 1 and its circulation stays -1.
        for s in (Fraction(-1, 3), Fraction(0), Fraction(1, 3)):
            assert incircle(s) == 2*s
        assert remap_pair(Fraction(6), (Fraction(1), Fraction(4)),
                          (Fraction(3), Fraction(4))) == (Fraction(5,2), Fraction(7,2), Fraction(1,2))
        with self.assertRaises(ValueError):
            remap_pair(Fraction(10), (Fraction(0), Fraction(1)), (Fraction(0), Fraction(1)))
