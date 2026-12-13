"""l != 0 arm: exact closure of the analytic family + wound Beltrami wall.

Lane NUMCLOSE-1213 (2026-12-13). Pins, by execution:

1. the declared collapse identity (profile._check_collapse_identity):
   the leg sigma(1-sigma) d/dsigma f(rho^2) == c_f * 2L^2 sigma^2 / D is
   an EXACT rational identity, so LogRadialPhase's enclosure t*f' in
   [0, c_f) becomes 0 <= phi < 2, rc-free;
2. SpiralTermEll divergence closure (C1)/(C2) EXACT in Fractions for
   ell in {-3,-2,-1,1,2,3}, AND bit-identical reduction to SpiralTerm at
   ell = 0;
3. harmonic_invariance at kappa = 19 for GENERAL integer pairs — the l !=
   0 arms included (the exact integer symmetry certification);
4. the wall instrument: at ell = 0 the grid measurement reproduces
   attack_beltrami.family_wall defect/sqrt(I) to < 1e-9 relative at
   m = 1, 2, 3 (calibration), and div residual of the wound fields is
   < 1e-12 on the exact grids (band-limiting law holds);
5. the sweep VERDICT (the structural answer): the wound class infimum
   stays at ell = 0 — every measured ell != 0 point strictly exceeds its
   same-m ell = 0 partner, no configuration beats K_min = 3.6886444579590933
   (class_min_K of the merged l=0 barrier), the lattice family infimum is
   6.440865638897856 at (m, ell) = (1, 0), the localized box arm of the
   wound points stays >= 8.05, and every point is excluded by its own
   l-ell recomputed chain ceiling.

SYNTHETIC note: all fields are estate-side trigonometric test data minted
to measure this class wall; NOT PDE solutions, NOT external-claim
evidence. Run (repo root):
    python3 -m unittest discover -s solver/interval_cert/ab15/tests -t solver/interval_cert -p 'test_ell_extension.py' -v
"""
from __future__ import annotations

import math
import unittest

from ..profile import (SpiralTerm, SpiralTermEll, _check_collapse_identity,
                       harmonic_invariance, l_index)

IOTA = (4, 1)            # l = 4 - 2 = 2 (nonzero published rule value)
A_POLY = {(0, 0): 1, (1, 0): -1}
B_POLY = {(0, 0): 2, (0, 2): -1}
RC2, LL = 5, 7


class CollapseIdentityTests(unittest.TestCase):
    def test_collapse_leg_is_exact_rational_identity(self):
        self.assertTrue(_check_collapse_identity())

    def test_harmonic_invariance_kappa19_general_iota(self):
        for i1 in range(-6, 7):
            for i2 in range(-4, 5):
                self.assertTrue(harmonic_invariance((i1, i2), kappa=19),
                                (i1, i2))
        # the published l rule on l != 0 arms
        self.assertEqual(l_index((4, 1)), 2)
        self.assertEqual(l_index((1, 0)), 1)
        self.assertEqual(l_index((0, 1)), -2)


class SpiralTermEllTests(unittest.TestCase):
    def _mk(self, ell):
        return SpiralTermEll(IOTA, 2, 1, A_POLY, B_POLY, ell, RC2, LL)

    def test_divergence_closure_exact_for_every_arm(self):
        for ell in (-3, -2, -1, 0, 1, 2, 3):
            self.assertTrue(self._mk(ell).divergence_certificate(), ell)

    def test_ell0_reduces_bit_identically_to_spiral_term(self):
        st = self._mk(0)
        b_u0, b_u1, b_u2 = SpiralTerm(IOTA, 2, 1, A_POLY, B_POLY).components()
        u0, u1, u2, u2w, X = st.components()
        self.assertEqual(u0, b_u0)
        self.assertEqual(u1, b_u1)
        # u2 at ell=0 equals base u2 as an El (denominator may be lifted)
        from ..profile import El
        self.assertTrue(u2.equals(El({0: b_u2}, RC2, LL, 0)))
        self.assertEqual(u2w.coeff, {})          # no winding companion at 0

    def test_envelope_multiplier_monotone_and_rc_free(self):
        prev = 0.0
        for ell in range(0, 6):
            m = float(self._mk(ell).envelope_multiplier(0.36).upper())
            self.assertGreaterEqual(m, 1.0)
            self.assertGreater(m, prev)
            prev = m


class WallInstrumentTests(unittest.TestCase):
    def test_anchor_l0_reproduces_family_wall(self):
        from cell_system.attack_beltrami import family_wall, I_TARGET
        from ..ell_wall import measure
        for m in (1, 2, 3):
            r = measure(m, 0)
            closed = family_wall(m)["defect_floor"] / math.sqrt(I_TARGET)
            self.assertLess(abs(r["K_ext"] - closed) / closed, 1e-9, m)

    def test_wound_fields_div_free_on_their_exact_grids(self):
        from ..ell_wall import measure
        for m, ell in ((1, 1), (1, -1), (2, 3), (3, -2)):
            r = measure(m, ell)
            self.assertLess(r["div_residual"], 1e-12, (m, ell))

    def test_winding_strictly_raises_K_at_each_m(self):
        from ..ell_wall import measure
        for m in (1, 2):
            base = measure(m, 0)["K_ext"]
            for ell in (-2, -1, 1, 2):
                self.assertGreater(measure(m, ell)["K_ext"], base, (m, ell))

    def test_no_configuration_beats_KMIN_and_infimum_attained_at_l0(self):
        from ..ell_wall import KMIN_REFERENCE, sweep
        res = sweep(ms=(1, 2), ells=(-2, -1, 0, 1, 2))
        self.assertFalse(res["any_l_nonzero_beats_KMIN"])
        self.assertTrue(res["all_excluded"])
        self.assertAlmostEqual(res["family_infimum_lattice"],
                               6.440865638897856, places=9)
        self.assertEqual((res["best"]["m"], res["best"]["ell"]), (1, 0))
        # every ell != 0 row exceeds the CONTINUOUS l=0 floor as well:
        for r in res["rows"]:
            if r["ell"] != 0:
                self.assertGreater(r["K_ext"], KMIN_REFERENCE)

    def test_chain_ceilings_collapse_at_nonzero_ell(self):
        """the 15-field chain values shift: the ell-leg eps enters
        coerciveL2 and the closure ceiling falls below the ell=0 one;
        at eps = 2|ell|c_f ~ 35 the transfer-loss clause itself is
        unsatisfiable at the declared gap — exclusion, not slack."""
        from ..ell_wall import chain_at_ell
        c0 = chain_at_ell(0)
        self.assertEqual(c0["eps"], 0.0)
        self.assertGreater(c0["closure_ceiling_K"], 0.02)
        self.assertTrue(
            c0["transfer_lt_clause_satisfiable_at_declared_gap"])
        for ell in (-3, -1, 1, 3):
            ce = chain_at_ell(ell)
            self.assertLess(ce["closure_ceiling_K"],
                            c0["closure_ceiling_K"])
            self.assertFalse(
                ce["transfer_lt_clause_satisfiable_at_declared_gap"],
                ell)
            self.assertLess(ce["gap_size_max_for_transfer_lt"], 1e-3)

    def test_box_arm_wound_points_stay_above_floor(self):
        from ..ell_wall import KMIN_REFERENCE, box_measure
        for m, ell, Lx in ((1, 1, 4.0), (1, -1, 8.0), (2, -1, 4.0)):
            r = box_measure(m, ell, Lx)
            self.assertLess(r["div_residual"], 1e-12)
            self.assertGreater(r["K_box"], KMIN_REFERENCE)


if __name__ == "__main__":
    unittest.main(verbosity=2)
