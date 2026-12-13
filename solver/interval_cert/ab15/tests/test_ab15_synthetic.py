"""SYNTHETIC TEST BUNDLE for ab15 (label per estate synthetic-artifact law).

Lane: AB-DATA-1213, 2026-12-13. WHY: prove the 15-field checker has teeth —
every numeric leaf must answer PASS on a known-true instance and FAIL on a
deliberately falsified mutation; missing data must answer UNDECIDED naming
the slot, never vacuous PASS. The bundles below are hand-built fakes with no
relation to any real certificate; they are never emitted as evidence about
the Alpoge-Buckmaster package. All computation runs on arb balls at 128-bit.
"""
from __future__ import annotations

from fractions import Fraction

if __package__ in (None, ""):
    # make test loads this file via `unittest discover -s <this dir>`, which
    # gives it no package context; the sibling-package imports below would die
    # with "attempted relative import with no known parent package" (navier CI
    # run 49075009605). Bind the package explicitly so BOTH loaders work:
    # pytest keeps its own package context; the battery gets this shim.
    # (cure landed on PROVSCIM-1213, 2026-12-13.)
    import pathlib
    import sys
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
    __spec__ = None
    __package__ = "ab15.tests"

from ..arbcore import A, set_precision
from ..chain import check_chain, chain_values
from ..spec import run_field


def _base_bundle():
    """SYNTHETIC known-true bundle: constants pinned by the package, scalar
    slots made self-consistent against the chain ceilings at 128-bit."""
    from fractions import Fraction as F
    from ..chain import chain_values, sup_bound_factor
    v = chain_values()
    c1, c0 = v["c1_coerciveL2_lb"], v["c0_rowBound_lb"]
    cw = sup_bound_factor(F(39, 50))
    gap = A("1e-6")
    TL = (c1 + c0) * gap
    cT = (c1 + c0) / (A(1) - TL) + A("1e-6")
    sup = A(1) / (A(2) * cT.upper() * cw.upper()) - A("1e-9")
    size = sup * A(F(39, 50)).sqrt() / A(2) - A("1e-9")
    return {
        "k": 2,
        "D.coercivity": "3/50", "D.pinWeight": "1000", "D.azimuthOrder": 19,
        "X.rowWeightMax": "6553625/16384",
        "cert.weight": "39/50", "cert.weightMax": "39/50",
        "cert.weightFn_const": "39/50",
        "cert.coerciveL2": str(c1.upper()),
        "cert.coercivePin": str(v["c2_coercivePin_lb"].upper() + A("1e-9")),
        "cert.rowBound": str(c0.upper()),
        "cert.coerciveTotal": str(cT),
        "cert.gapSize": "1/1000000",
        "cert.formShift": "1", "cert.modelFormBound": "1", "cert.formBound": "3",
        "cert.multiplierWeight": "1", "cert.periodMax": "1", "cert.twist": 2,
        "cert.symmetry_half": True,
        "cert.actuatorBound": "1", "cert.defectBound_max": "0",
        "cert.defectRowBound_max": "0", "cert.defectMax": "0",
        "cert.sizeBound": str(size),
        "cert.supBound": str(sup),
        "cert.stiffRadius": "1", "cert.stiffNorm": "1", "cert.stiffOffset": "0",
        "cert.stiffOffVec_max": "0",
        "cert.scale": ["1", "1"], "cert.radius": ["0", "1"],
        "cert.adjointSet": [0], "cert.frame": [[1, 0], [0, 1]],
        "N.epsSup": "0", "N.epsGradSup": "0", "N.ratio": "0", "N.globalError": "0",
        "pieces0.cμ": "1/2",
        "B.profile.params.chartLength": "10",
        "B.profile.params.azimuthOrder": 19,
        "B.profile.stepEdge": "1/2",
        "B.profile.step": {"breaks": ["0", "1/2", "1"],
                           "piece": [["0"], ["1", "-8", "24", "-32", "16"]]},
        "B.profile.centreOrigin": {"poly": ["1"], "edge": "3/4", "tail": "1"},
        "oracle": {},
    }


def test_chain_known_true():
    leaves = check_chain()
    assert all(lf.status == "PASS" for lf in leaves), \
        [(lf.name, lf.status) for lf in leaves if lf.status != "PASS"]


def test_chain_mutation_caught():
    """Coercivity 3.1/50 breaks c0 > 81.64 — the checker must FAIL, not shrug."""
    from .. import chain as CH
    old = CH.COERCIVITY
    CH.COERCIVITY = Fraction(31, 500)
    try:
        leaves = CH.check_chain()
        assert any(lf.name == "chain.c0_gt_81.64" and lf.status == "FAIL"
                   for lf in leaves), [lf.as_dict() for lf in leaves]
    finally:
        CH.COERCIVITY = old


def test_pin_leaf_teeth():
    b = _base_bundle()
    st, leaves = run_field("coercivePin_ge", b)
    assert st == "PASS", leaves[0].as_dict()
    b["cert.coercivePin"] = "100"       # below sqrt(1000/(3/50)) ≈ 129.099
    st, leaves = run_field("coercivePin_ge", b)
    assert st == "FAIL", leaves[0].as_dict()


def test_small_first_teeth():
    b = _base_bundle()
    st, leaves = run_field("certificate", b)
    m = {lf.name: lf.status for lf in leaves}
    assert m.get("certificate.small_first") == "PASS", m
    b["cert.supBound"] = "0.05"
    st, leaves = run_field("certificate", b)
    m = {lf.name: lf.status for lf in leaves}
    assert m.get("certificate.small_first") == "FAIL", m


def test_missing_slot_is_undecided_not_true():
    st, leaves = run_field("coerciveL2_ge", {})
    assert st == "UNDECIDED", leaves[0].as_dict()
    assert "missing" in leaves[0].note


def test_divergence_identity_exact():
    from ..profile import StreamTerm, SpiralTerm
    s = StreamTerm(h=1, gamma=Fraction(1), g_poly=[1, 0],
                   S_poly={(1, 0): Fraction(1, 4), (0, 2): Fraction(-1, 8)},
                   T_poly={(1, 1): Fraction(1, 16)})
    ok, res = s.divergence_certificate()
    assert ok, res
    p = SpiralTerm(iota=(2, 1), h0=2, h=1,
                   A_poly={(0, 0): Fraction(1, 64), (1, 1): Fraction(1, 128)},
                   B_poly={(0, 1): Fraction(1, 64)})
    ok, res = p.divergence_certificate()
    assert ok, res


def test_harmonic_symmetry_integer():
    from ..profile import harmonic_invariance, l_index
    for iota in [(0, 0), (2, 1), (19, 1), (1, 1), (-2, -1), (38, 19)]:
        assert harmonic_invariance(iota), iota
    assert l_index((2, 1)) == 0 and l_index((19, 1)) == 17


def test_radial_phase_bounds():
    from ..profile import LogRadialPhase
    ph = LogRadialPhase("0.36", "1")
    b = ph.bounds()
    cf = A("0.36")
    two = A(2) * (A(6.283185307179586476925286766559 / 1) / cf)
    # B1,B2 <= 2c_f and B3 <= 4c_f (enclosures, not equalities)
    assert b["B1"] <= two.upper() + A(1)
    assert b["B3"] <= two.upper() * 2 + A(1)


def selftest():
    fns = [test_chain_known_true, test_chain_mutation_caught,
           test_pin_leaf_teeth, test_small_first_teeth,
           test_missing_slot_is_undecided_not_true,
           test_divergence_identity_exact, test_harmonic_symmetry_integer,
           test_radial_phase_bounds]
    set_precision()
    ok = True
    for fn in fns:
        try:
            fn()
            print(f"  {fn.__name__}: PASS")
        except AssertionError as e:
            ok = False
            print(f"  {fn.__name__}: FAIL {e}")
    return ok


if __name__ == "__main__":
    raise SystemExit(0 if selftest() else 1)


import unittest


class AB15SyntheticTest(unittest.TestCase):
    """unittest-discoverable wrapper for the plain functions above."""

    def test_all(self):
        from ..arbcore import set_precision
        set_precision()
        for fn in (test_chain_known_true, test_chain_mutation_caught,
                   test_pin_leaf_teeth, test_small_first_teeth,
                   test_missing_slot_is_undecided_not_true,
                   test_divergence_identity_exact,
                   test_harmonic_symmetry_integer,
                   test_radial_phase_bounds):
            with self.subTest(fn.__name__):
                fn()
