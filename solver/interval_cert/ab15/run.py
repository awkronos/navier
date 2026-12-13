"""AB-DATA-1213 verifier driver.

Usage (from repo root, with python-flint installed):

  python -m solver.interval_cert.ab15.run --paper-constants
  python -m solver.interval_cert.ab15.run --selftest
  python -m solver.interval_cert.ab15.run --bundle FILE.json
  python -m solver.interval_cert.ab15.run --candidate      # profile-family attack

Every mode emits the per-field verdict table + machine-readable JSON.
"""
from __future__ import annotations

import argparse
import json
import sys

from .arbcore import A, set_precision
from .chain import check_chain, chain_values
from .spec import FIELD_ORDER, run_field


# ------------------------------------------------------------- candidate bundle
def build_candidate_bundle():
    """An honest candidate: the published analytic form instantiated with
    kappa=19, S_bar=9/25, rc=1, L=10, the (B.8) stream term (h=1) and one
    l=0 spiral term iota=(2,1), h0=2, h=1, small rational polynomials.
    Scalar certificate numbers are the paper-pinned constants where the
    package pins them, and otherwise choices CONSISTENT WITH OUR OWN
    128-bit envelopes (each stated). The real certificate's
    cell/tree/assembly data are absent by design, so the fields quantifying
    over them report UNDECIDED/STRUCT naming the exact missing slot."""
    from fractions import Fraction as F
    from . import profile as PF
    from .spec import (gap_grad_coeff, shift_grad_coeff, adjoint_quad_coeff,
                       sup_bound_factor)

    S_bar = F(9, 25)          # published S̄ ≈ 0.36 (C.1)
    rc2 = F(1)
    L = F(10)
    e = F(1, 2 ** 30)         # amplitude scale of the hand-built profile
    stream = PF.StreamTerm(h=1, gamma=e,
                           g_poly=[1],                    # g ≡ 1 (C², g(0)=1 ✓)
                           S_poly={(1, 0): e, (0, 2): -e},
                           T_poly={(1, 1): e})
    spiral = PF.SpiralTerm(iota=(2, 1), h0=2, h=1,
                           A_poly={(0, 0): e, (1, 1): e},
                           B_poly={(0, 1): e})
    rings = [(F(0), F(1, 4)), (F(1, 4), F(1, 2)), (F(1, 2), F(3, 4)),
             (F(3, 4), F(19, 20))]
    etas = [(F(-1), F(0)), (F(0), F(1))]
    env = PF.field_envelopes([stream, spiral], L, rings, etas)
    ph = PF.LogRadialPhase(S_bar, rc2)
    lb = ph.bounds()
    div_ok = (stream.divergence_certificate()[0]
              and spiral.divergence_certificate()[0])
    sym_ok = all(PF.harmonic_invariance(i) for i in [(0, 0), (2, 1), (-2, -1)])

    v = chain_values()
    w, cov = A(F(39, 50)), A(F(3, 50))
    # self-consistent scalars from OUR envelopes (all differences at the
    # candidate amplitude scale):
    centre_sup, centre_grad = env[0], env[1]
    box_sup, box_grad = env[0], env[1]
    eps_sup, eps_grad = env[0], env[1]
    lhs_l2 = ((A(1) + eps_sup + eps_grad / w.sqrt()) ** 2 / cov
              + A(0) / A(F(1, 2))).sqrt() / cov.sqrt()
    cw = sup_bound_factor(w)
    gap_size = (gap_grad_coeff(w, False) * centre_grad + centre_sup / w.sqrt()
                + gap_grad_coeff(w, True) * box_grad + box_sup / w.sqrt()) + A("1e-12")
    form_shift = (shift_grad_coeff(w, False) * centre_grad
                  + centre_sup / (A(2) * w.sqrt())
                  + shift_grad_coeff(w, True) * box_grad
                  + box_sup / (A(2) * w.sqrt())) + A("1e-12")
    TL = (lhs_l2 + v["c0_rowBound_lb"]) * gap_size
    if TL.upper() >= A(1).lower():
        # envelope budget cannot meet transferLoss < 1: keep the choice and let
        # the checker FAIL the leaf — reported as a precision/data result.
        TL = A(F(1, 2))
    coercive_total = ((lhs_l2.upper() + v["c0_rowBound_lb"].upper())
                    / (A(1) - TL.upper())).upper() + A("1e-6")
    sup_bound = A(1) / (A(2) * coercive_total.upper() * cw.upper()) - A("1e-12")
    grad_cubic = env[1] + A(1)
    strain_lower = A("1e-3")
    model_form_bound = (strain_lower / w
                        + A(2) / A(3).sqrt() * grad_cubic / (A(2) * w.sqrt())
                        + A("1e-9"))
    actuator_bound = env[0] * A(4) + A("1e-9")
    pmt = A("0.37") / A(2)
    Xsmall = (A(1) / w.lower() + A(2) * pmt * model_form_bound.upper()
              + A(2) * pmt * (actuator_bound / A(1))
              + A(2) * pmt / coercive_total.lower())
    size_bound = sup_bound / (A(4) * Xsmall).sqrt() * A("0.99")
    aqc = adjoint_quad_coeff(w, False)
    size_num = A(1)
    return {
        "k": 2,
        "D.coercivity": "3/50",
        "D.pinWeight": "1000",
        "D.azimuthOrder": 19,
        "D.givenLabels": [[0, 0], [2, 1], [-2, -1]],
        "X.rowWeightMax": "6553625/16384",
        "cert.weight": "39/50",
        "cert.weightFn_const": "39/50",
        "cert.weightMax": "39/50",
        "cert.coerciveL2": _s(lhs_l2 + A("1e-9")),
        "cert.coercivePin": _s(v["c2_coercivePin_lb"] + A("1e-9")),
        "cert.rowBound": _s(v["c0_rowBound_lb"] + A("1e-9")),
        "cert.coerciveTotal": _s(coercive_total),
        "cert.gapSize": _s(gap_size),
        "cert.formShift": _s(form_shift),
        "cert.modelFormBound": _s(model_form_bound),
        "cert.formBound": _s(model_form_bound + form_shift + A("1e-9")),
        "cert.multiplierWeight": "1",
        "cert.periodMax": "0.37",
        "cert.twist": 2,
        "cert.symmetry_half": True,
        "cert.actuatorBound": _s(actuator_bound),
        "cert.sizeBound": _s(size_bound),
        "cert.supBound": _s(sup_bound),
        "cert.defectBound_max": "0",
        "cert.defectRowBound_max": "0",
        "cert.defectMax": "0",
        "cert.stiffRadius": "1",
        "cert.stiffNorm": "1",
        "cert.stiffOffset": "0",
        "cert.stiffOffVec_max": "0",
        "cert.scale": ["1", "1"],
        "cert.radius": ["0", "1"],
        "cert.adjointSet": [0],
        "cert.frame": [[1, 0], [0, 1]],
        "cert.adjointQuad": [_s(aqc * size_num + A("1e-9"))],
        "cert.adjointQuad_min": _s(aqc * size_num),
        "cert.adjointL2_min": _s(size_num),
        "cert.adjointDefect_min": "0",
        "N.epsSup": _s(eps_sup),
        "N.epsGradSup": _s(eps_grad),
        "N.ratio": "0",
        "N.globalError": "0",
        "N.centreSup": _s(centre_sup),
        "N.centreGrad": _s(centre_grad),
        "N.boxSup": _s(box_sup),
        "N.boxGrad": _s(box_grad),
        "pieces0.cμ": "1/2",
        "B.modelForm.strainLower": _s(strain_lower),
        "B.modelForm.gradCubic": _s(grad_cubic),
        "B.adjointQuad.sizeNum": [_s(size_num), "0"],
        "B.adjointQuad.cubicForm": [False, False],
        "B.profile.params.chartLength": _s(A(L)),
        "B.profile.params.azimuthOrder": 19,
        "B.profile.stepEdge": "1/2",
        "B.profile.step": {"breaks": ["0", "1/2", "1"],
                           "piece": [["0"], ["1", "-8", "24", "-32", "16"]]},
        "B.profile.centreOrigin": {"poly": ["1"], "edge": "3/4", "tail": "1"},
        "B.profile.centre.keys": [[0, 0, 0], [2, 1, 0], [-2, -1, 0]],
        "B.profile.centre.amp": {"0,0,0": {"lowOrder": 2, "highOrder": 1},
                                 "2,1,0": {"lowOrder": 2, "highOrder": 1},
                                 "-2,-1,0": {"lowOrder": 2, "highOrder": 1}},
        "B.adjointFields.fields": [{"0,0,0": {"highOrder": 3}}],
        "O.freqCentre": "25/9",
        "O.freqTangent": ["0", "0"],
        "entries.centrePeriod": ["9/25", "9/25"],
        "entries.periodRates": [["0", "0"]],
        "entries.fittedSets": [[], []],
        "offsetSum": ["0", "0"],
        "cert.adjointOffset": ["0", "0"],
        "bounds[0].harmonics": [[0, 0], [2, 1], [-2, -1]],
        "oracle": {
            "radial_phase": f"B1={lb['B1']},B2={lb['B2']},B3={lb['B3']}",
            "divergence_free": div_ok,
            "symmetry_integer": sym_ok,
            "centre_sup_margin": _f(env[0]),
            "box_sup_margin": _f(box_sup),
            "centre_grad_margin": _f(centre_grad),
            "box_grad_margin": _f(box_grad),
        },
        "notes": {
            "candidate": "hand-built profile-family instance (l=0 sectors only, "
                         "tiny rational amplitudes); the real certificate's "
                         "cell/tree/assembly data are absent by design",
            "divergence_free_identity_exact": div_ok,
            "harmonic_symmetry_exact": sym_ok,
            "envelopes_C0_C1_C2": [str(env[0]), str(env[1]), str(env[2])],
        },
    }


def _f(x):
    if not hasattr(x, "upper"):
        x = A(x)
    return x


def _s(x):
    return str(_f(x).upper())


# --------------------------------------------------------------------- drivers
def run(bundle, title):
    table, all_leaves = {}, []
    for name in FIELD_ORDER:
        st, leaves = run_field(name, bundle)
        table[name] = st
        all_leaves.extend(lf if isinstance(lf, dict) else lf.as_dict()
                          for lf in leaves)
    print(f"== {title}")
    for name in FIELD_ORDER:
        print(f"  {name:20s} {table[name]}")
    return table, all_leaves


def main(argv=None):
    ap = argparse.ArgumentParser(prog="ab15.run")
    ap.add_argument("--bundle", help="JSON certificate bundle to verify")
    ap.add_argument("--candidate", action="store_true",
                    help="verify a self-built profile-family candidate bundle")
    ap.add_argument("--paper-constants", action="store_true",
                    help="verify the published fixed-constants chain only")
    ap.add_argument("--selftest", action="store_true",
                    help="known-true / known-false synthetic checks")
    ap.add_argument("--out", help="write full JSON verdict here")
    ap.add_argument("--dump-bundle", action="store_true",
                    help="with --candidate: also write the bundle JSON to --out")
    args = ap.parse_args(argv)
    set_precision()

    if args.paper_constants:
        leaves = check_chain()
        table = {"chain": _fold(leaves)}
        _print_table(table, "Paper fixed-constants chain "
                            "(B.22/7.21/7.25/7.26/7.27 faces)")
        for lf in leaves:
            print("   ", lf.name, lf.status,
                  f"margin={lf.margin}" if lf.margin is not None else "")
        _write(args.out, table, [lf.as_dict() for lf in leaves])
        return 0 if all(lf.status == "PASS" for lf in leaves) else 1

    if args.selftest:
        from .tests.test_ab15_synthetic import selftest
        ok = selftest()
        print("SELFTEST", "PASS" if ok else "FAIL")
        return 0 if ok else 1

    if args.candidate:
        bundle = build_candidate_bundle()
        table, leaves = run(bundle, "candidate profile-family bundle")
        if args.dump_bundle and args.out:
            json.dump(bundle, open(args.out, "w"), indent=1, default=str)
        else:
            _write(args.out, table, leaves)
        return 0

    if args.bundle:
        bundle = json.load(open(args.bundle))
        table, leaves = run(bundle, f"bundle {args.bundle}")
        _write(args.out, table, leaves)
        return 0

    ap.print_help()
    return 2


def _fold(leaves):
    if any(lf.status == "FAIL" for lf in leaves):
        return "FAIL"
    if any(lf.status == "UNDECIDED" for lf in leaves):
        return "UNDECIDED"
    if all(lf.status == "PASS" for lf in leaves):
        return "PASS"
    return "STRUCT"


def _print_table(table, title):
    print(f"== {title}")
    for k, v in table.items():
        print(f"  {k:20s} {v}")


def _write(path, table, leaves):
    if not path:
        return
    json.dump({"fields": table, "leaves": leaves}, open(path, "w"), indent=1)


if __name__ == "__main__":
    sys.exit(main())
