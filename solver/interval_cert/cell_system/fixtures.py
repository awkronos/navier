"""SYNTHETIC — test fixture generator for the cell-system verifier.

Origin: lane CELLATTACK-1213, 2026-12-13, exists to exercise the fifteen
field checkers end to end. These certificates are ALGEBRAICALLY consistent
assignments (data + envelopes chosen so the published clause families are
decidable), NOT numerical Navier–Stokes solutions and NOT blow-up
witnesses: the defect/shift/adjoint grids here are zero or trivial fields
whose declared envelopes enclose themselves. They certify the VERIFIER,
not any PDE datum. Quarantine law observed: this file lives under the
test surface of solver/interval_cert/cell_system, never under a fixture
or kernel path, and no measurement taken from it is a claim about the
external route.

Tuning against the published pins (coercivity 3/50, pinWeight 1000,
weight 39/50):
  F6 forces coercivePin >= sqrt(1000/(3/50)) ~ 129.0994
  F5 at epsSup=epsGradSup=0.1, ratio=0.01, cMu0=1 forces
     coerciveL2 >= 20.23
  F7 small_first then forces supBound < 1/(2*coerciveTotal*sbf) and
  small_second/third couple supBound >= ~2.3*sizeBound — the fixture
  numbers below satisfy the full scalar web with margin.
"""
from __future__ import annotations

import base64
import math
import struct
from fractions import Fraction

NS = 4          # sigma samples
NY = 4          # per axis
CELL = "1"      # torus side
PERIOD = "1"


def _f64(vals) -> str:
    return base64.b64encode(struct.pack(f"<{len(vals)}d", *vals)).decode()


def block(kind, values, *, pointwise="0", quadrature="0",
          shape=(NS, NY, NY, NY), period=PERIOD, cell=CELL):
    comps = {"scalar": 1, "vector": 3, "matrix": 9}[kind]
    flat = []
    for v in values:
        if isinstance(v, (list, tuple)):
            assert len(v) == comps, (kind, len(v), comps)
            flat.extend(v)
        else:
            flat.extend([v] + [0.0] * (comps - 1))
    return {"kind": kind, "period": period, "shape": list(shape),
            "cell": [cell, cell, cell], "pointwise": pointwise,
            "quadrature": quadrature, "data_b64": _f64(flat)}


def _grid_points(shape):
    ns, n1, n2, n3 = shape
    for a in range(ns):
        for b in range(n1):
            for c in range(n2):
                for d in range(n3):
                    yield (a / ns, b / n1, c / n2, d / n3)


def shear_grad_matrices():
    """u(y) = (sin 2pi y2, 0, 0): grad = [[0, 2pi cos 2pi y2, 0],[0,0,0],[0,0,0]].
    Row-major 9-tuple. Trig sampled on a 4-point grid is exact at the
    cos^2 level, so quadrature envelope 0 is honest for |grad|^2 =
    (2pi cos)^2; the pointwise envelope 0.8 covers nearest-node
    interpolation of cos (derivative bound 2pi over half-cell 1/8:
    2pi/8 = 0.785 < 0.8)."""
    out = []
    for (_s, _y0, y1, _y2) in _grid_points((NS, NY, NY, NY)):
        g = 2 * math.pi * math.cos(2 * math.pi * y1)
        out.append([0.0, g, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0])
    return out


def build(overrides: dict | None = None, *, mode: str = "good") -> dict:
    """mode: good | fail_pin | fail_l2 | wide_shift | bad_frame |
    bad_bytes — each mutates exactly one family to prove the checker
    fires."""
    zero_v = [([0.0, 0.0, 0.0]) for _ in range(NS * NY * NY * NY)]
    zero_m = [([0.0] * 9) for _ in range(NS * NY * NY * NY)]
    zero_s = [0.0 for _ in range(NS * NY * NY * NY)]

    cert = {
        "schema": "awkronos.cell-certificate/v1",
        "binding": {"claim": "synthetic-fixture/CELLATTACK-1213"},
        "k": 4,
        "constants": {
            "coercivity": "3/50", "pinWeight": "1000", "weight": "39/50",
            "weightFn": "39/50",
            "rowWeightMax": str(Fraction(400) * (1 + Fraction(1, 2 ** 18))),
            "azimuthOrder": 3, "twist": 2,
        },
        "adjoint_set": [0, 1],
        "scalars": {
            "multiplierWeight": "1", "gapSize": "0.01", "formShift": "0.005",
            "rowBound": "1", "weightMax": "0.8", "coerciveL2": "25",
            "coercivePin": "130", "coerciveTotal": "40", "decay": "0.1",
            "periodMax": "1", "actuatorBound": "0.1",
            "modelFormBound": "0.09", "formBound": "0.1", "defectMax": "0",
            "sizeBound": "0.01", "supBound": "0.03", "stiffRadius": "0.2",
            "stiffNorm": "2", "stiffOffset": "0.1", "frameFreqMin": "1",
        },
        "per_adjoint": {
            "0": {"radius": "0.5", "scale": "1", "adjointL2": "0.1",
                  "adjointDefect": "1", "adjointQuad": "0.001",
                  "adjointOffset": "0", "coordBound": "0.5",
                  "potentialNumbers": {"theta": "0.1", "phiGrad": "0.1",
                                       "flux": "0.1", "remainder": "0.1"},
                  "defect": {
                      "fitted_set": [], "free_weight": {"2": "1", "3": "1"},
                      "coord_bound": {"2": "0.5", "3": "0.5"},
                      "period_rate": {"2": "0", "3": "0"},
                      "fitted_numbers": {},
                      "freeValue": "1", "freeDual": "1", "timeDual": "1",
                      "pinError": "0.1", "pinRound": "0.1",
                      "pinCoefNorm": "0.1"}},
            "1": {"radius": "0.5", "scale": "1", "adjointL2": "0.1",
                  "adjointDefect": "1", "adjointQuad": "0.001",
                  "adjointOffset": "0", "coordBound": "0.5",
                  "potentialNumbers": {"theta": "0", "phiGrad": "0",
                                       "flux": "0", "remainder": "0"}},
            "2": {"radius": "0", "scale": "1"},
            "3": {"radius": "0", "scale": "1"},
        },
        "per_param": [{
            "label": "q0", "q": ["0", "0", "0", "0"], "period": "1",
            "defectBound": "0", "defectRowBound": "0",
            "targetGapNorm": "0", "multiplier": ["0", "0", "0", "0"],
            "adjointErrorNorm": {"0": "0.001", "1": "0.001"},
        }],
        "param_sup": {"defectBound": "0", "defectRowBound": "0",
                      "targetGapNorm": "0", "period": "1",
                      "adjointErrorNorm": "0.001",
                      "param_sup_envelope": "0"},
        "coercive": {"epsSup": "0.1", "epsGradSup": "0.1", "ratio": "0.01",
                     "globalError": "0.1", "cMu0": "1"},
        "shift": {"centreSup": "0", "centreGrad": "0", "boxSup": "0",
                  "boxGrad": "0"},
        "frozen": {"strainLower": "0", "gradCubic": "0"},
        "adjoint_quad": {"0": {"cubic": False, "sizeNum": "0"},
                         "1": {"cubic": True, "sizeNum": "0"}},
        "kappa": {"costs": ["0.001"], "pair_surrogate": ["0.001"]},
        "multiplier_affine": {
            "A": [[("1" if i == j else "0") for j in range(4)]
                  for i in range(4)],
            "b": ["0", "0", "0", "0"]},
        "frame": {"matrix": [[("1" if i == j else "0") for j in range(4)]
                             for i in range(4)],
                  "inverse": [[("1" if i == j else "0") for j in range(4)]
                              for i in range(4)]},
        "symmetries": {"labels": [f"sig{i}" for i in range(19)],
                       "half_turn_present": True, "amp_pairs": []},
        "grids": {
            "shift_centre_diff": block("vector", zero_v),
            "shift_centre_grad": block("matrix", zero_m),
            "shift_box_diff": block("vector", zero_v),
            "shift_box_grad": block("matrix", zero_m),
            "defect_norm": block("vector", zero_v),
            "defect_rows": block("scalar", zero_s),
            "actuator_sum": block("vector", zero_v),
            "eps_sum_wt": block("scalar", zero_s),
            "eps_grad_sum_wt": block("scalar", zero_s),
            "mu_ratio_lhs": block("scalar", zero_s),
            "mu_ratio_rhs": block("scalar", [1.0] * (NS * NY * NY * NY)),
            "conv_defect": block("scalar", zero_s),
            "adjoint_uniform_q_0": block("vector", zero_v),
            "adjoint_uniform_q_1": block("vector", zero_v),
            "adjoint_quad_uniform_q_0": block("vector", zero_v),
            "adjoint_quad_uniform_q_1": block("matrix", zero_m),
            "profile_grad": block("matrix", shear_grad_matrices(),
                                  pointwise="0.8", quadrature="0"),
            "model_grad_uniform_q": block("matrix", zero_m),
            "model_jacob_uniform_q": block("matrix", zero_m),
            "weight_fn": block("scalar", [0.79] * (NS * NY * NY * NY),
                               pointwise="0.001"),
        },
        "links": [],
    }

    if mode == "fail_pin":
        cert["scalars"]["coercivePin"] = "129"      # < sqrt(50000/3)
    elif mode == "fail_l2":
        cert["coercive"]["epsSup"] = "3.0"          # breaks F5 + mu family
        cert["scalars"]["coerciveL2"] = "20"
    elif mode == "wide_shift":
        cert["grids"]["eps_sum_wt"] = block("scalar", zero_s,
                                            pointwise="0.1")
        cert["coercive"]["epsSup"] = "0.1"
        # bound equals the declared envelope: the sup ball is the SAME
        # positive-radius ball as the bound at every rung -> WIDE by
        # construction (strict comparison undecidable from the bytes)
    elif mode == "bad_frame":
        cert["frame"]["inverse"] = [
            [("1" if i == j else "0") for j in range(4)] for i in range(4)]
        cert["frame"]["inverse"][0][0] = "2"
    elif mode == "bad_bytes":
        cert["links"] = [{"kind": "bytes_eq", "a": "defect_norm",
                          "b": "actuator_sum"}]
        g = cert["grids"]["actuator_sum"]
        raw = bytearray(base64.b64decode(g["data_b64"]))
        raw[0] ^= 1
        g["data_b64"] = base64.b64encode(bytes(raw)).decode()
    elif mode == "fail_small_first":
        cert["scalars"]["supBound"] = "0.5"
    elif mode == "fail_nontrivial":
        cert["grids"]["profile_grad"] = block("matrix", zero_m)
        cert["scalars"]["sizeBound"] = "0.01"

    if overrides:
        _deep_update(cert, overrides)
    return cert


def _deep_update(dst: dict, src: dict):
    for k, v in src.items():
        if isinstance(v, dict) and isinstance(dst.get(k), dict):
            _deep_update(dst[k], v)
        else:
            dst[k] = v
