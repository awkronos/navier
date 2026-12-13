"""CELLATTACK-1213 witness-attack harness: the scalar coupling web.

The fifteen fields, projected onto their SCALAR coordinates at the
published pins (coercivity = 3/50, pinWeight = 1000, weight = 39/50),
force a chain of necessary bounds. This module computes, by the same
sound ball law as the verifier:

  (i)  the NECESSARY lower bounds each bound field inherits
       (coerciveL2, coercivePin, coerciveTotal, supBand for supBound,
        sizeBand for sizeBound) as functions of the free enclosure data
       (epsSup, epsGradSup, ratio, cMu0, rowBound, gapSize);
  (ii) the profile-energy ceiling sizeBound < sqrt(weight * I(q) / 4)
       coming from the NONTRIVIAL clause (I(q) = int |D profile_q|^2),
       so a candidate self-similar profile with measured energy I can
       only carry sizeBound below that ceiling — combined with (i) this
       is a DECIDABLE obstruction test on any proposed profile family;
  (iii) the induced necessary smallness of the defect and pin-target
       data:  defectMax, defectRowBound, targetGapNorm must satisfy
       L2*defectMax + defectRowBound + Pin*targetGap <=
       (1-tl)*sizeUB — the number a witness generator must actually hit.

Run:  python3 attack_scalar.py [--json out.json]

SYNTHETIC note: no measurement here is a PDE claim; it is interval
arithmetic on the published clause algebra plus optional profile-energy
inputs supplied by the caller.
"""
from __future__ import annotations

import json
import math
import sys
from fractions import Fraction
from pathlib import Path

from .ball import PASS, ball, ctx_prec, fmt, leq
from .fields import PINNED_COERCIVITY, PINNED_PIN_WEIGHT, PINNED_WEIGHT


def sup_bound_factor_f(w0: float) -> float:
    return 1.0 / math.sqrt(2 * math.pi * 2 * math.sqrt(w0))


def chain(pins: dict) -> dict:
    w = Fraction(pins.get("weight", PINNED_WEIGHT))
    kap = Fraction(pins.get("coercivity", PINNED_COERCIVITY))
    pw = Fraction(pins.get("pinWeight", PINNED_PIN_WEIGHT))
    eps_sup = Fraction(pins.get("epsSup", "0"))
    eps_grad = Fraction(pins.get("epsGradSup", "0"))
    ratio = Fraction(pins.get("ratio", "0"))
    cmu = Fraction(pins.get("cMu0", "1"))
    rowb = Fraction(pins.get("rowBound", "0"))
    gap = Fraction(pins.get("gapSize", "0"))
    twist = int(pins.get("twist", 1))
    per_max = Fraction(pins.get("periodMax", "1"))

    with ctx_prec(128):
        wb, kb = ball(w), ball(kap)
        l2_min = ((ball(1) + ball(eps_sup)
                   + ball(eps_grad) / wb.sqrt()) ** 2 / kb
                  + ball(ratio) / ball(cmu)).sqrt() / kb.sqrt()
        pin_min = (ball(pw) / kb).sqrt()
    l2f = float(l2_min.mid())
    pinf = float(pin_min.mid())
    # transferLoss = (L2 + rowBound) * gap must stay < 1  ->
    gap_max = (1.0 / (l2f + float(rowb))) if l2f + float(rowb) > 0 else float("inf")
    tl = (l2f + float(rowb)) * float(gap)
    sbf = sup_bound_factor_f(float(w))
    # coerciveTotal must clear (L2+rowBound)/(1-tl); then small_first caps
    # supBound; then small_second/third cap sizeBound from below.
    ct_min = (l2f + float(rowb)) / (1 - tl) if tl < 1 else float("inf")
    sup_max = 1.0 / (2 * ct_min * sbf) if ct_min < float("inf") else 0.0
    # small_second at minimal partner data: sup^2 >= 4 size^2 (1/w + ...)
    w_f = float(w)
    c2 = 4.0 * (1.0 / w_f)
    size_max_second = math.sqrt(sup_max ** 2 / c2) if sup_max > 0 else 0.0
    # nontrivial ceiling: size < sqrt(w I / 4) -> I_min for a size target
    def i_min(size_target: float) -> float:
        return 4.0 * size_target ** 2 / w_f

    return {
        "pins": {"weight": str(w), "coercivity": str(kap),
                 "pinWeight": str(pw)},
        "coerciveL2_min": l2f,
        "coercivePin_min": pinf,
        "gapSize_max_for_transfer_lt": gap_max,
        "transferLoss_at_declared_gap": tl,
        "coerciveTotal_min": ct_min,
        "supBound_factor_weight": sbf,
        "supBound_max_small_first": sup_max,
        "sizeBound_max_small_second": size_max_second,
        "sizeBound_band": [0.0, size_max_second],
        "profile_energy_I_min_at_size_ceiling": i_min(size_max_second),
        "note": "defect/row/gap targets must satisfy "
                "L2*defectMax + defectRow + Pin*targetGap <= (1-tl)*sizeUB",
        "defect_pair_budget": {
            "defectMax_max_if_row_and_gap_zero":
                (1 - tl) * size_max_second / l2f if l2f > 0 else None,
            "targetGapNorm_max_if_defect_zero":
                (1 - tl) * size_max_second / pinf if pinf > 0 else None,
        },
    }


def pareto(nu: float = 1.0, vol: float = (2 * math.pi) ** 2,
           I_target: float = 0.01, modes: int = 64) -> dict:
    """Measured wall of the published structure against the cheapest
    nonzero profile family, on a periodic surrogate torus of side 2pi.

    Single-mode shear u = A sin(k y) e_x is its own nonlinear-advection
    annihilator ((u.grad)u = 0), so the steady similarity defect is
    exactly nu*Laplace(u) = nu*k^2*A*sin(k y): per unit energy
        I  = int |grad u|^2 = A^2 k^2 V / 2
        D  = int |nu Lap u|^2 = nu^2 k^4 A^2 V / 2
        D  = nu^2 k^2 * I
    so at the chain's nontriviality target I >= I_min the defect CANNOT
    go below nu^2 k^2 I_min; the only escape is k -> 0, i.e. amplitude
    A -> infinity, which the enclosure family (F4/F5: epsSup enters the
    coerciveL2 lower bound) forbids at fixed sizeBound budget. This is a
    measured, family-scoped residue, not a class-free theorem: any
    witness must leave the single-mode shear class by adding modes whose
    self-interaction cancels the Laplacian (Euler-stationary / Beltrami
    structure) while keeping nu*D small at I >= I_min."""
    k_min = 1.0                       # fundamental mode on the 2pi torus
    out = []
    for m in range(1, modes + 1):
        k = float(m) * k_min
        D = nu * nu * k * k * I_target
        out.append({"mode": m, "k": k, "A_at_target":
                    math.sqrt(2 * I_target / (k * k * vol)),
                    "defect_L2_at_target_energy": math.sqrt(D)})
    return {"family": "single_mode_shear_2ptorus",
            "nu": nu, "I_target": I_target,
            "best": out[0], "table_top": out[:4],
            "escape_condition": "advection-Laplacian cancellation: seek "
                                "Euler-stationary (Beltrami/ABC) families "
                                "with (u.grad)u = grad(p) and nu*Lap u "
                                "small at I >= I_target"}


def main(argv: list[str]) -> int:
    out = None
    if "--json" in argv:
        i = argv.index("--json")
        out = argv[i + 1]
    pins = {}
    for a in argv:
        if "=" in a:
            k, v = a.split("=", 1)
            pins[k] = v
    res = chain(pins)
    res["pareto_shear_family"] = pareto()
    blob = json.dumps(res, indent=2, sort_keys=True)
    print(blob)
    if out:
        Path(out).write_text(blob)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
