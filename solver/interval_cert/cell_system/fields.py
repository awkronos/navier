"""The fifteen fields of the cell-system condition, as decidable checks.

Each published field is split here into (a) obligations this verifier can
DECIDE from the certificate bytes (interval clauses, exact rational
comparisons, byte-identity links, linear-algebra sup bounds) and (b) the
residual STRUCTURAL obligations that live on the Lean side of the route
(instantiation identities, spline value-set facts, tree/continuum
conditions) — those are reported as NOT_PROVIDED with their names, never
silently passed.

Verdict statuses: PASS, FAIL, WIDE (indeterminate up to the top ladder
rung), NOT_PROVIDED (obligation not addressed by the supplied data),
ERROR (ill-formed certificate input).

The numerical content follows the published structure re-derived in
schema.py; formula shapes for the coercive/pin/shift/frozen/quad/defect
clauses are the mathematics as published (statements are fair game); no
proof code from the upstream package is reproduced.
"""
from __future__ import annotations

import hashlib
import math
from dataclasses import dataclass, field as dc_field
from fractions import Fraction

from flint import arb

from .ball import (FAIL, PASS, PRECISION_LADDER, WIDE, ball, ctx_prec,
                   fmt, leq, lt)
from .integrals import (gershgorin_lambda_min_lower, l2, l3, sup_norm)
from .schema import CellCertificate

NOT_PROVIDED = "NOT_PROVIDED"
ERROR = "ERROR"

# published pinning of the constants (CellHypothesis family)
PINNED_COERCIVITY = Fraction(3, 50)
PINNED_PIN_WEIGHT = Fraction(1000)
PINNED_WEIGHT = Fraction(39, 50)
PINNED_ROW_WEIGHT_MAX = Fraction(400) * (1 + Fraction(1, 2 ** 18))
PINNED_SYMMETRY_COUNT = 19
PINNED_AZIMUTH_MIN = 3

FIELD_NAMES = [
    "cell", "shape_valueSets", "entry_conditions", "enclosure_numbers",
    "coerciveL2_ge", "coercivePin_ge", "certificate", "instantiation",
    "offset_expansion", "shift_numbers", "frozen_form", "adjoint_quadratic",
    "adjoint_links", "potential_entries", "adjoint_defect",
]


@dataclass
class Clause:
    name: str
    status: str
    lhs: str = ""
    rhs: str = ""
    margin_bits: float | None = None      # log2 relative slack (<0 = violation)
    width_bits: float | None = None       # enclosure width of the computed lhs
    prec_used: int | None = None          # ladder rung that resolved it
    detail: str = ""


@dataclass
class FieldReport:
    field: str
    index: int
    status: str
    clauses: list[Clause] = dc_field(default_factory=list)
    obligations: list[str] = dc_field(default_factory=list)

    def to_json(self) -> dict:
        return {
            "field": self.field, "index": self.index, "status": self.status,
            "clauses": [
                {k: v for k, v in vars(c).items() if v not in (None, "")}
                for c in self.clauses],
            "obligations": self.obligations,
        }


def _fr(x) -> Fraction:
    """anything exact -> Fraction: already-exact, fmpq, str, int."""
    if isinstance(x, Fraction):
        return x
    if isinstance(x, str):
        return Fraction(x)
    if isinstance(x, int):
        return Fraction(x)
    return Fraction(int(x.numerator), int(x.denominator))


def _slack_bits(lhs, rhs) -> float | None:
    """DIAGNOSTIC ONLY (the verdict itself uses sound ball semantics):
    log2 of relative slack (rhs - lhs)/|rhs| from the ball midpoints."""
    try:
        d = float((rhs - lhs).mid())
        scale = abs(float(rhs.mid())) or 1.0
        f = d / scale
        if f > 0:
            return math.log2(f)
        if f == 0:
            return 0.0
        return -math.log2(min(-f, 1e300))
    except Exception:
        return None


def _width_bits(x) -> float | None:
    try:
        w = float(x.upper().mid()) - float(x.lower().mid())
        scale = abs(float(x.mid())) or 1.0
        return math.log2(max(w / scale, 1e-300))
    except Exception:
        return None


def resolve(name: str, mk) -> Clause:
    """`mk(prec)` returns (lhs_ball, rhs_ball, verdict_fn). Re-runs across
    the precision ladder; the rung that resolves is the clause's explicit
    precision requirement."""
    last = None
    for prec in PRECISION_LADDER:
        try:
            with ctx_prec(prec):
                lhs, rhs, fn = mk(prec)
                st = fn(lhs, rhs)
            if st != WIDE:
                return Clause(name=name, status=st, lhs=fmt(lhs),
                              rhs=fmt(rhs), margin_bits=_slack_bits(lhs, rhs),
                              width_bits=_width_bits(lhs), prec_used=prec)
            last = (lhs, rhs)
        except (ValueError, TypeError, KeyError, OverflowError,
                ZeroDivisionError) as e:
            return Clause(name=name, status=ERROR, detail=str(e)[:200])
    lhs, rhs = last
    return Clause(name=name, status=WIDE, lhs=fmt(lhs), rhs=fmt(rhs),
                  width_bits=_width_bits(lhs),
                  prec_used=PRECISION_LADDER[-1],
                  detail="unresolved up to ladder top; tighten declared "
                         "enclosures or extend PRECISION_LADDER")


def _exact(name: str, cond: bool, note: str = "") -> Clause:
    return Clause(name=name, status=PASS if cond else FAIL,
                  lhs="exact", rhs="exact", detail=note)


def _np(name: str, note: str) -> Clause:
    return Clause(name=name, status=NOT_PROVIDED, detail=note)


def _aggregate(index: int, name: str, clauses: list[Clause],
               obligations: list[str]) -> FieldReport:
    if any(c.status == FAIL or c.status == ERROR for c in clauses):
        st = FAIL
    elif any(c.status == WIDE for c in clauses):
        st = WIDE
    elif obligations or any(c.status == NOT_PROVIDED for c in clauses):
        st = NOT_PROVIDED
    else:
        st = PASS
    return FieldReport(field=name, index=index, status=st, clauses=clauses,
                       obligations=obligations)


def _pi(prec: int) -> arb:
    with ctx_prec(prec):
        return arb.pi()


def _sup_bound_factor(prec: int, w0: Fraction) -> arb:
    """supBoundFactor(w0) = 1 / sqrt(2*pi*(2*sqrt(w0))) as a ball
    (published shape: 2*pi*2*sqrt(w0) under the root — measured via the
    Beltrami sweep that the earlier sqrt(2w) reading was wrong)."""
    with ctx_prec(prec):
        return 1 / (ball(4) * _pi(prec) * ball(w0).sqrt()).sqrt()


# ---------------------------------------------------------------- field 1

def field_cell(cert: CellCertificate) -> FieldReport:
    cs: list[Clause] = []
    k = cert.constants
    cs.append(_exact("coercivity_eq", k["coercivity"] == PINNED_COERCIVITY,
                     "published pin coercivity = 3/50"))
    cs.append(_exact("pinWeight_eq", k["pinWeight"] == PINNED_PIN_WEIGHT,
                     "published pin pinWeight = 1000"))
    cs.append(_exact("weight_eq", k["weight"] == PINNED_WEIGHT,
                     "published pin weight = 39/50"))
    cs.append(_exact("weightFn_eq_weight", k["weightFn"] == k["weight"]))
    cs.append(_exact("rowWeightMax_eq",
                     k["rowWeightMax"] == PINNED_ROW_WEIGHT_MAX,
                     "400*(1+2^-18)"))
    cs.append(_exact("azimuth_ge", k["azimuthOrder"] >= PINNED_AZIMUTH_MIN))
    labels = [str(s) for s in cert.symmetries.get("labels", [])]
    cs.append(_exact("mode_class_19",
                     len(labels) == PINNED_SYMMETRY_COUNT
                     and len(set(labels)) == PINNED_SYMMETRY_COUNT,
                     f"declared {len(labels)} distinct symmetry labels"))
    if cert.kappa["costs"] or cert.kappa["pair_surrogate"]:
        if "globalError" not in cert.coercive:
            cs.append(_np("kappa_pair_sum_le_globalError",
                          "coercive.globalError absent"))
        else:
            def mk(prec):
                with ctx_prec(prec):
                    s = ball(0)
                    for v in cert.kappa["costs"]:
                        s = s + ball(v)
                    for v in cert.kappa["pair_surrogate"]:
                        s = s + ball(v)
                    return s, ball(cert.coercive["globalError"]), leq
            cs.append(resolve("kappa_pair_sum_le_globalError", mk))
    else:
        cs.append(_np("kappa_pair_sum_le_globalError",
                      "kappa.costs / kappa.pair_surrogate absent"))
    oblig = [
        "instance_entry (Lean-side: X instantiates D — structural)",
        "cell_conditions / tree_conditions (calculus tree identities)",
        "credit_evaluations, continuum_conditions_given",
        "bound_valueSets, given_shape (spline jet data existence)",
        "mesh_valid, box_uniform (mesh bytes well-formedness)",
    ]
    return _aggregate(1, "cell", cs, oblig)


# --------------------------------------------------------------- fields 2-3

def _links_clauses(cert: CellCertificate) -> list[Clause]:
    """Byte-identity obligations: a link says two named grid blocks carry
    the SAME decoded bytes — decidable exactly (or a block vs a declared
    sha256: digest of the decoded little-endian float64 payload)."""
    cs: list[Clause] = []
    for n, ln in enumerate(cert.links):
        if ln.get("kind") != "bytes_eq":
            cs.append(_np(f"link[{n}]", f"kind {ln.get('kind')!r} undecidable"))
            continue
        a, b = str(ln.get("a")), str(ln.get("b"))
        if a not in cert.grids:
            cs.append(_np(f"link[{n}]", f"block {a!r} absent"))
            continue
        raw_a = cert.grids[a].raw
        if b.startswith("sha256:"):
            ok = hashlib.sha256(raw_a).hexdigest() == b[7:]
        elif b in cert.grids:
            ok = raw_a == cert.grids[b].raw
        else:
            cs.append(_np(f"link[{n}]", f"referent {b!r} absent"))
            continue
        cs.append(_exact(f"link[{n}]:{a}~{b}", ok, "block bytes identical"))
    return cs


def field_shape_valuesets(cert: CellCertificate) -> FieldReport:
    oblig = [
        "ShapeValuesFacts: spline value-set enclosures (GivenShape family) "
        "are verified where they appear as grid envelopes + links",
    ]
    return _aggregate(2, "shape_valueSets", _links_clauses(cert), oblig)


def field_entry_conditions(cert: CellCertificate) -> FieldReport:
    oblig = [
        "CellLayerEntryConditions: entry coherence of R,T,Y against N "
        "(structural; grid/link residues covered)",
    ]
    return _aggregate(3, "entry_conditions", _links_clauses(cert), oblig)


# ---------------------------------------------------------------- field 4

def field_enclosure(cert: CellCertificate) -> FieldReport:
    cs: list[Clause] = []
    g = cert.grids
    c = cert.coercive

    def sup_block(block, bound, name):
        def mk(prec, blk=block):
            return sup_norm(blk, prec=prec), ball(bound), leq
        cs.append(resolve(name, mk))

    if "eps_sum_wt" in g and "epsSup" in c:
        sup_block(g["eps_sum_wt"], c["epsSup"], "eps_sum_le")
    else:
        cs.append(_np("eps_sum_le", "block 'eps_sum_wt' / coercive.epsSup absent"))
    if "eps_grad_sum_wt" in g and "epsGradSup" in c:
        sup_block(g["eps_grad_sum_wt"], c["epsGradSup"], "eps_grad_sum_le")
    else:
        cs.append(_np("eps_grad_sum_le",
                      "block 'eps_grad_sum_wt' / coercive.epsGradSup absent"))
    if "mu_ratio_lhs" in g and "mu_ratio_rhs" in g and "ratio" in c:
        A, B = g["mu_ratio_lhs"], g["mu_ratio_rhs"]

        def mk(prec, A=A, B=B):
            # pointwise lhs <= ratio * rhs <=> sup(lhs - ratio*rhs) <= 0;
            # per-point upper is exact rational: v_a + E_a - ratio*(v_b - E_b)
            ratio = c["ratio"]
            hi = None
            Ea, Eb = A.pointwise, B.pointwise
            for i in range(A.n_points):
                d = (A.values[i][0] + Ea
                     - ratio * (B.values[i][0] - Eb))
                if hi is None or d > hi:
                    hi = d
            with ctx_prec(prec):
                return ball(hi), ball(0), leq
        cs.append(resolve("mu_ratio", mk))
    else:
        cs.append(_np("mu_ratio", "mu_ratio blocks / coercive.ratio absent"))
    if "conv_defect" in g:
        sup_block(g["conv_defect"], Fraction(1), "conv_le")
    else:
        cs.append(_np("conv_le", "block 'conv_defect' absent"))
    fr = cert.scalars.get("frameFreqMin")
    if fr is not None:
        cs.append(resolve("freq_one_sided",
                          lambda prec: (ball(0), ball(fr), lt)))
    else:
        cs.append(_np("freq_one_sided", "scalars.frameFreqMin absent"))
    if "ratio" in c:
        cs.append(resolve("ratio_nonneg",
                          lambda prec: (ball(0), ball(c["ratio"]), leq)))
    else:
        cs.append(_np("ratio_nonneg", "coercive.ratio absent"))
    # harmonic amplitude enclosure pairs: [{"lhs": blk, "rhs": blk}]
    for n, pair in enumerate(cert.symmetries.get("amp_pairs", [])):
        a, b = str(pair.get("lhs")), str(pair.get("rhs"))
        if a in g and b in g:
            A, B = g[a], g[b]
            cs.append(resolve(f"amp_pair[{n}]",
                              lambda prec, A=A, B=B: (
                                  sup_norm(A, prec=prec),
                                  sup_norm(B, prec=prec), leq)))
        else:
            cs.append(_np(f"amp_pair[{n}]", "pair blocks absent"))
    oblig = [
        "supVort/supGradVort/eps_speed/mu_speed pointwise families: encoded"
        " as amp_pairs + eps/mu blocks; axial/flip symmetry equalities are"
        " structural (ValuesFlipClauses family)",
    ]
    return _aggregate(4, "enclosure_numbers", cs, oblig)


# --------------------------------------------------------------- fields 5-6

def field_coercive_l2(cert: CellCertificate) -> FieldReport:
    c = cert.coercive
    need = ("epsSup", "epsGradSup", "ratio", "cMu0")
    if any(n not in c for n in need):
        return _aggregate(5, "coerciveL2_ge",
                          [_np("coerciveL2_ge",
                               "coercive block incomplete: epsSup/epsGradSup/"
                               "ratio/cMu0 required")], [])

    def mk(prec):
        with ctx_prec(prec):
            w = ball(cert.constants["weight"])
            kap = ball(cert.constants["coercivity"])
            inner = (ball(1) + ball(c["epsSup"])
                     + ball(c["epsGradSup"]) / w.sqrt())
            term = inner * inner / kap + ball(c["ratio"]) / ball(c["cMu0"])
            lhs = term.sqrt() / kap.sqrt()
            return lhs, ball(cert.scalars["coerciveL2"]), leq
    return _aggregate(5, "coerciveL2_ge",
                      [resolve("coerciveL2_ge_formula", mk)], [])


def field_coercive_pin(cert: CellCertificate) -> FieldReport:
    def mk(prec):
        with ctx_prec(prec):
            lhs = (ball(cert.constants["pinWeight"])
                   / ball(cert.constants["coercivity"])).sqrt()
            return lhs, ball(cert.scalars["coercivePin"]), leq
    return _aggregate(6, "coercivePin_ge",
                      [resolve("coercivePin_ge_formula", mk)], [])


# ---------------------------------------------------------------- field 7

def field_certificate(cert: CellCertificate) -> FieldReport:
    s = cert.scalars
    cs: list[Clause] = []
    pa = cert.per_adjoint
    adj = cert.adjoint_set

    def nonneg(name, val):
        cs.append(resolve(name, lambda prec, val=val: (ball(0), ball(val),
                                                       leq)))

    for j in sorted(adj):
        nonneg(f"radius_nonneg[{j}]", pa[j]["radius"])
    nonneg("stiffRadius_nonneg", s["stiffRadius"])
    nonneg("coerciveL2_nonneg", s["coerciveL2"])
    nonneg("coercivePin_nonneg", s["coercivePin"])
    nonneg("rowBound_nonneg", s["rowBound"])
    nonneg("gapSize_nonneg", s["gapSize"])
    nonneg("formShift_nonneg", s["formShift"])
    nonneg("actuatorBound_nonneg", s["actuatorBound"])
    nonneg("modelFormBound_nonneg", s["modelFormBound"])
    nonneg("sizeBound_nonneg", s["sizeBound"])
    for j in sorted(adj):
        nonneg(f"adjointL2_nonneg[{j}]", pa[j]["adjointL2"])
        nonneg(f"adjointDefect_nonneg[{j}]", pa[j]["adjointDefect"])
        nonneg(f"adjointQuad_nonneg[{j}]", pa[j]["adjointQuad"])
        nonneg(f"radius_nonneg[{j}]", pa[j]["radius"])

    scales = {j: pa.get(j, {}).get("scale") for j in range(cert.k)}
    if any(v is None for v in scales.values()):
        cs.append(_np("scale_ne_zero", "scale bytes incomplete"))
    else:
        cs.append(_exact("scale_ne_zero", all(v != 0 for v in scales.values()),
                         "exact rational scales"))

    cs.append(resolve("weight_le_weightMax",
                      lambda prec: (ball(cert.constants["weight"]),
                                    ball(s["weightMax"]), leq)))
    cs.append(resolve("multiplierWeight_pos",
                      lambda prec: (ball(0), ball(s["multiplierWeight"]), lt)))
    cs.append(resolve("coerciveTotal_pos",
                      lambda prec: (ball(0), ball(s["coerciveTotal"]), lt)))
    cs.append(resolve("supBound_pos",
                      lambda prec: (ball(0), ball(s["supBound"]), lt)))
    cs.append(resolve("defectMax_nonneg",
                      lambda prec: (ball(0), ball(s["defectMax"]), leq)))

    tl = (s["coerciveL2"] + s["rowBound"]) * s["gapSize"]  # transferLoss, exact
    cs.append(resolve("transfer_lt", lambda prec: (ball(tl), ball(1), lt)))
    cs.append(resolve("coerciveTotal_ge",
                      lambda prec: (ball(s["coerciveL2"] + s["rowBound"]),
                                    ball((1 - tl) * s["coerciveTotal"]),
                                    leq)))
    cs.append(resolve("formBound_ge",
                      lambda prec: (ball(s["modelFormBound"] + s["formShift"]),
                                    ball(s["formBound"]), leq)))
    cs.append(resolve("defect_le",
                      lambda prec: (ball(cert.param_sup.get("defectBound",
                                                            s["defectMax"])),
                                    ball(s["defectMax"]), leq)))

    # period_le over per-param samples (+ uniform envelope claim)
    if cert.per_param and "period" in cert.per_param[0]:
        def mk_period(prec):
            hi = max(b["period"] for b in cert.per_param)  # exact Fraction
            env = cert.param_sup.get("envelope")
            with ctx_prec(prec):
                hb = ball(hi)
                if env is not None:
                    hb = hb + ball(env)
                return hb, ball(s["periodMax"]), leq
        cs.append(resolve("period_le", mk_period))
    else:
        cs.append(_np("period_le", "per_param period samples absent"))

    cs.append(_exact("twist_mem",
                     cert.constants["twist"] in (1, 2)
                     and (cert.constants["twist"] == 1
                          or bool(cert.symmetries.get(
                              "half_turn_present", False))),
                     f"twist={cert.constants['twist']}"))

    # size clause, uniform over the param ball
    if all(n in cert.param_sup for n in
           ("defectBound", "defectRowBound", "targetGapNorm")):
        def mk_size(prec):
            with ctx_prec(prec):
                lhs = (ball(s["coerciveL2"]) * ball(cert.param_sup["defectBound"])
                       + ball(cert.param_sup["defectRowBound"])
                       + ball(s["coercivePin"])
                       * ball(cert.param_sup["targetGapNorm"]))
                rhs = ball(1 - tl) * ball(s["sizeBound"])
                return lhs, rhs, leq
        cs.append(resolve("size", mk_size))
    else:
        cs.append(_np("size", "param_sup uniform bounds absent"))

    w = cert.constants["weight"]
    tw = max(cert.constants["twist"], 1)

    def mk_small_first(prec):
        with ctx_prec(prec):
            sbf = _sup_bound_factor(prec, w)
            lhs = (ball(2) * ball(s["coerciveTotal"]) * sbf
                   * ball(s["supBound"]))
            return lhs, ball(1), lt
    cs.append(resolve("small_first", mk_small_first))

    def mk_small_second(prec):
        with ctx_prec(prec):
            pm_tw = ball(s["periodMax"]) / ball(tw)
            lhs = (ball(4) * ball(s["sizeBound"]) * ball(s["sizeBound"])
                   * (1 / ball(w) + ball(2) * pm_tw * ball(s["formBound"])
                      + ball(2) * pm_tw
                      * (ball(s["actuatorBound"])
                         / ball(s["multiplierWeight"]))
                      + ball(2) * pm_tw / ball(s["coerciveTotal"])))
            rhs = ball(s["supBound"]) * ball(s["supBound"])
            return lhs, rhs, leq
    cs.append(resolve("small_second", mk_small_second))

    def mk_small_third(prec):
        with ctx_prec(prec):
            pm_tw = ball(s["periodMax"]) / ball(tw)
            sbf = _sup_bound_factor(prec, w)
            sb = ball(s["sizeBound"])
            # published: 4*(1/w + 2*(pM/tw)*formBound)*sizeBound^2
            #          + 4*(pM/tw)*sizeBound*(defectMax
            #              + 2*sbf*sizeBound*supBound
            #              + 2*(actuatorBound/multiplierWeight)*sizeBound)
            head = ball(4) * (1 / ball(w) + ball(2) * pm_tw
                              * ball(s["formBound"]))
            tail = ball(s["defectMax"]) \
                + ball(2) * sbf * sb * ball(s["supBound"]) \
                + ball(2) * (ball(s["actuatorBound"])
                             / ball(s["multiplierWeight"])) * sb
            lhs = head * sb * sb + ball(4) * pm_tw * sb * tail
            rhs = ball(s["supBound"]) * ball(s["supBound"])
            return lhs, rhs, leq
    cs.append(resolve("small_third", mk_small_third))

    # frame_unit: matrix * declared inverse == I exactly (rational)
    if cert.frame and cert.frame["inverse"]:
        cs.append(_frame_unit_clause(cert))
    else:
        cs.append(_np("frame_unit",
                      "frame.inverse bytes absent (IsUnit witness)"))

    # actuator_norm / defect_l2 / defect_rows / adjoint_l2 / nontrivial
    if "actuator_sum" in cert.grids:
        blk = cert.grids["actuator_sum"]
        cs.append(resolve("actuator_norm",
                          lambda prec, blk=blk: (l2(blk, prec=prec)[0],
                                                 ball(s["actuatorBound"]),
                                                 leq)))
    else:
        cs.append(_np("actuator_norm", "grid 'actuator_sum' absent"))
    if "defect_norm" in cert.grids:
        blk = cert.grids["defect_norm"]
        cs.append(resolve("defect_l2",
                          lambda prec, blk=blk: (l2(blk, prec=prec)[0],
                                                 ball(cert.param_sup.get(
                                                     "defectBound",
                                                     s["defectMax"])), leq)))
    else:
        cs.append(_np("defect_l2", "grid 'defect_norm' absent"))
    if "defect_rows" in cert.grids:
        blk = cert.grids["defect_rows"]
        cs.append(resolve("defect_rows",
                          lambda prec, blk=blk: (sup_norm(blk, prec=prec),
                                                 ball(cert.param_sup.get(
                                                     "defectRowBound", 0)),
                                                 leq)))
    else:
        cs.append(_np("defect_rows", "grid 'defect_rows' absent"))
    for j in sorted(adj):
        bn = f"adjoint_{j}"
        if bn in cert.grids:
            cs.append(resolve(f"adjoint_l2[{j}]",
                              lambda prec, blk=cert.grids[bn], j=j: (
                                  l2(blk, prec=prec)[0],
                                  ball(pa[j]["adjointL2"]), leq)))
        else:
            cs.append(_np(f"adjoint_l2[{j}]", f"grid '{bn}' absent"))

    # adjoint_inclusion (uniform over params; actuator-adjoint error norms
    # declared uniformly in param_sup.adjointErrorNorm)
    if "adjointErrorNorm" in cert.param_sup:
        def mk_inc(prec):
            with ctx_prec(prec):
                errn = ball(cert.param_sup["adjointErrorNorm"])
                worst = None  # union over j of (lhs - rhs)
                for j in sorted(adj):
                    lhs = (ball(pa[j]["adjointQuad"])
                           * (ball(2) * ball(s["sizeBound"])) ** 2
                           + ball(2) * ball(s["sizeBound"])
                           * (ball(pa[j]["adjointDefect"]) ** 2
                              + (errn / ball(s["multiplierWeight"])) ** 2
                              ).sqrt()
                           + ball(pa[j]["adjointOffset"]))
                    rhs = abs(ball(pa[j]["scale"])) * ball(pa[j]["radius"])
                    d = lhs - rhs
                    worst = d if worst is None else worst.union(d)
                return worst, ball(0), leq
        cs.append(resolve("adjoint_inclusion", mk_inc))
    else:
        cs.append(_np("adjoint_inclusion",
                      "param_sup.adjointErrorNorm envelope absent"))

    # stiff_norm (Frobenius upper bound on the operator norm) + offset +
    # inclusion
    if cert.frame:
        cs.append(resolve("stiff_norm_frobenius",
                          lambda prec: _stiff_norm_ball(cert)))
        if cert.multiplier_affine and all(
                pa.get(j, {}).get("scale") for j in range(cert.k)):
            cs.append(resolve("stiff_offset_affine",
                              lambda prec: _stiff_offset_ball(cert)))
        else:
            cs.append(_np("stiff_offset_affine",
                          "multiplier_affine / scale bytes absent"))
    else:
        cs.append(_np("stiff_norm_frobenius", "frame matrix absent"))
        cs.append(_np("stiff_offset_affine", "frame matrix absent"))
    cs.append(resolve(
        "stiff_inclusion",
        lambda prec: (ball(2) * ball(s["sizeBound"]) * ball(s["stiffNorm"])
                      / ball(s["multiplierWeight"]) + ball(s["stiffOffset"]),
                      ball(s["stiffRadius"]), leq)))

    # nontrivial: int matSq(D profile) >= 4 sizeBound^2 / weight, decided
    # as: PASS when the resolvable LOWER integral bound clears the right
    # side; FAIL when the UPPER bound provably falls below it; else WIDE.
    if "profile_grad" in cert.grids:
        cs.append(_nontrivial_clause(cert))
    else:
        cs.append(_np("nontrivial", "grid 'profile_grad' absent"))

    # weightFn band from an optional declared grid
    oblig = [
        "weightFn measurability/invariance (structural over symmetry bytes)",
        "weightFn pointwise band [weight, weightMax] — supply a 'weight_fn' "
        "grid block to decide",
    ]
    if "weight_fn" in cert.grids:
        oblig = [o for o in oblig if not o.startswith("weightFn pointwise")]
        blk = cert.grids["weight_fn"]
        cs.append(resolve("weightFn_lower",
                          lambda prec, blk=blk: (
                              ball(cert.constants["weight"]),
                              ball(min(_fr(v[0]) - blk.pointwise
                                       for v in blk.values)), leq)))
        cs.append(resolve("weightFn_upper",
                          lambda prec, blk=blk: (
                              ball(max(_fr(v[0]) + blk.pointwise
                                       for v in blk.values)),
                              ball(s["weightMax"]), leq)))

    return _aggregate(7, "certificate", cs, oblig)


def _nontrivial_clause(cert: CellCertificate) -> Clause:
    blk = cert.grids["profile_grad"]
    s = cert.scalars
    w = cert.constants["weight"]
    last = None
    for prec in PRECISION_LADDER:
        try:
            with ctx_prec(prec):
                hi, lo = l2(blk, prec=prec)
                rhs = (ball(4) * ball(s["sizeBound"]) * ball(s["sizeBound"])
                       / ball(w)).sqrt()
            if lo is not None:
                st = leq(rhs, lo)
                if st == PASS:
                    return Clause(name="nontrivial", status=PASS,
                                  lhs=fmt(lo), rhs=fmt(rhs),
                                  margin_bits=_slack_bits(rhs, lo),
                                  prec_used=prec)
            # provable violation: the integral cannot reach the required
            # lower bound (upper bound strictly below rhs)
            if lt(hi, rhs) == PASS:
                return Clause(name="nontrivial", status=FAIL, lhs=fmt(hi),
                              rhs=fmt(rhs), prec_used=prec,
                              detail="integral upper bound below "
                                     "4*sizeBound^2/weight")
            last = (hi, rhs, prec)
        except (ValueError, TypeError, KeyError, ZeroDivisionError) as e:
            return Clause(name="nontrivial", status=ERROR,
                          detail=str(e)[:200])
    hi, rhs, prec = last
    return Clause(name="nontrivial", status=WIDE, lhs=fmt(hi), rhs=fmt(rhs),
                  width_bits=_width_bits(hi), prec_used=prec,
                  detail="lower integral bound unresolvable at ladder top")


def _frame_unit_clause(cert: CellCertificate) -> Clause:
    M = cert.frame["matrix"]
    I = cert.frame["inverse"]
    kk = cert.k
    ok = (len(M) == kk and all(len(r) == kk for r in M)
          and len(I) == kk and all(len(r) == kk for r in I))
    if not ok:
        return Clause(name="frame_unit", status=ERROR,
                      detail="frame/inverse shape mismatch")
    for a in range(kk):
        for b in range(kk):
            acc = sum((M[a][c] * I[c][b] for c in range(kk)), Fraction(0))
            if acc != (1 if a == b else 0):
                return Clause(name="frame_unit", status=FAIL,
                              detail=f"(M*I)[{a},{b}] = {acc}")
    return Clause(name="frame_unit", status=PASS,
                  detail="exact rational inverse verified")


def _stiff_norm_ball(cert: CellCertificate):
    """Frobenius norm of frame rows outside adjointSet <= stiffNorm
    (Frobenius >= operator norm, so this is sound but conservative)."""
    M = cert.frame["matrix"]
    with ctx_prec(128):
        acc = ball(0)
        for j in range(cert.k):
            if j in cert.adjoint_set:
                continue
            for i in range(cert.k):
                v = ball(M[i][j])
                acc = acc + v * v
        return acc.sqrt(), ball(cert.scalars["stiffNorm"]), leq


def _stiff_offset_ball(cert: CellCertificate):
    """sup over the published param set of
       sqrt( sum_{j notin adj} (sum_i f_ij m_i(q) - scale_j q_j)^2 )
    with m_i(q) = sum_l A_il q_l + b_i declared affine. Each form is linear
    in q, so its sup over the box |q_l| <= r_l is sum_l |coef_l| r_l +
    |const|: exact and sound for the WHOLE param ball (box sup >= ball sup).
    Box radii: r_l = radius_l on adjoint coords, stiffRadius/|scale_l| on
    stiff coords (from the ellipsoid constraint)."""
    M = cert.frame["matrix"]
    A = cert.multiplier_affine["A"]
    b = cert.multiplier_affine["b"]
    s = cert.scalars
    pa = cert.per_adjoint
    with ctx_prec(128):
        radii = []
        for l in range(cert.k):
            if l in cert.adjoint_set:
                radii.append(abs(ball(pa[l]["radius"])))
            else:
                radii.append(abs(ball(s["stiffRadius"])
                                 / ball(abs(pa[l]["scale"]))))
        acc = ball(0)
        for j in range(cert.k):
            if j in cert.adjoint_set:
                continue
            const = ball(0)
            coefsup = ball(0)
            for l in range(cert.k):
                coef = ball(0)
                for i in range(cert.k):
                    coef = coef + ball(M[i][j]) * ball(A[i][l])
                if l == j:
                    coef = coef - ball(pa[j]["scale"])
                coefsup = coefsup + abs(coef) * radii[l]
            for i in range(cert.k):
                const = const + ball(M[i][j]) * ball(b[i])
            sup_j = coefsup + abs(const)
            acc = acc + sup_j * sup_j
        return acc.sqrt(), ball(s["stiffOffset"]), leq


# --------------------------------------------------------------- fields 8-9

def field_instantiation(cert: CellCertificate) -> FieldReport:
    oblig = [
        "InstantiationBounded: profile/pressure/adjoint entries realise the "
        "shape family (identities of bytes; consumed by F7 defect grids when "
        "shared blocks are link-verified)",
    ]
    return _aggregate(8, "instantiation", _links_clauses(cert), oblig)


def field_offset_expansion(cert: CellCertificate) -> FieldReport:
    oblig = [
        "IsOffsetExpansionEntry: offset expansion identities tie adjoint "
        "offsets to profile/pressure data (structural; the numeric residue "
        "'adjointOffset' is consumed in F7 adjoint_inclusion)",
    ]
    return _aggregate(9, "offset_expansion", _links_clauses(cert), oblig)


# --------------------------------------------------------------- field 10

def field_shift(cert: CellCertificate) -> FieldReport:
    cs: list[Clause] = []
    sh = cert.shift
    g = cert.grids
    for key in ("centreSup", "centreGrad", "boxSup", "boxGrad"):
        if key not in sh:
            cs.append(_np(f"{key}_nonneg", f"shift.{key} absent"))
        else:
            cs.append(resolve(f"{key}_nonneg",
                              lambda prec, key=key: (ball(0), ball(sh[key]),
                                                     leq)))
    if "shift_centre_diff" in g:
        blk = g["shift_centre_diff"]
        if "centreSup" in sh:
            cs.append(resolve("centre_sup",
                              lambda prec, blk=blk: (sup_norm(blk, prec=prec),
                                                     ball(sh["centreSup"]),
                                                     leq)))
        if "centreGrad" in sh:
            cs.append(resolve("centre_grad",
                              lambda prec, blk=blk: (l2(blk, prec=prec)[0],
                                                     ball(sh["centreGrad"]),
                                                     leq)))
    else:
        cs.append(_np("centre_sup", "grid 'shift_centre_diff' absent"))
        cs.append(_np("centre_grad", "grid 'shift_centre_diff' absent"))
    if "shift_box_diff" in g:
        blk = g["shift_box_diff"]
        if "boxSup" in sh:
            cs.append(resolve("box_sup",
                              lambda prec, blk=blk: (sup_norm(blk, prec=prec),
                                                     ball(sh["boxSup"]),
                                                     leq)))
        if "boxGrad" in sh:
            cs.append(resolve("box_grad",
                              lambda prec, blk=blk: (l3(blk, prec=prec)[0],
                                                     ball(sh["boxGrad"]),
                                                     leq)))
    else:
        cs.append(_np("box_sup", "grid 'shift_box_diff' absent"))
        cs.append(_np("box_grad", "grid 'shift_box_diff' absent"))
    if all(n in sh for n in ("centreGrad", "centreSup", "boxGrad", "boxSup")):
        cs.append(resolve("gap_sum", lambda prec: _gap_shift(cert, prec,
                                                             "gap_sum")))
        cs.append(resolve("shift_sum", lambda prec: _gap_shift(cert, prec,
                                                               "shift_sum")))
    else:
        cs.append(_np("gap_sum", "shift numbers incomplete"))
        cs.append(_np("shift_sum", "shift numbers incomplete"))
    return _aggregate(10, "shift_numbers", cs, [])


def _gap_shift(cert: CellCertificate, prec, which: str):
    """gap_sum:   gapGradCoeff(w,false)*centreGrad + centreSup/sqrt(w)
                + gapGradCoeff(w,true)*boxGrad  + boxSup/sqrt(w)  <= gapSize
       shift_sum: the same with both coefficients halved and the sup terms
                  divided by 2 sqrt(w), <= formShift.
       Published coeffs: gapGradCoeff(w,false) = supBoundFactor(w),
       gapGradCoeff(w,true) = 2/sqrt(3)/sqrt(w); shiftGradCoeff = half."""
    sh = cert.shift
    s = cert.scalars
    with ctx_prec(prec):
        wb = ball(cert.constants["weight"])
        sw = wb.sqrt()
        sf = _sup_bound_factor(prec, cert.constants["weight"])
        cubic = ball(2) / ball(Fraction(3)).sqrt() / sw
        div = ball(1) if which == "gap_sum" else ball(2)
        lhs = (sf / div) * ball(sh["centreGrad"]) \
            + ball(sh["centreSup"]) / (div * sw) \
            + (cubic / div) * ball(sh["boxGrad"]) \
            + ball(sh["boxSup"]) / (div * sw)
        rhs = ball(s["gapSize"] if which == "gap_sum" else s["formShift"])
        return lhs, rhs, leq


# --------------------------------------------------------------- field 11

def field_frozen(cert: CellCertificate) -> FieldReport:
    cs: list[Clause] = []
    fz = cert.frozen
    if "strainLower" not in fz or "gradCubic" not in fz:
        return _aggregate(11, "frozen_form",
                          [_np("frozen_form", "frozen block absent")], [])
    cs.append(resolve("strainLower_nonneg",
                      lambda prec: (ball(0), ball(fz["strainLower"]), leq)))
    cs.append(resolve("gradCubic_nonneg",
                      lambda prec: (ball(0), ball(fz["gradCubic"]), leq)))
    if "model_jacob" in cert.grids:
        blk = cert.grids["model_jacob"]
        cs.append(resolve(
            "strain",
            lambda prec, blk=blk: (ball(-fz["strainLower"]),
                                   gershgorin_lambda_min_lower(blk,
                                                               prec=prec),
                                   leq)))
    else:
        cs.append(_np("strain", "grid 'model_jacob' (kind matrix) absent"))
    if "model_grad" in cert.grids:
        blk = cert.grids["model_grad"]
        cs.append(resolve("grad_cubic",
                          lambda prec, blk=blk: (l3(blk, prec=prec)[0],
                                                 ball(fz["gradCubic"]),
                                                 leq)))
    else:
        cs.append(_np("grad_cubic", "grid 'model_grad' absent"))
    cs.append(resolve(
        "sum_le",
        lambda prec: (ball(fz["strainLower"])
                      / ball(cert.constants["weight"])
                      + ball(2) / ball(Fraction(3)).sqrt()
                      * ball(fz["gradCubic"])
                      / (ball(2) * ball(cert.constants["weight"]).sqrt()),
                      ball(cert.scalars["modelFormBound"]), leq)))
    return _aggregate(11, "frozen_form", cs, [])


# --------------------------------------------------------------- field 12

def field_adjoint_quadratic(cert: CellCertificate) -> FieldReport:
    cs: list[Clause] = []
    w = cert.constants["weight"]
    for j, q in sorted(cert.adjoint_quad.items()):
        cs.append(resolve(f"sizeNum_nonneg[{j}]",
                          lambda prec, q=q: (ball(0), ball(q["sizeNum"]),
                                             leq)))
        bn = f"adjoint_quad_{j}"
        if bn in cert.grids:
            blk = cert.grids[bn]
            p = 3 if q["cubic"] else 2
            cs.append(resolve(f"size_bound[{j}]",
                              lambda prec, blk=blk, q=q, p=p: (
                                  (l3 if p == 3 else l2)(blk, prec=prec)[0],
                                  ball(q["sizeNum"]), leq)))
        else:
            cs.append(_np(f"size_bound[{j}]", f"grid '{bn}' absent"))

        def mk_coeff(prec, j=j, q=q):
            with ctx_prec(prec):
                wb = ball(w)
                sw = wb.sqrt()
                if q["cubic"]:
                    coeff = ball(2) / ball(Fraction(3)).sqrt() / wb
                else:
                    coeff = _sup_bound_factor(prec, w) / sw
                lhs = coeff * ball(q["sizeNum"])
                return lhs, ball(cert.per_adjoint[j]["adjointQuad"]), leq
        cs.append(resolve(f"coeff_le[{j}]", mk_coeff))
    if not cert.adjoint_quad:
        cs.append(_np("adjoint_quadratic", "adjoint_quad block absent"))
    return _aggregate(12, "adjoint_quadratic", cs, [])


# --------------------------------------------------------------- field 13

def field_adjoint_links(cert: CellCertificate) -> FieldReport:
    oblig = [
        "AdjointEntryLinks: adjoint fields tie to offset/defect entries "
        "(structural identities; byte residues via links)",
    ]
    return _aggregate(13, "adjoint_links", _links_clauses(cert), oblig)


# --------------------------------------------------------------- field 14

def field_potential_entries(cert: CellCertificate) -> FieldReport:
    cs: list[Clause] = []
    for j in sorted(cert.adjoint_set):
        pn = cert.per_adjoint[j].get("potentialNumbers")
        if pn:
            for key in ("theta", "phiGrad", "flux", "remainder"):
                cs.append(resolve(f"pn_nonneg[{j}].{key}",
                                  lambda prec, pn=pn, key=key: (
                                      ball(0), ball(pn[key]), leq)))
            bn = f"potential_{j}"
            if bn in cert.grids:
                blk = cert.grids[bn]
                cs.append(resolve(f"theta_le[{j}]",
                                  lambda prec, blk=blk, pn=pn: (
                                      l2(blk, prec=prec)[0],
                                      ball(pn["theta"]), leq)))
        else:
            cs.append(_np(f"potential_numbers[{j}]",
                          "per_adjoint.potentialNumbers absent"))
    cs.extend(_links_clauses(cert))
    oblig = [
        "IsShapeParams / IsPotentialSeries / IsPinShapeEntry validity "
        "predicates (spline well-formedness — structural family)",
        "centre_eq / pins_eq / pinField_eq byte identities (supply links)",
    ]
    return _aggregate(14, "potential_entries", cs, oblig)


# --------------------------------------------------------------- field 15

def field_adjoint_defect(cert: CellCertificate) -> FieldReport:
    cs: list[Clause] = []
    w = cert.constants["weight"]
    any_defect = False
    for j in sorted(cert.adjoint_set):
        pa = cert.per_adjoint[j]
        cs.append(resolve(f"coordBound_adjoint[{j}]",
                          lambda prec, pa=pa: (ball(pa["radius"]),
                                               ball(pa["coordBound"]), leq)))
        d = pa.get("defect")
        if not d:
            cs.append(_np(f"total[{j}]",
                          f"per_adjoint[{j}].defect block absent "
                          "(centre/fitted numbers, free/pin scalars)"))
            continue
        any_defect = True
        fitted = [int(i) for i in d.get("fitted_set", [])]
        freew = {int(i): _fr(v) for i, v in d.get("free_weight", {}).items()}
        cn = {int(i): _fr(v) for i, v in d.get("coord_bound", {}).items()}
        pr = {int(i): _fr(v) for i, v in d.get("period_rate", {}).items()}
        missing = [key for key in ("freeValue", "freeDual", "timeDual",
                                   "pinError", "pinRound", "pinCoefNorm")
                   if key not in d]
        if missing:
            cs.append(_np(f"total[{j}]", f"defect scalars missing: {missing}"))
            continue

        def mk_total(prec, j=j, d=d, fitted=fitted, freew=freew, cn=cn,
                     pr=pr, pa=pa):
            with ctx_prec(prec):
                wb = ball(w)
                swb = wb.sqrt()

                def pdef(nums):
                    return (ball(nums["theta"]) ** 2
                            + ((wb * ball(nums["phiGrad"])
                                + ball(nums["flux"])
                                + ball(nums["remainder"])) ** 2) / wb).sqrt()

                total = pdef(pa["potentialNumbers"])
                fs = ball(0)
                for i in fitted:
                    nums = d.get("fitted_numbers", {}).get(str(i))
                    if nums is None or i not in freew:
                        raise ValueError("fitted numbers/weights incomplete")
                    cb = ball(cn.get(i, pa["coordBound"]))
                    total = total + cb * pdef(nums)
                    fs = fs + cb * cb / ball(freew[i])
                rest = ball(0)
                for i in range(cert.k):
                    if i in fitted or i not in freew:
                        continue
                    rest = rest + abs(ball(pr.get(i, 0))) * ball(cn.get(i, 0))
                lhs = (total
                       + (fs.sqrt() * (ball(d["freeValue"])
                                       + ball(d["freeDual"]))
                          + rest * ball(d["timeDual"])) / swb
                       + ball(d["pinError"])
                       + ball(d["pinCoefNorm"]) * ball(d["pinRound"]) / swb)
                return lhs, ball(pa["adjointDefect"]), leq
        cs.append(resolve(f"total[{j}]", mk_total))
        for i, v in sorted(freew.items()):
            cs.append(resolve(f"freeWeight_pos[{j}].{i}",
                              lambda prec, v=v: (ball(0), ball(v), lt)))
        for key in ("freeValue", "freeDual", "pinError", "pinRound",
                    "pinCoefNorm"):
            cs.append(resolve(f"{key}_nonneg[{j}]",
                              lambda prec, d=d, key=key: (
                                  ball(0), ball(d[key]), leq)))
        for i in range(cert.k):
            if i in cert.adjoint_set:
                continue
            sc = cert.per_adjoint.get(i, {}).get("scale")
            cb = d.get("coord_bound", {}).get(str(i))
            if sc is not None and cb is not None:
                cs.append(resolve(
                    f"coordBound_stiff[{j}].{i}",
                    lambda prec, sc=sc, cb=cb: (
                        abs(ball(cert.scalars["stiffRadius"])),
                        abs(ball(sc)) * ball(cb), leq)))
    oblig = []
    if not any_defect:
        oblig = [
            "centre/fitted remainder DualBounded legs (potential residual "
            "grids: blocks 'remainder_centre_<j>' / 'remainder_fitted_<j>' "
            "with envelope fields)",
            "free_value / free_dual / time_dual / pin_error / pin_round "
            "integral legs (grid blocks 'free_field_<j>', 'pin_potential_<l>'"
            ", 'pin_gen_<l>' with shared bytes via links)",
            "pinCoef vector norm leg (exact once pinCoef bytes supplied)",
        ]
    return _aggregate(15, "adjoint_defect", cs, oblig)


CHECKERS = {
    1: field_cell, 2: field_shape_valuesets, 3: field_entry_conditions,
    4: field_enclosure, 5: field_coercive_l2, 6: field_coercive_pin,
    7: field_certificate, 8: field_instantiation, 9: field_offset_expansion,
    10: field_shift, 11: field_frozen, 12: field_adjoint_quadratic,
    13: field_adjoint_links, 14: field_potential_entries,
    15: field_adjoint_defect,
}
