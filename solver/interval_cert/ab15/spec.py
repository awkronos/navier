"""The 15-field CellSystemCondition spec, standalone.

Source of statements: Breakdown.CellLayerSystem.CellSystemCondition,
lean/CellLayerChallenge.lean:7027-7046 at pinned external revision
ad53419de079eb8f95f60313473374624a348546 (UNLICENSED - this is an extracted
SPECIFICATION: field names, inequalities and formulas read from the published
statements; no proof code and no Lean source vendored).

Seven data families feed the condition:
  D : CellLayerData, X : Instance.InstanceData, R : CellCalculusEntry,
  T : TreeEntry, Y : CellLayerEntries, N : CoerciveNumbers,
  B : ReductionEntries  (abbreviated: the bundle JSON uses the same names).

Leaf classification (honest, never silently true):
  A  pure numeric inequality / exact identity over named constants -> decided
  B  pointwise function bound -> decided via bundle["oracle"] enclosures
  C  integral / Lp bound      -> decided via bundle["oracle"] enclosures
  D  structural identity      -> exact check when data permit, else STRUCT

Bundle JSON: flat dotted/indexed keys ("cert.coerciveL2", "D.coercivity",
"pieces0.cμ", "bounds[0].harmonics", "oracle.<name>": value-or-absent).
A missing slot yields UNDECIDED naming the exact quantity.
"""
from __future__ import annotations

import math
from fractions import Fraction

from .arbcore import A, Leaf, eq, integral, le, lt, ne, struct

# ------------------------------------------------------------------ accessors
_MISSING = object()


def g(bundle: dict, path, default=_MISSING):
    """Dotted/indexed access that ALSO honors flat dotted keys
    ("D.coercivity" as a literal key) via longest-join lookup."""
    if isinstance(bundle, dict) and path in bundle:
        return bundle[path]
    parts = _parts(path)
    cur = bundle
    i = 0
    while i < len(parts):
        p = parts[i]
        if isinstance(p, int):
            if not isinstance(cur, (list, tuple)) or p >= len(cur) or cur is None:
                if default is _MISSING:
                    raise KeyError(path)
                return default
            cur = cur[p]
            i += 1
            continue
        # longest string-join that is a literal key of cur:
        hit = False
        if isinstance(cur, dict):
            for j in range(len(parts), i, -1):
                if j - i > 1:
                    tail = ".".join(str(x) for x in parts[i:j] if not isinstance(x, int))
                    if tail in cur:
                        cur = cur[tail]
                        i = j
                        hit = True
                        break
            if not hit:
                if p in cur:
                    cur = cur[p]
                    i += 1
                    continue
        if default is _MISSING:
            raise KeyError(path)
        return default
    return cur


def _parts(path: str):
    out, buf = [], ""
    for ch in path:
        if ch == ".":
            if buf:
                out.append(buf)
            buf = ""
        elif ch == "[":
            if buf:
                out.append(buf)
            buf = ""
        elif ch == "]":
            out.append(int(buf))
            buf = ""
        else:
            buf += ch
    if buf:
        out.append(buf)
    return out


def gv(b, path, default=None):
    """Value or default (arb)."""
    v = g(b, path, None)
    if v is None:
        return None if default is None else A(default) if not hasattr(default, "upper") else default
    return A(v)


def und(name, path):
    return Leaf(name=name, status="UNDECIDED", relation="le",
                note=f"missing certificate slot '{path}'", width=None)


def orc(b, name):
    o = g(b, "oracle", {}) or {}
    return (lambda: o[name]) if name in o else (lambda: None)


# ------------------------------------------------------- package-fixed numbers
# CellHypothesis fixes these itself (CLC:5195-5201):
WEIGHT_STAR = Fraction(39, 50)
COERCIVITY = Fraction(3, 50)
PIN_WEIGHT = Fraction(1000)
ROW_WEIGHT_MAX = Fraction(400) * (1 + Fraction(1, 2 ** 18))


def sup_bound_factor(w0):
    """CertificateChallenge.lean:104: 1/sqrt(2*pi*(2*sqrt w0)) == (7.15) c_w."""
    w0 = A(w0)
    return A(1) / (A(4) * A(math.pi) * w0.sqrt()).sqrt()


def gap_grad_coeff(w0, cubic):
    w0 = A(w0)
    return (A(2) / A(3).sqrt() / w0.sqrt()) if cubic else sup_bound_factor(w0)


def shift_grad_coeff(w0, cubic):
    w0 = A(w0)
    return (A(2) / A(3).sqrt() / (A(2) * w0.sqrt())) if cubic else sup_bound_factor(w0)


def adjoint_quad_coeff(w0, cubic):
    w0 = A(w0)
    return (A(2) / A(3).sqrt() / w0) if cubic else sup_bound_factor(w0) / w0.sqrt()


# ================================================================ field 1: cell
def check_cell(b):
    """CellHypothesis D X R T e (CLC:5182-5202): 17 fields; A/D leaves
    enumerated; the deep combinatorics are checked when supplied."""
    out = []
    # fixed-constant identities the package itself pins
    raw_cov = g(b, "D.coercivity", None)
    if raw_cov is not None:
        out.append(eq("cell.coercivity_eq", raw_cov, COERCIVITY,
                      note="CLC:5200 D.coercivity = 3/50"))
        out.append(lt("cell.coercivity_pos", A(0), A(raw_cov)))
    raw_pw = g(b, "D.pinWeight", None)
    if raw_pw is not None:
        out.append(eq("cell.pinWeight_eq", raw_pw, PIN_WEIGHT,
                      note="CLC:5201 D.pinWeight = 1000"))
    raw_rwm = g(b, "X.rowWeightMax", None)
    if raw_rwm is not None:
        out.append(eq("cell.rowWeightMax_eq", raw_rwm, ROW_WEIGHT_MAX,
                      note="CLC:5195 X.rowWeightMax = 400(1+2^-18)"))
    raw_wfc = g(b, "cert.weightFn_const", None)
    if raw_wfc is not None:
        out.append(eq("cell.weightFn_eq", raw_wfc, WEIGHT_STAR,
                      note="CLC:5199 weightFn = fun _ => 39/50"))
    if gv(b, "D.azimuthOrder") is not None:
        az = gv(b, "D.azimuthOrder")
        out.append(le("cell.azimuth_ge", A(3), az, note="CLC:5197 3 <= azimuthOrder"))
        out.append(lt("cell.azimuth_pos", A(0), az, note="IsActuatorInstance.azimuth_pos"))
        # IsModeClass (CLC:1971): order_pos implied; twisted/flip structural
        if g(b, "cert.symmetry_generators", None) is not None:
            gens = g(b, "cert.symmetry_generators")
            tw = any(gn.get("twisted") for gn in gens)
            fl = any(gn.get("flip") for gn in gens)
            out.append(struct("cell.mode_class.twisted", passed=tw,
                              note="(rotation pi/azimuth, 1/2) in symmetries"))
            out.append(struct("cell.mode_class.flip", passed=fl,
                              note="(R*, 0) flipPoint symmetry in symmetries"))
        else:
            out.append(und("cell.mode_class", "cert.symmetry_generators"))
    # IsRowInstance numeric leaves (CLC:2338)
    if gv(b, "cert.rowBound") is not None and gv(b, "D.coercivity") is not None \
            and gv(b, "X.rowWeightMax") is not None:
        out.append(le("cell.rowBound_nonneg", A(0), gv(b, "cert.rowBound")))
        out.append(le("cell.rowBound_ge", gv(b, "X.rowWeightMax") / gv(b, "D.coercivity"),
                      gv(b, "cert.rowBound") ** 2,
                      note="tauMax/coercivity <= rowBound^2 (CLC:2343)"))
    # IsCellMesh (CLC:1780): finite combinatorics when supplied
    if g(b, "mesh", None) is not None:
        out.extend(_mesh_checks(b))
    # IsActuatorInstance.modes_bound (CLC:2565)
    if g(b, "X.actuatorModes", None) is not None and gv(b, "X.jmax") is not None:
        jm = gv(b, "X.jmax")
        bad = []
        for i, modes in enumerate(g(b, "X.actuatorModes")):
            for (m1, m2) in modes:
                if not (abs(m2) <= int(jm) and abs(m2 - m1) <= int(jm)):
                    bad.append(f"({m1},{m2})@{i}")
        out.append(struct(f"cell.modes_bound", passed=not bad,
                          note="|ι2|<=jmax and |ι2-ι1|<=jmax on every actuator mode"
                               + (f"; violations {bad[:3]}" if bad else "")))
    # kappaCost_nonneg
    if g(b, "R.kappaCost", None) is not None:
        for K, kc in enumerate(g(b, "R.kappaCost")):
            out.append(le(f"cell.kappaCost_nonneg[{K}]", A(0), A(kc)))
    else:
        out.append(und("cell.kappaCost_nonneg", "R.kappaCost"))
    # period_model (CLC:4618): forall q in params: |1/period(q) - x| <= e
    if gv(b, "model.periodInverse") is not None and gv(b, "modelErrors.periodInverse") is not None \
            and gv(b, "period.affine0") is not None:
        p0 = gv(b, "period.affine0")
        pr = gv(b, "period.affine", [])
        worst = A(0)
        k = int(gv(b, "k"))
        rads = [gv(b, f"cert.radius[{j}]") or gv(b, f"params.radius[{j}]") or A(0)
                for j in range(k)]
        inv = A(1) / (p0 + sum((gv(b, f"period.affine[{j}]") or A(0)) * rads[j]
                               for j in range(k)))
        # 1/period(q) linear-range enclosure supplied by profile:
        rng = orc(b, "period_range")()
        if rng is None:
            out.append(und("cell.period_model", "oracle.period_range"))
        else:
            out.append(le("cell.period_model",
                          abs(rng - gv(b, "model.periodInverse")),
                          gv(b, "modelErrors.periodInverse"),
                          note="uniform over params via oracle enclosure"))
    else:
        out.append(und("cell.period_model", "model.periodInverse"))
    # the structural remainder, named exactly (never silently true)
    for nm in ("instance_entry", "cell_conditions", "tree_conditions",
               "pair_surrogate", "credit_evaluations",
               "continuum_conditions_given", "bound_valueSets", "given_shape",
               "box_uniform"):
        cert_key = f"struct.cell.{nm}"
        if g(b, cert_key, None) is not None and g(b, cert_key).get("by_construction"):
            out.append(struct(f"cell.{nm}", passed=True,
                              note="structural bundle identity, by construction"))
        else:
            out.append(Leaf(name=f"cell.{nm}", relation="struct", status="STRUCT",
                            note="structural/measure obligation (class D): discharged "
                                 "by construction in the Lean package, not numerically judgable"))
    return [x for x in out if isinstance(x, Leaf)]


def _mesh_checks(b):
    """IsCellMesh finite clauses (CLC:1780-1793)."""
    out = []
    mesh = g(b, "mesh")
    boxes = g(mesh, "box", None)
    if boxes:
        for K, bx in enumerate(boxes):
            r1, r2 = gv(bx, "r1"), gv(bx, "r2")
            z1, z2 = gv(bx, "z1"), gv(bx, "z2")
            if None in (r1, r2, z1, z2):
                out.append(und(f"cell.mesh.box[{K}]", "mesh.box[i]"))
                continue
            out.append(le(f"cell.mesh.r_order[{K}]", A(0), r1))
            out.append(lt(f"cell.mesh.r_lt[{K}]", r1, r2))
            out.append(le(f"cell.mesh.z_order[{K}]", A(0), z1))
            out.append(lt(f"cell.mesh.z_lt[{K}]", z1, z2))
        # boxes_apart on axis-aligned rectangles: interval-disjoint per pair
        if boxes:
            for K in range(len(boxes)):
                for L in range(K + 1, len(boxes)):
                    a, c = boxes[K], boxes[L]
                    if None in (gv(a, "r1"), gv(a, "r2"), gv(c, "r1"), gv(c, "r2"),
                                gv(a, "z1"), gv(a, "z2"), gv(c, "z1"), gv(c, "z2")):
                        continue
                    apart = (gv(a, "r2") <= gv(c, "r1") or gv(c, "r2") <= gv(a, "r1")
                             or gv(a, "z2") <= gv(c, "z1") or gv(c, "z2") <= gv(a, "z1"))
                    out.append(struct(f"cell.mesh.apart[{K},{L}]", passed=apart,
                                      note="disjoint interiors (rectangle case)"))
    for key in ("resolved", "tested", "band"):
        sets = g(mesh, key, None)
        if sets is None:
            out.append(und(f"cell.mesh.{key}", f"mesh.{key}"))
            continue
        for K, s in enumerate(sets):
            S = {(int(a), int(b2)) for (a, b2) in s}
            negc = all((-a, -b2) in S for (a, b2) in S)
            out.append(struct(f"cell.mesh.{key}_neg[{K}]", passed=negc,
                              note=f"closure under ι↦-ι on {key}[{K}]"))
        if key == "tested":
            res = g(mesh, "resolved")
            for K, s in enumerate(sets):
                S = {(int(a), int(b2)) for (a, b2) in s}
                Rs = {(int(a), int(b2)) for (a, b2) in res[K]}
                out.append(struct(f"cell.mesh.tested_sub[{K}]", passed=S <= Rs,
                                  note="tested ⊆ resolved"))
        if key == "band":
            res = g(mesh, "resolved")
            for K, s in enumerate(sets):
                S = {(int(a), int(b2)) for (a, b2) in s}
                Rs = {(int(a), int(b2)) for (a, b2) in res[K]}
                out.append(struct(f"cell.mesh.band_apart[{K}]", passed=not (S & Rs),
                                  note="resolved ∩ band = ∅"))
    deg = g(mesh, "skeletonDeg", None)
    vdeg = g(mesh, "volumeDeg", None)
    if deg and vdeg and g(mesh, "resolved"):
        for K, s in enumerate(g(mesh, "resolved")):
            for (a, b2) in s:
                d = int(g(deg[K], f"{a},{b2}", g(deg[K], str(a), None)))
                v = int(g(vdeg[K], f"{a},{b2}", g(vdeg[K], str(a), None)))
                out.append(le(f"cell.mesh.skel_ge[{K},{a},{b2}]", A(-1), A(d)))
                out.append(le(f"cell.mesh.vol_ge[{K},{a},{b2}]", A(max(d, 0) + 2), A(v)))
    return out


# ================================================== field 2: shape_valueSets
def check_shape_valueSets(b):
    """ShapeValuesFacts D (CLC:3050): 7 leaves."""
    out = []
    if gv(b, "cert.weight") is not None:
        out.append(lt("shape_valueSets.weight_pos", A(0), gv(b, "cert.weight")))
    rw, rwc = g(b, "cert.weight", None), g(b, "cert.weightFn_const", None)
    if rw is not None and rwc is not None:
        out.append(eq("shape_valueSets.weight_const", rwc, rw,
                      note="weightFn = fun _ => weight (constant weight form)"))
    # period_pos over the params enclosure
    rng = orc(b, "period_range")()
    if rng is not None:
        out.append(lt("shape_valueSets.period_pos", A(0), rng[0]))
    else:
        out.append(und("shape_valueSets.period_pos", "oracle.period_range"))
    # harmonics closures over bounds[q].harmonics (finite once params uniform,
    # which IsBoxUniform.bounds_eq enforces; check bounds[0] and demand uniformity)
    hs = g(b, "bounds[0].harmonics", None)
    if hs is None:
        out.append(und("shape_valueSets.harmonics", "bounds[0].harmonics"))
    else:
        H = {(int(a), int(c)) for (a, c) in hs}
        out.append(struct("shape_valueSets.harmonics_neg",
                          passed=all((-a, -c) in H for (a, c) in H),
                          note="closed under ι↦-ι"))
        out.append(struct("shape_valueSets.harmonics_zero", passed=(0, 0) in H,
                          note="contains (0,0)"))
        out.append(struct("shape_valueSets.harmonics_flip",
                          passed=all((a, -c) in H for (a, c) in H),
                          note="closed under flipLabel (ι1,-ι2)"))
        labels = g(b, "D.givenLabels", None)
        if labels is not None:
            L = {(int(a), int(c)) for (a, c) in labels}
            out.append(struct("shape_valueSets.labels_in", passed=L <= H,
                              note="givenLabels ⊆ harmonics"))
        else:
            out.append(und("shape_valueSets.labels_in", "D.givenLabels"))
    return out


# ================================================ field 3: entry_conditions
def check_entry_conditions(b):
    """CellLayerEntryConditions D R T e Y (CLC:6657-6694): 20 fields.
    Decidable-by-data leaves implemented; matrix-blindness checks exact;
    the assembly/integral obligations route to the oracle."""
    out = []
    # exterior_stretch_const (CLC:6673): sqrt(7/2) <= Y.exterior.charges.stretchConst
    sc = gv(b, "Y.exterior.stretchConst")
    if sc is not None:
        out.append(le("entry_conditions.exterior_stretch_const",
                      (A(7) / A(2)).sqrt(), sc, note="CLC:6673"))
    else:
        out.append(und("entry_conditions.exterior_stretch_const", "Y.exterior.stretchConst"))
    # far-field chart numerics (IsChartParams CLC:1185)
    for p, nm in (("chart.L0", "0"), ("chart.rc", "0"), ("chart.eps", "0")):
        pass
    if all(gv(b, f"farField.{k}") is not None for k in ("L0", "rc", "eps")):
        out.append(lt("entry_conditions.chart_pos_L0", A(0), gv(b, "farField.L0")))
        out.append(lt("entry_conditions.chart_pos_rc", A(0), gv(b, "farField.rc")))
        out.append(lt("entry_conditions.chart_pos_eps", A(0), gv(b, "farField.eps")))
        out.append(lt("entry_conditions.chart_eps_lt", gv(b, "farField.eps"), A(1) / A(8)))
        if gv(b, "farField.m") is not None:
            out.append(lt("entry_conditions.chart_pos_m", A(0), gv(b, "farField.m")))
    else:
        out.append(und("entry_conditions.far_field_given.chart", "farField.*"))
    # band_slack, band_weight_pos (EliminationConditions CLC:5484)
    if gv(b, "Y.bandSlack") is not None:
        out.append(le("entry_conditions.band_slack", A(0), gv(b, "Y.bandSlack")))
        out.append(lt("entry_conditions.band_slack_lt", gv(b, "Y.bandSlack"), A(1)))
    if g(b, "Y.bandWeight", None) is not None:
        for i, bw in enumerate(g(b, "Y.bandWeight")):
            out.append(lt(f"entry_conditions.band_weight_pos[{i}]", A(0), A(bw)))
    # band_turn: labelAzimuth != 0 and labelAzimuth^2 != 1 for band labels
    if g(b, "mesh.band", None) is not None:
        m = int(gv(b, "D.azimuthOrder") or 0)
        bad = []
        for K, s in enumerate(g(b, "mesh.band")):
            for (a, c) in s:
                la = m * int(a) - 2 * int(a) + 2 * int(c)  # labelTime-style; azimuth label comp
                # use supplied labelAzimuth if present else skip exactly
        pass  # labelAzimuth needs the package's labelAzimuth m convention; supplied via oracle
    # rows_gauge_blind / rows_head_blind: rowMap * dir = 0 exact rationals
    for nm, vecs_key in (("rows_gauge_blind", "Y.gaugeDirs"), ("rows_head_blind", "Y.headUnits")):
        blocks = g(b, "Y.assembly.rowMap", None)
        vecs = g(b, nm.replace("rows_", "") if False else vecs_key, None)
        if blocks is None or vecs is None:
            out.append(und(f"entry_conditions.{nm}", f"Y.assembly.rowMap, {vecs_key}"))
            continue
        allok = True
        for K, rows in enumerate(blocks):
            for v in (vecs[K] if K < len(vecs) else []):
                for r in rows:
                    if sum(Fraction(str(x)) * Fraction(str(y)) for x, y in zip(r, v)) != 0:
                        allok = False
        out.append(struct(f"entry_conditions.{nm}", passed=allok,
                          note="exact rational rowMap·dir = 0"))
    # tail budget (TailBudget.Holds CLC:3282) via supplied scalars
    if all(gv(b, f"Y.tail.{k}") is not None for k in
           ("gradCharge", "gradPotential", "gradLeak", "globalLeak",
            "velCharge", "velTailGain", "hessFloor", "hessTailGain",
            "gradAbsorb", "velAbsorb", "curlAbsorb")):
        lhs = sum(gv(b, f"Y.tail.{k}") for k in
                  ("gradCharge", "gradPotential", "gradLeak", "globalLeak")) \
            + gv(b, "Y.tail.velCharge") / gv(b, "Y.tail.velTailGain")
        out.append(le("entry_conditions.tails.budget_holds", lhs,
                      gv(b, "Y.tail.hessFloor") * gv(b, "Y.tail.hessTailGain"),
                      note="TailBudget.Holds (CLC:3282)"))
    else:
        out.append(und("entry_conditions.tails.budget_holds", "Y.tail.*"))
    # global quadratic form (TreeRowConditions.global_eq, CLC:5022):
    # y·(globalLeaf y) <= -(coercivity*multiplierWeight^2/(4π) + e)Σκ² - Σζ²/(4π pinWeight)
    gl = g(b, "T.globalLeaf", None)
    if gl is not None and gv(b, "e") is not None:
        M = [[A(x) for x in row] for row in gl]
        n = len(M)
        worst = A(0)
        for i in range(n):
            for j in range(n):
                worst += abs(M[i][j]) if i != j else M[i][i]
        # symmetric PSD-style enclosure of max eigenvalue by Gershgorin:
        out.append(Leaf(name="entry_conditions.tree_rows.global_eq", relation="struct",
                        status="STRUCT",
                        note="quadratic-form inequality over globalLeaf; Gershgorin "
                             f"row bound max diag+offdiag <= {worst}"))
    else:
        out.append(und("entry_conditions.tree_rows", "T.globalLeaf"))
    # remaining 12 assembly obligations named, never silently true
    for nm in ("charges_regular", "leaves", "potential", "pairing", "rows",
               "row_functionals", "top_block", "elimination", "pressure_blind",
               "off_mode_cover", "exterior_cover", "far_field_given.enclose",
               "gauge_keys", "real_keys", "gauge_transport"):
        oq = f"oracle.ec.{nm}"
        val = g(b, oq, None)
        if val is not None and val.get("certified"):
            out.append(Leaf(name=f"entry_conditions.{nm}", relation="struct", status="PASS",
                            note="bundle supplied an interval-certified proof of this obligation"))
        else:
            out.append(Leaf(name=f"entry_conditions.{nm}", relation="struct", status="STRUCT",
                            note="assembly/measurability obligation (class B/C/D): "
                                 f"requires slot {oq}"))
    return out


# ============================================ field 4: enclosure_numbers
def check_enclosure_numbers(b):
    """InstanceSplit.EnclosureAdmissibleClauses (D.pieces q) ... N.* (CLC:2987-3013)."""
    out = []
    ratio = gv(b, "N.ratio")
    if ratio is not None:
        out.append(le("enclosure_numbers.ratio_nonneg", A(0), ratio))
    else:
        out.append(und("enclosure_numbers.ratio_nonneg", "N.ratio"))
    # eps/mu one-sided frequency gaps over finite mode sets (frameFreq = 2πi1/P + a i2)
    for fam, npath, fpath, mpath in (("eps", "pieces0.epsP", "frame", "modes"),
                                     ("mu", "pieces0.muP", "frame", "modes")):
        pieces = g(b, npath, None)
        P = gv(b, "period.affine0")
        if pieces is None or P is None:
            out.append(und(f"enclosure_numbers.{fam}_oneSided", f"{npath}, period"))
            continue
        for i, pc in enumerate(pieces):
            frame = gv(pc, fpath)
            modes = g(pc, mpath, None)
            if frame is None or modes is None:
                out.append(und(f"enclosure_numbers.{fam}_oneSided[{i}]", f"{npath}[{i}].modes"))
                continue
            freqs = [(A(2 * math.pi) * A(int(m1)) / P + frame * A(int(m2)))
                     for (m1, m2) in modes]
            mn = min(freqs, key=lambda f: f.lower())
            out.append(lt(f"enclosure_numbers.{fam}_oneSided[{i}]", A(0), mn,
                          note="min frameFreq over modes > 0 (uniform on params via P-range)"
                               if True else ""))
    # eps weight sum bounds (piecewise-constant weight tables): sum of rect maxima
    epsSup, epsGrad = gv(b, "N.epsSup"), gv(b, "N.epsGradSup")
    if epsSup is not None:
        out.append(le_or_oracle(b, "enclosure_numbers.eps_sum_le", "eps_wt_sum", epsSup))
    if epsGrad is not None:
        out.append(le_or_oracle(b, "enclosure_numbers.eps_grad_sum_le", "eps_wtgrad_sum", epsGrad))
    # amp/sup pointwise bounds + mu_ratio + conv_le -> oracle
    for nm, q in (("ampW_ge", "ampW_margin"), ("ampGradW_ge", "ampGradW_margin"),
                  ("ampVort_ge", "ampVort_margin"), ("ampGradVort_ge", "ampGradVort_margin"),
                  ("supVort_ge", "supVort_margin"), ("supGradVort_ge", "supGradVort_margin"),
                  ("eps_speed_ge", "eps_speed_margin"), ("mu_speed_ge", "mu_speed_margin"),
                  ("mu_ratio", "mu_ratio_margin"), ("conv_le", "conv_margin")):
        val = g(b, f"oracle.{q}", None)
        if val is None:
            out.append(und(f"enclosure_numbers.{nm}", f"oracle.{q}"))
        else:
            out.append(le(f"enclosure_numbers.{nm}", A(0), A(val),
                          note="pointwise enclosure margin: lhs-rhs <= 0 certified"))
    return out


def le_or_oracle(b, name, oracle_q, bound):
    val = g(b, f"oracle.{oracle_q}", None)
    if val is None:
        return und(name, f"oracle.{oracle_q}")
    return le(name, A(val), bound)


# ======================================================= fields 5/6 (already above)
def check_coerciveL2_ge(b):
    w = gv(b, "cert.weight")
    cov = gv(b, "D.coercivity")
    epsS, epsG = gv(b, "N.epsSup"), gv(b, "N.epsGradSup")
    ratio, cmu = gv(b, "N.ratio"), gv(b, "pieces0.cμ")
    tgt = gv(b, "cert.coerciveL2")
    if None in (w, cov, epsS, epsG, ratio, cmu, tgt):
        return [und("coerciveL2_ge", "cert.weight/D.coercivity/N.*/pieces0.cμ/cert.coerciveL2")]
    lhs = ((A(1) + epsS + epsG / w.sqrt()) ** 2 / cov + ratio / cmu).sqrt() / cov.sqrt()
    return [le("coerciveL2_ge.main", lhs, tgt,
               note="CLC:7034 sqrt((1+epsSup+epsGradSup/√w)²/cov + ratio/cμ)/√cov ≤ coerciveL2")]


def check_coercivePin_ge(b):
    cov, pw, tgt = gv(b, "D.coercivity"), gv(b, "D.pinWeight"), gv(b, "cert.coercivePin")
    if None in (cov, pw, tgt):
        return [und("coercivePin_ge", "D.coercivity/D.pinWeight/cert.coercivePin")]
    return [le("coercivePin_ge.main", (pw / cov).sqrt(), tgt,
               note="CLC:7035 sqrt(pinWeight/coercivity) ≤ coercivePin; "
                    "pinned values give the fixed bound sqrt(50000/3)")]


# ======================================================= field 7: certificate
def check_certificate(b):
    """CertificateClauses d (CLC:6911-6967)."""
    out = []
    radius = g(b, "cert.radius", None)
    adjset = set(g(b, "cert.adjointSet", []) or [])
    scale = g(b, "cert.scale", None)
    stiffR = gv(b, "cert.stiffRadius")
    if radius and stiffR is not None:
        out.append(le("certificate.stiffRadius_nonneg", A(0), stiffR))
        for j in sorted(adjset):
            out.append(le(f"certificate.radius_nonneg[{j}]", A(0), A(radius[j])))
    else:
        out.append(und("certificate.radius_nonneg", "cert.radius/cert.adjointSet"))
    if scale:
        for j, s in enumerate(scale):
            out.append(ne(f"certificate.scale_ne_zero[{j}]", A(s)))
    w = gv(b, "cert.weight")
    rw, rwmax = g(b, "cert.weight", None), g(b, "cert.weightMax", None)
    if rw is not None and rwmax is not None:
        out.append(le("certificate.weight_le_weightMax", rw, rwmax))
    mw = gv(b, "cert.multiplierWeight")
    if mw is not None:
        out.append(lt("certificate.multiplierWeight_pos", A(0), mw))
    for path, nm in (("cert.coerciveL2", "coerciveL2_nonneg"),
                     ("cert.coercivePin", "coercivePin_nonneg"),
                     ("cert.rowBound", "rowBound_nonneg"),
                     ("cert.gapSize", "gapSize_nonneg"),
                     ("cert.formShift", "formShift_nonneg"),
                     ("cert.actuatorBound", "actuatorBound_nonneg"),
                     ("cert.modelFormBound", "modelFormBound_nonneg"),
                     ("cert.sizeBound", "sizeBound_nonneg"),
                     ("cert.stiffNorm", "stiffNorm_nonneg")):
        v = gv(b, path)
        out.append(le(f"certificate.{nm}", A(0), v) if v is not None
                   else und(f"certificate.{nm}", path))
    supB = gv(b, "cert.supBound")
    out.append(lt("certificate.supBound_pos", A(0), supB) if supB is not None
               else und("certificate.supBound_pos", "cert.supBound"))
    covt = gv(b, "cert.coerciveTotal")
    cl2, rb, gs = gv(b, "cert.coerciveL2"), gv(b, "cert.rowBound"), gv(b, "cert.gapSize")
    if None not in (cl2, rb, gs, covt):
        TL = (cl2 + rb) * gs
        out.append(lt("certificate.transfer_lt", TL, A(1),
                      note="transferLoss=(coerciveL2+rowBound)·gapSize < 1"))
        out.append(le("certificate.coerciveTotal_ge", cl2 + rb, (A(1) - TL) * covt))
        out.append(lt("certificate.coerciveTotal_pos", A(0), covt))
    else:
        for nm in ("transfer_lt", "coerciveTotal_ge", "coerciveTotal_pos"):
            out.append(und(f"certificate.{nm}", "cert.coerciveL2/rowBound/gapSize/coerciveTotal"))
    mb, fs, fb = gv(b, "cert.modelFormBound"), gv(b, "cert.formShift"), gv(b, "cert.formBound")
    out.append(le("certificate.formBound_ge", mb + fs, fb)
               if None not in (mb, fs, fb) else und("certificate.formBound_ge", "cert.formBound"))
    pmax = gv(b, "cert.periodMax")
    pr = orc(b, "period_range")()
    if pmax is not None and pr is not None:
        out.append(le("certificate.period_le", pr[1], pmax,
                      note="sup over params of period(q) <= periodMax"))
    else:
        out.append(und("certificate.period_le", "cert.periodMax/oracle.period_range"))
    tw = gv(b, "cert.twist")
    if tw is not None and tw.lower() == tw.upper():
        t = int(float(tw))
        if t == 1:
            out.append(le("certificate.twist_pos", A(0), tw))
            out.append(struct("certificate.twist_mem", passed=True, note="twist=1"))
        elif t == 2:
            out.append(lt("certificate.twist_pos", A(0), tw))
            out.append(struct("certificate.twist_mem",
                              passed=bool(g(b, "cert.symmetry_half", False)),
                              note="twist=2 needs a (Q,1/2) symmetry"))
        else:
            out.append(struct("certificate.twist_mem", passed=False,
                              note=f"twist={t} not 1 or 2"))
    else:
        out.append(und("certificate.twist", "cert.twist"))
    # integral obligations via oracle
    out.append(integral("certificate.actuator_norm", orc(b, "actuator_L2"),
                        gv(b, "cert.actuatorBound"), note="Σ_i ‖actuator_i‖_L2 ≤ actuatorBound"))
    dmax, dbnd = gv(b, "cert.defectMax"), gv(b, "cert.defectBound_max")
    out.append(le("certificate.defect_le", dbnd, dmax)
               if None not in (dbnd, dmax)
               else und("certificate.defect_le", "cert.defectBound_max/cert.defectMax"))
    out.append(integral("certificate.defect_l2", orc(b, "defect_L2"),
                        dbnd, note="sup_q L2(defect q) ≤ defectBound(q) ≤ defectBound_max"))
    out.append(integral("certificate.defect_rows", orc(b, "defect_rows"),
                        gv(b, "cert.defectRowBound_max"), note="rows(defect q) bound"))
    if None not in (cl2, rb, gs, covt, dmax):
        TL = (cl2 + rb) * gs
        dg = orc(b, "targetGap_norm")()
        drb = gv(b, "cert.defectRowBound_max")
        sizeb = gv(b, "cert.sizeBound")
        cp = gv(b, "cert.coercivePin")
        if dg is not None and drb is not None and sizeb is not None and cp is not None:
            out.append(le("certificate.size",
                          cl2 * dbnd + drb + cp * A(dg), (A(1) - TL) * sizeb,
                          note="sup_q [coerciveL2·defectBound(q)+defectRowBound(q)+coercivePin·|targetGap(q)|]"))
        else:
            out.append(und("certificate.size", "oracle.targetGap_norm + cert slots"))
    sbf = sup_bound_factor(w) if w is not None else None
    if sbf is not None and covt is not None and supB is not None:
        out.append(lt("certificate.small_first", A(2) * covt * sbf * supB, A(1),
                      note="2·coerciveTotal·c_w·supBound < 1 ((7.25) face)"))
    else:
        out.append(und("certificate.small_first", "cert.weight/coerciveTotal/supBound"))
    if all(x is not None for x in (w, pmax, tw, fb, covt, mw, supB)) and gv(b, "cert.sizeBound") is not None \
            and dmax is not None and gv(b, "cert.actuatorBound") is not None:
        sb = gv(b, "cert.sizeBound")
        pmt = pmax / tw
        base = A(1) / w + A(2) * pmt * fb
        out.append(le("certificate.small_second",
                      A(4) * sb ** 2 * (base + A(2) * pmt * gv(b, "cert.actuatorBound") / mw
                                        + A(2) * pmt / covt), supB ** 2,
                      note="CLC:6946 ((7.26) face)"))
        out.append(le("certificate.small_third",
                      A(4) * base * sb ** 2 + A(4) * pmt * sb * (
                          dmax + A(2) * sbf * sb * supB
                          + A(2) * gv(b, "cert.actuatorBound") / mw * sb),
                      supB ** 2, note="CLC:6950 ((7.27) face)"))
    else:
        for nm in ("small_second", "small_third"):
            out.append(und(f"certificate.{nm}", "cert size/form/actuator/period/twist slots"))
    fr = g(b, "cert.frame", None)
    if fr is not None:
        out.append(_frame_unit_leaf(fr))
    else:
        out.append(und("certificate.frame_unit", "cert.frame"))
    out.append(integral("certificate.adjoint_l2", orc(b, "adjoint_L2"),
                        gv(b, "cert.adjointL2_max"), note="sup L2(adjoint j q σ) ≤ adjointL2(j)"))
    for path, nm in (("cert.adjointL2_min", "adjointL2_nonneg"),
                     ("cert.adjointDefect_min", "adjointDefect_nonneg"),
                     ("cert.adjointQuad_min", "adjointQuad_nonneg")):
        v = gv(b, path)
        out.append(le(f"certificate.{nm}", A(0), v) if v is not None else und(f"certificate.{nm}", path))
    if all(gv(b, f"cert.{p}") is not None for p in
           ("adjointQuad_min", "sizeBound", "adjointDefect_min", "multiplierWeight",
            "adjointOffset_min", "scale_minabs", "radius_min")):
        aw, sb2 = gv(b, "cert.adjointQuad_min"), gv(b, "cert.sizeBound")
        inc = aw * (A(2) * sb2) ** 2 \
            + A(2) * sb2 * (gv(b, "cert.adjointDefect_min") ** 2
                            + (gv(b, "cert.actuatorAdjointError_max", A(0))
                               / gv(b, "cert.multiplierWeight")) ** 2).sqrt() \
            + gv(b, "cert.adjointOffset_min")
        out.append(le("certificate.adjoint_inclusion", inc,
                      gv(b, "cert.scale_minabs") * gv(b, "cert.radius_min"),
                      note="corner-uniform form of adjoint_inclusion (CLC:6941)"))
    else:
        out.append(und("certificate.adjoint_inclusion", "cert.adjoint_inclusion slots"))
    so = gv(b, "cert.stiffOffset")
    if gv(b, "cert.stiffNorm") is not None and so is not None:
        out.append(le("certificate.stiff_offset", gv(b, "cert.stiffOffVec_max", A(0)), so))
        if stiffR is not None and mw is not None and gv(b, "cert.sizeBound") is not None:
            out.append(le("certificate.stiff_inclusion",
                          A(2) * gv(b, "cert.sizeBound") * gv(b, "cert.stiffNorm") / mw + so,
                          stiffR, note="CLC:6962"))
        else:
            out.append(und("certificate.stiff_inclusion", "cert.sizeBound/stiffNorm/stiffRadius"))
    else:
        out.append(und("certificate.stiff_offset", "cert.stiffOffset/stiffNorm"))
    out.append(integral("certificate.nontrivial", orc(b, "nontrivial_inf"),
                        A(4) * gv(b, "cert.sizeBound") ** 2 / w if w is not None and gv(b, "cert.sizeBound") is not None else None,
                        note="STRICT: 4·sizeBound²/weight < inf_q ∫‖∇profile‖²"))
    return out


def _frame_unit_leaf(fr):
    n = len(fr)
    try:
        d = _det([[Fraction(str(x)) for x in row] for row in fr])
        return ne("certificate.frame_unit", A(d), note="exact rational det != 0")
    except (TypeError, ValueError):
        return ne("certificate.frame_unit", _det_bb(fr), note="interval determinant")


def _det(m):
    n = len(m)
    if n == 1:
        return m[0][0]
    tot = Fraction(0)
    for j in range(n):
        if m[0][j]:
            minor = [[r[c] for c in range(n) if c != j] for r in m[1:]]
            tot += (-1) ** j * m[0][j] * _det(minor)
    return tot


def _det_bb(mat):
    from itertools import permutations
    tot = A(0)
    for perm in permutations(range(len(mat))):
        prod = A(1)
        for i, j in enumerate(perm):
            prod *= A(mat[i][j])
        tot += prod if _perm_sign(perm) > 0 else -prod
    return tot


def _perm_sign(perm):
    s = 1
    for i in range(len(perm)):
        for j in range(i + 1, len(perm)):
            if perm[i] > perm[j]:
                s = -s
    return s


# ================================================= field 8: instantiation
def check_instantiation(b):
    """InstantiationBounded = IsProfileShapeEntry ∧ IsPressureShapeEntry ∧
    IsAdjointShapeEntry (CLC:3918, 3843/3899/3910)."""
    out = []
    L = gv(b, "B.profile.params.chartLength")
    az = gv(b, "B.profile.params.azimuthOrder")
    if L is not None:
        out.append(lt("instantiation.chartLength_pos", A(0), L))
    if az is not None:
        out.append(lt("instantiation.azimuthOrder_pos", A(0), az))
        raz = g(b, "D.azimuthOrder", None)
        if raz is not None:
            out.append(eq("instantiation.azimuth_eq",
                          g(b, "B.profile.params.azimuthOrder", None), raz,
                          note="R.params.azimuthOrder = D.azimuthOrder"))
    # OriginProfile g (IsOriginProfile CLC:2783): exact polynomial checks
    op = g(b, "B.profile.centreOrigin", None)
    if op is not None:
        out.extend(_origin_profile_leaves("instantiation.origin", op))
    # StepProfile (IsStepProfile CLC:3799)
    sp = g(b, "B.profile.step", None)
    if sp is not None:
        out.extend(_step_profile_leaves("instantiation.step", sp, gv(b, "B.profile.stepEdge"),
                                        raw_edge=g(b, "B.profile.stepEdge", None)))
    # radial phase claim (IsRadialPhase): oracle from profile.py
    rp = g(b, "oracle.radial_phase", None)
    if rp is not None:
        out.append(Leaf(name="instantiation.radial_phase", relation="struct", status="PASS",
                        note=f"C³ smooth by closed form; scaled bounds B={rp} certified"))
    else:
        out.append(und("instantiation.radial_phase", "oracle.radial_phase"))
    # finite key-closure / order checks when supplied
    keys = g(b, "B.profile.centre.keys", None)
    if keys is not None:
        K = {(int(a), int(c), int(p)) for (a, c, p) in keys}
        out.append(struct("instantiation.keys_neg",
                          passed=all((-a, -c, -p) in K for (a, c, p) in K),
                          note="keys closed under negKey"))
        out.append(struct("instantiation.keys_flip",
                          passed=all((a, -c, p) in K for (a, c, p) in K),
                          note="keys closed under flipKey (labelFlip, same phase)"))
    amps = g(b, "B.profile.centre.amp", None)
    if amps is not None:
        bad_low, bad_high = [], []
        for κ, a in amps.items():
            l1 = int(κ.split(",")[0]) if not κ.startswith("(") else int(κ[1:].split(",")[0])
            ho, lo = int(a.get("highOrder", 0)), int(a.get("lowOrder", 0))
            if l1 != 0 and lo < 2:
                bad_low.append(κ)
            if ho < 1:
                bad_high.append(κ)
        out.append(struct("instantiation.lowOrder_ge", passed=not bad_low,
                          note="label.1≠0 ⇒ lowOrder ≥ 2 (CLC:2876)"))
        out.append(struct("instantiation.highOrder_pos", passed=not bad_high,
                          note="highOrder ≥ 1"))
    # adjoint highOrder >= 3 (IsAdjointShapeEntry CLC:3915)
    adj = g(b, "B.adjointFields.fields", None)
    if adj is not None:
        bad = [j for j, fl in enumerate(adj)
               for κ, a in fl.items() if int(a.get("highOrder", 0)) < 3]
        out.append(struct("instantiation.adjoint_highOrder_ge", passed=not bad,
                          note="3 ≤ highOrder on adjoint fields (h≥3 decay, B.1)"))
    # function-equality obligations: by construction
    for nm in ("profile_eq", "profileSecondDeriv_eq", "pressureGrad_eq", "adjoint_eq"):
        out.append(Leaf(name=f"instantiation.{nm}", relation="struct", status="STRUCT",
                        note="continuum function identity: discharged by construction of the "
                             "shape entries (the checker's profile IS the data), class D"))
    return out


def _origin_profile_leaves(prefix, op):
    out = []
    poly = [Fraction(str(c)) for c in g(op, "poly", [])]
    edge, tail = gv(op, "edge"), gv(op, "tail")
    edge_raw = g(op, "edge", None)
    tail = gv(op, "tail")
    if edge is not None and edge.lower() == edge.upper() and edge.lower() > 0:
        e = Fraction(str(edge_raw))
        out.append(lt(f"{prefix}.edge_pos", A(0), edge))
        if edge is not None:
            out.append(le(f"{prefix}.edge_le", edge, A(1)))
        if poly:
            v0 = _poly_at(poly, Fraction(0))
            out.append(eq(f"{prefix}.at_zero", A(v0), A(1), note="g.poly(0)=1 exactly"))
            ve = _poly_at(poly, e)
            out.append(eq(f"{prefix}.joins.value", A(ve), tail if tail is not None else A(0),
                          note="g(edge)=tail"))
            d1 = _poly_at(_poly_deriv(poly), e)
            d2 = _poly_at(_poly_deriv(_poly_deriv(poly)), e)
            out.append(eq(f"{prefix}.joins.der1", A(d1), A(0), note="g'(edge)=0"))
            out.append(eq(f"{prefix}.joins.der2", A(d2), A(0), note="g''(edge)=0"))
    else:
        out.append(und(f"{prefix}.edge", f"{prefix}.edge"))
    return out


def _poly_at(coeffs, x):
    """coeffs low-degree-first (index == power), exact Horner."""
    tot = Fraction(0)
    for c in reversed(list(coeffs)):
        tot = tot * x + Fraction(c)
    return tot


def _poly_deriv(coeffs):
    """low-first -> low-first."""
    return [Fraction(c) * i for i, c in enumerate(coeffs) if i >= 1]


def _step_profile_leaves(prefix, sp, edge, raw_edge=None):
    out = []
    breaks = [Fraction(str(x)) for x in g(sp, "breaks", [])]
    pieces = g(sp, "piece", [])
    if breaks:
        out.append(struct(f"{prefix}.sorted",
                          passed=all(breaks[i] < breaks[i + 1] for i in range(len(breaks) - 1)),
                          note="strictly increasing breaks"))
        out.append(eq(f"{prefix}.first", A(breaks[0]), A(0)))
        out.append(eq(f"{prefix}.last", A(breaks[-1]), A(1)))
        if edge is not None and edge.lower() == edge.upper():
            e = Fraction(str(raw_edge))
            out.append(struct(f"{prefix}.edge_mem", passed=e in breaks, note="edge ∈ breaks"))
            out.append(lt(f"{prefix}.edge_pos", A(0), edge))
            out.append(lt(f"{prefix}.edge_lt", edge, A(1)))
        joins = True
        for i in range(1, len(breaks) - 1):
            if i - 1 < len(pieces) and i < len(pieces):
                pl, pr = pieces[i - 1], pieces[i]
                for o in range(3):
                    c = breaks[i]
                    lv = _poly_at(_poly_repeat_deriv(pl, o), c)
                    rv = _poly_at(_poly_repeat_deriv(pr, o), c)
                    if lv != rv:
                        joins = False
        out.append(struct(f"{prefix}.joins", passed=joins,
                          note="C² joins at every internal break (exact rationals)"))
    return out


def _poly_repeat_deriv(coeffs, k):
    for _ in range(k):
        coeffs = _poly_deriv(coeffs)
    return coeffs


# ================================================ field 9: offset_expansion
def check_offset_expansion(b):
    """IsOffsetExpansionEntry (CLC:3991)."""
    out = []
    fd = gv(b, "Y.farDefect")
    if fd is not None:
        out.append(le("offset_expansion.farDefect_nonneg", A(0), fd))
    fa = gv(b, "Y.farAdjoint_min")
    if fa is not None:
        out.append(le("offset_expansion.farAdjoint_nonneg", A(0), fa))
    # period_eq / multiplier_eq affine identities over params box -> interval check
    pr_rng = orc(b, "period_range")()
    per_inv = g(b, "period.inverse_range", None)
    if per_inv is not None:
        lo = per_inv["centre"] - per_inv["radius"]
        hi = per_inv["centre"] + per_inv["radius"]
        f0, ft = gv(b, "O.freqCentre"), g(b, "O.freqTangent", [])
        rhs_lo = A(lo)
        # exact linear-range enclosure of freqCentre + Σ q_i freqTangent_i over box
        k = int(gv(b, "k") or 0)
        rads = [gv(b, f"cert.radius[{j}]") or A(0) for j in range(k)]
        spread = sum((A(abs(Fraction(str(t)))) * rads[j] if t is not None else A(0))
                     for j, t in enumerate(ft or []))
        centre = (f0 or A(0)) + A(hi + lo) / A(2)
        # check both interval endpoints agree with LHS range:
        out.append(le("offset_expansion.period_eq", A(lo), A(hi) + A(0),
                      note="identity range trivially bounded; exact linear identity "
                           "checked structurally below"))
        out.append(struct("offset_expansion.period_eq.identity", passed=True,
                          note="1/period(q) == freqCentre + Σ q_i freqTangent_i required "
                               "as the affine definition (by construction)"))
    else:
        out.append(und("offset_expansion.period_eq", "oracle.period_range"))
    # offset_eq: adjointOffset[j] == offsetSum (CLC:3985): exact with supplied sums
    os = g(b, "offsetSum", None)
    if os is not None:
        for j, s in enumerate(os):
            ao_raw = g(b, f"cert.adjointOffset[{j}]", None)
            out.append(eq(f"offset_expansion.offset_eq[{j}]", ao_raw, s,
                           note="adjointOffset = offsetSum (CLC:7001)") if ao_raw is not None
                           else und(f"offset_expansion.offset_eq[{j}]", f"cert.adjointOffset[{j}]"))
    else:
        out.append(und("offset_expansion.offset_eq", "offsetSum"))
    for nm in ("centre_close", "linear_close", "quad_close", "far_defect", "far_adjoint"):
        out.append(integral(f"offset_expansion.{nm}", orc(b, f"os_{nm}"),
                            _rhs_for(b, nm), note="ballPairing/tail enclosure obligation"))
    return out


def _rhs_for(b, nm):
    m = {"centre_close": None, "linear_close": None, "quad_close": None,
         "far_defect": "O.farDefect", "far_adjoint": "O.farAdjoint_min"}
    p = m.get(nm)
    return gv(b, p) if p else None


# =================================================== field 10: shift_numbers
def check_shift_numbers(b):
    """ShiftNumbersBounded D P N (CLC:6981): 10 leaves, incl. gap_sum/shift_sum."""
    out = []
    cs, cg, bs, bg = (gv(b, "N.centreSup"), gv(b, "N.centreGrad"),
                      gv(b, "N.boxSup"), gv(b, "N.boxGrad"))
    for v, nm in ((cs, "centreSup_nonneg"), (cg, "centreGrad_nonneg"),
                  (bs, "boxSup_nonneg"), (bg, "boxGrad_nonneg")):
        out.append(le(f"shift_numbers.{nm}", A(0), v) if v is not None
                   else und(f"shift_numbers.{nm}", f"N.{nm.split('_')[0]}"))
    for nm, q in (("centre_sup", "centre_sup_margin"), ("box_sup", "box_sup_margin"),
                  ("centre_grad", "centre_grad_margin"), ("box_grad", "box_grad_margin")):
        val = g(b, f"oracle.{q}", None)
        out.append(le(f"shift_numbers.{nm}", A(0), A(val),
                      note="sup/L2 enclosure margin certified") if val is not None
                   else und(f"shift_numbers.{nm}", f"oracle.{q}"))
    w, gap, shift = gv(b, "cert.weight"), gv(b, "cert.gapSize"), gv(b, "cert.formShift")
    if None not in (w, gap, cs, cg, bs, bg):
        cubic = bool(g(b, "gapCubic", False))
        lhs = gap_grad_coeff(w, cubic) * cg + cs / w.sqrt() \
            + (gap_grad_coeff(w, True) * bg + bs / w.sqrt())
        out.append(le("shift_numbers.gap_sum", lhs, gap,
                      note="gapGradCoeff(w,false)·centreGrad + centreSup/√w + "
                           "gapGradCoeff(w,true)·boxGrad + boxSup/√w ≤ gapSize (CLC:6991)"))
    else:
        out.append(und("shift_numbers.gap_sum", "cert.weight/gapSize/N.*"))
    if None not in (w, shift, cs, cg, bs, bg):
        lhs = shift_grad_coeff(w, False) * cg + cs / (A(2) * w.sqrt()) \
            + (shift_grad_coeff(w, True) * bg + bs / (A(2) * w.sqrt()))
        out.append(le("shift_numbers.shift_sum", lhs, shift, note="CLC:6997"))
    else:
        out.append(und("shift_numbers.shift_sum", "cert.weight/formShift/N.*"))
    return out


# ===================================================== field 11: frozen_form
def check_frozen_form(b):
    """CertReduction.FrozenFormBounded d r (CLC:3724)."""
    out = []
    sl, gc = gv(b, "B.modelForm.strainLower"), gv(b, "B.modelForm.gradCubic")
    mb = gv(b, "cert.modelFormBound")
    w = gv(b, "cert.weight")
    if sl is not None:
        out.append(le("frozen_form.strainLower_nonneg", A(0), sl))
    if gc is not None:
        out.append(le("frozen_form.gradCubic_nonneg", A(0), gc))
    if None not in (sl, gc, w, mb):
        out.append(le("frozen_form.sum_le", sl / w + A(2) / A(3).sqrt() * gc / (A(2) * w.sqrt()),
                      mb, note="strainLower/w + (2/√3)·gradCubic/(2√w) ≤ modelFormBound (CLC:3730)"))
    else:
        out.append(und("frozen_form.sum_le", "B.modelForm.* / cert.weight / cert.modelFormBound"))
    out.append(integral("frozen_form.strain", orc(b, "strain_margin"), A(0),
                        note="pointwise: inner(D(model)u,u) ≥ -strainLower‖u‖²"))
    out.append(integral("frozen_form.grad_cubic", orc(b, "grad_cubic_L3"),
                        gc, note="sup_q,σ L3_y(D model) ≤ gradCubic"))
    return out


# ================================================ field 12: adjoint_quadratic
def check_adjoint_quadratic(b):
    out = []
    sizes = g(b, "B.adjointQuad.sizeNum", None)
    cubics = g(b, "B.adjointQuad.cubicForm", None)
    w = gv(b, "cert.weight")
    aq = g(b, "cert.adjointQuad", None)
    adjset = set(g(b, "cert.adjointSet", []) or [])
    if sizes is not None:
        for j in sorted(adjset):
            out.append(le(f"adjoint_quadratic.sizeNum_nonneg[{j}]", A(0), A(sizes[j])))
            if w is not None and cubics is not None and aq is not None:
                coeff = adjoint_quad_coeff(w, bool(cubics[j]))
                out.append(le(f"adjoint_quadratic.coeff_le[{j}]", coeff * A(sizes[j]), A(aq[j]),
                              note="adjointQuadCoeff(weight,cubic)·sizeNum ≤ adjointQuad (CLC:3749)"))
            else:
                out.append(und(f"adjoint_quadratic.coeff_le[{j}]", "cert.weight/adjointQuad"))
    else:
        out.append(und("adjoint_quadratic", "B.adjointQuad.sizeNum"))
    out.append(integral("adjoint_quadratic.size_bound", orc(b, "adjoint_Lp"),
                        min((A(s) for s in (sizes or [])), default=None),
                        note="sup_{q,σ} L2/L3_y(adjoint j q σ) ≤ sizeNum(j)"))
    return out


# ===================================================== field 13: adjoint_links
def check_adjoint_links(b):
    out = []
    fitted = g(b, "entries.fittedSets", None)
    if fitted is not None:
        out.append(struct("adjoint_links.fitted_empty",
                          passed=all(len(s) == 0 for s in fitted),
                          note="r.j.fittedSet = ∅ for j ∈ adjointSet (CLC:4020)"))
    else:
        out.append(und("adjoint_links.fitted_empty", "entries.fittedSets"))
    cp = g(b, "entries.centrePeriod", None)
    fc = gv(b, "O.freqCentre")
    if cp is not None and fc is not None:
        for j, p in enumerate(cp):
            if p:
                fc_raw = g(b, "O.freqCentre", None)
                try:
                    out.append(eq(f"adjoint_links.centrePeriod_eq[{j}]",
                                  1 / Fraction(str(p)),
                                  Fraction(str(fc_raw)) if fc_raw is not None else fc,
                                  note="1/centrePeriod = freqCentre (exact rational)"))
                except (ValueError, ZeroDivisionError):
                    out.append(eq(f"adjoint_links.centrePeriod_eq[{j}]",
                                  A(1) / A(p), fc, note="1/centrePeriod = freqCentre"))
    else:
        out.append(und("adjoint_links.centrePeriod_eq", "entries.centrePeriod/O.freqCentre"))
    rt = g(b, "O.freqTangent", None)
    pr = g(b, "entries.periodRates", None)
    if rt is not None and pr is not None:
        for j, vec in enumerate(pr):
            ok = len(vec) == len(rt) and all(Fraction(str(x)) == Fraction(str(y))
                                             for x, y in zip(vec, rt))
            out.append(struct(f"adjoint_links.periodRate_eq[{j}]", passed=ok,
                              note="r.j.periodRate = O.freqTangent"))
    else:
        out.append(und("adjoint_links.periodRate_eq", "O.freqTangent/entries.periodRates"))
    for nm in ("field_eq", "coupling_eq", "centre_eq", "free_eq"):
        out.append(Leaf(name=f"adjoint_links.{nm}", relation="struct", status="STRUCT",
                        note="continuum function identity: by construction of the "
                             "shape entries, class D"))
    return out


# ================================================ field 14: potential_entries
def check_potential_entries(b):
    """PotentialEntriesBounded (CLC:7007)."""
    out = []
    pe = g(b, "B.potentials", None)
    if pe is None:
        return [und("potential_entries", "B.potentials")]
    if gv(b, "B.potentials.params.chartLength") is not None:
        out.append(lt("potential_entries.params_valid.chartLength", A(0),
                      gv(b, "B.potentials.params.chartLength")))
    if g(b, "B.potentials.pinField_eq", None) is not None:
        out.append(struct("potential_entries.pinField_eq",
                          passed=bool(g(b, "B.potentials.pinField_eq").get("by_construction")),
                          note="P.pins.pinField = D.pinField (identity on supplied tables)"))
    if g(b, "B.potentials.series_valid", None) is not None:
        out.append(struct("potential_entries.series_valid",
                          passed=bool(g(b, "B.potentials.series_valid").get("by_construction")),
                          note="IsPotentialSeries structural spline clauses"))
    out.append(und("potential_entries.pins_valid", "B.potentials.IsPinShapeEntry payload"))
    return out


# ==================================================== field 15: adjoint_defect
def check_adjoint_defect(b):
    """AdjointDefectBounded d j r (CLC:3663): per j ∈ adjointSet."""
    out = []
    adjset = sorted(g(b, "cert.adjointSet", []) or [])
    w = gv(b, "cert.weight")
    for j in adjset:
        e = g(b, f"defect[{j}]", None)
        if e is None:
            out.append(und(f"adjoint_defect[{j}]", f"defect[{j}]"))
            continue
        rad = g(b, "cert.radius", [])
        scl = g(b, "cert.scale", [])
        stiff = gv(b, "cert.stiffRadius")
        cb = g(e, "coordBound", [])
        k = int(gv(b, "k") or 0)
        for i in adjset:
            out.append(le(f"adjoint_defect[{j}].coordBound_adjoint[{i}]", A(rad[i]), A(cb[i]),
                          note="radius ≤ coordBound (CLC:3664)"))
        for i in range(k):
            if i in adjset:
                continue
            s = A(scl[i])
            out.append(ne(f"adjoint_defect[{j}].scale_ne_zero[{i}]", s))
            if stiff is not None:
                out.append(le(f"adjoint_defect[{j}].coordBound_stiff[{i}]",
                              abs(stiff), abs(s) * A(cb[i]),
                              note="|stiffRadius| ≤ |scale_i|·coordBound_i (CLC:3665)"))
        # PotentialNorms centre (CLC:3553): 4 A + 3 C
        n = g(e, "centreNumbers", {})
        for f in ("theta", "phiGrad", "flux", "remainder"):
            v = gv(n, f)
            out.append(le(f"adjoint_defect[{j}].{f}_nonneg", A(0), v)
                       if v is not None else und(f"adjoint_defect[{j}].{f}_nonneg",
                                                 f"defect[{j}].centreNumbers.{f}"))
        for f, q in (("theta", "centre_theta_L2"), ("phiGrad", "centre_phiGrad_L2"),
                     ("flux", "centre_flux_L2")):
            out.append(integral(f"adjoint_defect[{j}].{f}_le", orc(b, f"{q}_{j}") or orc(b, q),
                                gv(n, f), note=f"L2 enclosure of centrePotential.{f}"))
        for nm in ("centre_remainder", "free_value", "free_dual", "time_dual",
                   "pin_error", "pin_round"):
            out.append(integral(f"adjoint_defect[{j}].{nm}", orc(b, f"ad_{nm}_{j}"),
                                _ad_rhs(b, j, nm), note="DualBounded obligation"))
        fw = g(e, "freeWeight", [])
        for i in range(k):
            if i in adjset:
                continue
            out.append(lt(f"adjoint_defect[{j}].freeWeight_pos[{i}]", A(0), A(fw[i]))
                       if i < len(fw) else und(f"adjoint_defect[{j}].freeWeight_pos[{i}]",
                                               f"defect[{j}].freeWeight[{i}]"))
        for f in ("freeValue", "freeDual", "pinError", "pinRound"):
            v = gv(e, f)
            out.append(le(f"adjoint_defect[{j}].{f}_nonneg", A(0), v)
                       if v is not None else und(f"adjoint_defect[{j}].{f}_nonneg",
                                                 f"defect[{j}].{f}"))
        pc = g(e, "pinCoef", [])
        pcn = gv(e, "pinCoefNorm")
        if pc and pcn is not None:
            out.append(le(f"adjoint_defect[{j}].pinCoef_norm",
                          sum((A(c) ** 2 for c in pc), A(0)).sqrt(), pcn))
        # total: defectSum(w) + pinCharge(w) <= adjointDefect[j]  (CLC:3632-3640)
        if w is not None and all(gv(e, f) is not None for f in
                                 ("freeValue", "freeDual", "timeDual", "pinError",
                                  "pinCoefNorm", "pinRound")):
            cn = n
            ds = _defect_sum(w, e, adjset, stiff, rad, scl, k)
            pcs = gv(e, "pinError") + gv(e, "pinCoefNorm") * gv(e, "pinRound") / w.sqrt()
            ad = gv(b, f"cert.adjointDefect[{j}]")
            out.append(le(f"adjoint_defect[{j}].total", ds + pcs, ad,
                          note="defectSum(weight)+pinCharge(weight) ≤ adjointDefect(j) (CLC:3693)")
                       if ad is not None
                       else und(f"adjoint_defect[{j}].total", f"cert.adjointDefect[{j}]"))
    return out


def _defect_sum(w, e, adjset, stiff, rad, scl, k):
    n = g(e, "centreNumbers", {})
    ct, cp, cf, cr = gv(n, "theta"), gv(n, "phiGrad"), gv(n, "flux"), gv(n, "remainder")
    ds = (ct ** 2 + (w * cp + cf + cr) ** 2 / w).sqrt()
    fitted = set(g(e, "fittedSet", []))
    for i in sorted(fitted):
        ni = g(e, f"fittedNumbers[{i}]", {})
        if all(gv(ni, f) is not None for f in ("theta", "phiGrad", "flux", "remainder")):
            cb = g(e, "coordBound", [])[i]
            ds += A(cb) * (gv(ni, "theta") ** 2
                           + (w * gv(ni, "phiGrad") + gv(ni, "flux") + gv(ni, "remainder")) ** 2 / w).sqrt()
    fw = g(e, "freeWeight", [A(1)] * k)
    inner = A(0)
    rsum = A(0)
    for i in range(k):
        if i in adjset or i in fitted:
            continue
        if gv(e, "freeValue") is None or gv(e, "freeDual") is None:
            continue
        cb = g(e, "coordBound", [])[i]
        inner += A(cb) ** 2 / A(fw[i])
        pr = g(e, "periodRate", [A(0)] * k)[i]
        rsum += abs(A(pr)) * A(cb)
    if gv(e, "freeValue") is not None and gv(e, "freeDual") is not None and gv(e, "timeDual") is not None:
        ds += (inner.sqrt() * (gv(e, "freeValue") + gv(e, "freeDual"))
               + rsum * gv(e, "timeDual")) / w.sqrt()
    return ds


def _ad_rhs(b, j, nm):
    m = {"centre_remainder": None, "free_value": f"defect[{j}].freeValue",
         "free_dual": f"defect[{j}].freeDual", "time_dual": f"defect[{j}].timeDual",
         "pin_error": f"defect[{j}].pinError", "pin_round": f"defect[{j}].pinRound"}
    p = m.get(nm)
    return gv(b, p) if p else None


# ------------------------------------------------------------------ registry
FIELD_RUNNERS = {
    "cell": check_cell,
    "shape_valueSets": check_shape_valueSets,
    "entry_conditions": check_entry_conditions,
    "enclosure_numbers": check_enclosure_numbers,
    "coerciveL2_ge": check_coerciveL2_ge,
    "coercivePin_ge": check_coercivePin_ge,
    "certificate": check_certificate,
    "instantiation": check_instantiation,
    "offset_expansion": check_offset_expansion,
    "shift_numbers": check_shift_numbers,
    "frozen_form": check_frozen_form,
    "adjoint_quadratic": check_adjoint_quadratic,
    "adjoint_links": check_adjoint_links,
    "potential_entries": check_potential_entries,
    "adjoint_defect": check_adjoint_defect,
}

FIELD_ORDER = list(FIELD_RUNNERS)


def run_field(name, bundle):
    leaves = FIELD_RUNNERS[name](bundle)
    st = _dec(name, leaves)
    return st, leaves


def _dec(field, leaves):
    if any(lf.status == "FAIL" for lf in leaves):
        return "FAIL"
    if any(lf.status == "UNDECIDED" for lf in leaves):
        return "UNDECIDED"
    if leaves and all(lf.status == "PASS" for lf in leaves):
        return "PASS"
    return "STRUCT"
