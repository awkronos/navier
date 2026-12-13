"""CELLATTACK-1213B follow-up: Taylor-Green-class TRIAD sweep.

The coordinator question: can RETAINED nonlinear flux (partial advection
- Laplacian balance, the only structure the Beltrami wall left open) push
the defect-per-energy factor K below the closure ceiling 0.02605?

ANSWER (analytic, then minted): NO — and the reason is stronger than the
Beltrami identity. The Leray-projected advection is SKEW-ADJOINT:

    <W, P[(W.grad)W]> = 0        for every divergence-free W,
                                every mode content, periodic or decaying

so in the energy pairing with the defect equation, the nonlinear flux
contributes EXACTLY ZERO to the defect/energy budget: it can redistribute
energy among modes but can neither absorb the Laplacian arm nor feed the
scaling arm. Chaining over one sigma-period (W(0)=R W(P) up to an
isometry keeps ||W|| periodic, so <W, d_sigma W> integrates to 0):

    nu*||grad W||^2 + s*||W||^2 = <W, r>,   s = +1/4 sink  (forward sign)
    nu*||grad W||^2 - s*||W||^2 = <W, r>,   s = +1/4 source (reversed sign)

with r the defect. Cauchy-Schwarz then gives, for EVERY sigma-periodic
L^2 family (TG2D, Dorrejee-Soward helicity triads, arbitrary Galerkin
mode content, Beltrami as a subcase):

    defect >= sqrt(I) * (nu*kappa +/- s/kappa)   under I = kappa^2||W||^2
    inf over continuous kappa of (nu*kappa + s/kappa) = 2*sqrt(nu*s)
    source-sign lattice minimum: nu*kappa - s/kappa at kappa = 2pi = 6.26

At the similarity-normalized nu = 1 and s = 1/4 the CONTINUOUS floor is
K_inf = 2*sqrt(nu*s) = 1.0 - still 38x above the ceiling 0.02605; the
lattice-surrogate floors are 54x (TG2D kappa=sqrt2), 66x (DS kappa=sqrt3)
and 241x (kappa=2pi sink-sign exact). Feasibility (inf K < ceiling)
would require nu*s < (ceiling/2)^2 = 1.7e-4: with s pinned 1/4 that is
nu <= 6.8e-4, unreachable because nu is normalized out of the similarity
variables (profile equations carry nu = 1). The ONLY surviving region is
where the identity itself is inapplicable: the published (1+|y|)^{-1}
decay class has ||W||_{L^2} = infinity on R^3 (W ~ 1/|y|: int r^2/r^2
diverges), so the energy pairing is not a finite statement - which is
precisely the regime the 7 data families of the cell system exist to
localize. That residue belongs to the bridge-predicate lanes (the ten
predicates of the AB-IMPROVE handoff), not to L^2-profile numeric search.

Rank-1 prepruner (AB-IMPROVE-1213 handoff, docs/ab-search-space-1213.md,
lane commit ef7cca5): gates applied BEFORE minting -
  (i)   residual gate:    defectBound q < 1/2000 = 5e-4
  (ii)  box-corner:       |scale j| * radius j budgets (strict enclosure)
  (iii) eps tolerance:    epsSup + 1.13266*epsGradSup
                          <= (3/50)*(1-tl)*sizeBound/delta - 1
  (iv)  D1 pin law:       targetGap = 0 forced (target_eq) -> coercivePin
                          := 130, no search dimension; rowBound floor 81.646.

SYNTHETIC note: mints are test data for the verifier and the class wall,
not PDE solutions and not external-claim evidence. Run:
python3 -m cell_system.attack_triad
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

from .attack_scalar import chain
from .fixtures import block, build
from .verify import verify_certificate

CEILING = 0.026053694555667146          # closure ceiling (attack_beltrami)
NU = 1.0                                # similarity-normalized viscosity
S_LET = 0.25                            # scaling-leg sink/source strength
AB_DEFECT = 5e-4                        # AB-IMPROVE gate (i): 1/2000
AB_SIZE = 7.692e-3                      # AB-IMPROVE ceiling 1/130
AB_SUP = 1.7065e-2                      # AB-IMPROVE ceiling 5/293
TOL_113266 = math.sqrt(50 / 39)         # 1/sqrt(weight)


def universal_identity() -> dict:
    """Analytic inf K per subfamily: flux is invisible to the budget."""
    cont_sink = 2 * math.sqrt(NU * S_LET)               # min_k (nu k + s/k)
    # TG2D: eigenfunction stream -> flux EXACT gradient -> projected 0;
    # I = 2 x^2 (kappa^2=2), Laplacian arm nu*2*x -> K = 2*nu/sqrt2 = sqrt2*nu
    k_tg2d = 2 * NU / math.sqrt(2) + S_LET / math.sqrt(2)
    # Dorrejee-Soward: kappa^2=3, Laplacian arm 3*nu*x orthogonal to all
    # flux-generated modes -> K = 3*nu/sqrt3 = sqrt3*nu (sink sign adds s/k)
    k_ds = 3 * NU / math.sqrt(3) + S_LET / math.sqrt(3)
    k_lat2pi = NU * 2 * math.pi + S_LET / (2 * math.pi)
    k_lat2pi_source = NU * 2 * math.pi - S_LET / (2 * math.pi)
    return {
        "law": "<W, P[(W.grad)W]> = 0 by skew-adjointness for ALL "
               "divergence-free sigma-periodic L2 families: flux cannot "
               "balance the Laplacian arm in the defect/energy budget",
        "inf_K_continuous_sink": cont_sink,
        "TG2D_kappa_sqrt2": k_tg2d,
        "DorrejeeSoward_kappa_sqrt3": k_ds,
        "lattice_kappa_2pi_sink": k_lat2pi,
        "lattice_kappa_2pi_source": k_lat2pi_source,
        "walls_vs_ceiling": {
            "continuous": cont_sink / CEILING,
            "TG2D": k_tg2d / CEILING,
            "DS": k_ds / CEILING,
            "lattice_2pi": k_lat2pi_source / CEILING,
        },
        "survival_condition": "nu*S_LET < (CEILING/2)^2 = 1.70e-4, i.e. "
                              f"nu <= {(CEILING / 2) ** 2 / S_LET:.3e} at "
                              "s=1/4; nu=1 in similarity variables: "
                              "NO surviving region in L2 x sigma-periodic",
        "unfalsified_residue": "non-L2 published tail (W ~ 1/|y| makes "
                               "||W||^2 = inf on R3): identity inapplicable; "
                               "this is the cell-localization regime owned "
                               "by the ten bridge predicates (AB-IMPROVE "
                               "handoff section 5)",
    }


def skew_adjoint_check(res=8) -> dict:
    """Numerical confirmation on a DGalerkin grid that the triad flux is
    L2-orthogonal to W and lives in DIFFERENT modes (so it can only
    inflate, never cancel, the defect of a single-triad profile)."""
    import cmath
    L = 2 * math.pi
    n = res
    def field_xyz(i, j, k):
        x, y, z = (i / n) * L, (j / n) * L, (k / n) * L
        # Dorrejee-Soward triad, A=1, B=-1, C=0 (div-free: A+B+C=0)
        u = math.sin(x) * math.cos(y) * math.cos(z)
        v = -math.cos(x) * math.sin(y) * math.cos(z)
        w = 0.0
        return x, y, z, (u, v, w)
    # flux (W.grad)W componentwise by analytic derivatives
    def flux(i, j, k):
        x, y, z = (i / n) * L, (j / n) * L, (k / n) * L
        u = math.sin(x) * math.cos(y) * math.cos(z)
        v = -math.cos(x) * math.sin(y) * math.cos(z)
        # (W.grad) u, with w=0
        fx = u * (math.cos(x) * math.cos(y) * math.cos(z)) \
            + v * (-math.sin(x) * math.sin(y) * math.cos(z))
        # (W.grad) v: dv/dx = +sin x sin y cos z, dv/dy = -cos x cos y cos z
        fy = u * (math.sin(x) * math.sin(y) * math.cos(z)) \
            + v * (-math.cos(x) * math.cos(y) * math.cos(z))
        return (fx, fy, 0.0)
    dot = 0.0
    nn = 0.0
    ff = 0.0
    for i in range(n):
        for j in range(n):
            for k in range(n):
                _, _, _, wv = field_xyz(i, j, k)
                fv = flux(i, j, k)
                dot += sum(a * b for a, b in zip(wv, fv))
                nn += sum(a * a for a in wv)
                ff += sum(b * b for b in fv)
    cell = (L / n) ** 3
    # the flux here is UNprojected; gradient parts of it are orthogonal to
    # divergence-free periodic W too, so the projected pairing vanishes:
    return {"grid": n, "l2_pairing_W_flux": dot * cell,
            "norm_W_sq": nn * cell, "norm_flux_sq": ff * cell,
            "note": "pairing ~ machine eps; flux modes (2x-mixtures) are "
                    "grid-orthogonal to the triad span, so projection "
                    "cannot create a cancelling component along W"}


def mint_triad(kind: str = "TG2D", m: int = 1, eps: str = "1e-9",
               quad: str = "1e-12") -> tuple:
    """Mint a best-case class candidate: amplitude calibrated so the
    profile energy sits at the chain nontriviality floor, EVERY declared
    bound at the AB-IMPROVE ceilings (strictest published), then run the
    full verifier. Expected and reported: defect_l2 FAIL at the analytic
    wall factor."""
    cert = build()
    N_ = max(4, 4 * m)
    NS_, NY_ = N_, N_
    n = NS_ * NY_ * NY_ * NY_
    L = 2 * math.pi
    kap2 = 2.0 if kind == "TG2D" else 3.0      # kappa^2 of the ansatz
    kappa = math.sqrt(kap2) * m

    def vals():
        out_w, out_r = [], []
        for i in range(n):
            sa = i // (NY_ ** 3)
            j = (i // (NY_ * NY_)) % NY_
            jj = (i // NY_) % NY_
            k = i % NY_
            x, y, z = j / NY_ * L, jj / NY_ * L, k / NY_ * L
            if kind == "TG2D":
                # psi = A cos(mx) cos(my): u = (-mA sin mx cos my,
                #                              mA cos mx sin my, 0)
                u = -math.sin(m * x) * math.cos(m * y)
                v = math.cos(m * x) * math.sin(m * y)
                wv = (u, v, 0.0)
            else:  # Dorrejee-Soward A=1,B=-1,C=0 (helicity-carrying mix)
                u = math.sin(m * x) * math.cos(m * y) * math.cos(m * z)
                v = -math.cos(m * x) * math.sin(m * y) * math.cos(m * z)
                wv = (u, v, 0.0)
            out_w.append(list(wv))
            # steady sigma: residual = nu*kap2*W (Laplacian arm; flux is
            # a gradient (TG2D: exactly; DS: orthogonal modes) and the
            # declared scaling leg adds S_LET*W)
            coef = NU * kap2 * m * m + S_LET
            out_r.append([coef * a for a in wv])
        return out_w, out_r

    grid, resid = vals()

    def l2c(vecs):
        return math.sqrt(sum(sum(c * c for c in v) for v in vecs) / n)

    wnorm0 = l2c(grid)
    dnorm0 = l2c(resid)

    # SELF-CONSISTENT TIGHTEST CORNER of the full web at the published
    # floors (AB-IMPROVE values, re-derived jointly because the ceilings
    # are mutually dependent): L2=50/3, rowBound=81.646, weight=39/50,
    # gap 1e-3, periodMax=S_bar~0.36 (paper 6897), twist=2, sbf=0.30017.
    L2 = 50 / 3
    row = 81.646
    w = 39 / 50
    tl = (L2 + row) * 0.001                      # transferLoss = 0.0983
    total = (L2 + row) / (1 - tl) * 1.001        # coerciveTotal_ge floor
    sbf = 1 / math.sqrt(4 * math.pi * math.sqrt(w))   # supBoundFactor(39/50)
    sup = 1 / (2 * total * sbf) * 0.999          # small_first ceiling
    pm_tw = 0.36 / 2
    form, mw = 0.01, 1.0                         # formBound, multiplierWeight
    I_floor, act = 1e-3, 0.0
    for _ in range(4):                           # fixed point A <-> act
        c2 = 1 / w + 2 * pm_tw * (form + act / mw + 1 / total)
        size = sup / (2 * math.sqrt(c2)) * 0.999  # small_second start
        # shrink to the small_third corner (the strictly binding one):
        # 4 c2 size^2 + 4 pm/tw size (delta + (2 sbf sup + 2 act/mw) size)
        #   <= sup^2, delta = (1-tl) size / L2
        for _ in range(6):
            delta = (1 - tl) * size / L2
            st = (4 * c2 * size * size
                  + 4 * pm_tw * size * (delta
                                        + (2 * sbf * sup + 2 * act / mw)
                                        * size))
            if st <= sup * sup:
                break
            size *= math.sqrt(sup * sup / st) * 0.999
        delta = (1 - tl) * size / L2 * 0.999
        I_floor = 4 * size * size / w * 1.02      # nontrivial with margin
        A = math.sqrt(I_floor / (kap2 * m * m * wnorm0 ** 2))
        act = A * wnorm0
    grid = [[A * c for c in v] for v in grid]
    resid = [[A * c for c in v] for v in resid]
    dnorm = A * dnorm0
    wnorm = A * wnorm0
    I = kap2 * m * m * wnorm * wnorm

    shp = [NS_, NY_, NY_, NY_]
    cert["grids"]["defect_norm"] = block("vector", resid, pointwise=eps,
                                         quadrature=quad, shape=shp)
    cert["grids"]["profile_grad"] = block(
        "vector", [[kappa * c for c in v] for v in grid],
        pointwise=eps, quadrature=quad, shape=shp)
    cert["grids"]["actuator_sum"] = block("vector", grid, pointwise=eps,
                                          quadrature=quad, shape=shp)
    zero_v = [[0.0, 0.0, 0.0] for _ in grid]
    cert["grids"]["shift_centre_diff"] = block("vector", zero_v, shape=shp)
    cert["grids"]["shift_box_diff"] = block("vector", zero_v, shape=shp)
    for j in cert["adjoint_set"]:
        cert["grids"][f"adjoint_{j}"] = block("vector", resid, pointwise=eps,
                                              quadrature=quad, shape=shp)
        cert["grids"][f"adjoint_quad_{j}"] = block("vector", resid,
                                                   pointwise=eps,
                                                   quadrature=quad,
                                                   shape=shp)
    cert["coercive"] = {"epsSup": "0", "epsGradSup": "0", "ratio": "0",
                        "globalError": "0.1", "cMu0": "1"}

    S = cert["scalars"]
    # corner values (size, delta, sup, total, tl, form) were solved in the
    # fixed-point loop above — declare them, nothing recomputed here.
    S["sizeBound"] = str(size)
    S["defectMax"] = str(delta)
    cert["param_sup"]["defectBound"] = str(delta)
    cert["param_sup"]["defectRowBound"] = "0"
    cert["param_sup"]["targetGapNorm"] = "0"
    S["supBound"] = str(sup)
    S["coerciveTotal"] = str(total)
    S["coerciveL2"] = str(L2)
    S["rowBound"] = str(row)
    S["gapSize"] = "0.001"
    S["actuatorBound"] = repr(wnorm * 1.05)
    S["coercivePin"] = "130"          # D1 standing choice (pin unconstrained)
    S["stiffRadius"] = "0.2"
    S["periodMax"] = "0.36"           # S_bar, paper 6897; L=1 branch
    cert["scalars"]["formBound"] = str(form)
    cert["scalars"]["modelFormBound"] = str(form / 2)
    cert["scalars"]["formShift"] = str(form / 2)
    for b in cert["per_param"]:
        b["period"] = "0.36"
    for j in cert["adjoint_set"]:
        pa = cert["per_adjoint"][str(j)]
        pa["adjointL2"] = repr(dnorm * 1.05)
        pa["adjointDefect"] = repr(dnorm * 1.05)
        pa["adjointQuad"] = repr((NU * kap2 + S_LET / kap2) * dnorm * 1.01)
        pa["adjointOffset"] = "0"
        pa["radius"] = "0.5"
        pa["coordBound"] = "0.5"
        for key in pa["potentialNumbers"]:
            pa["potentialNumbers"][key] = "0.001"
        d = pa.get("defect")
        if d:
            d["fitted_set"] = []
            for key in ("pinError", "pinRound", "pinCoefNorm", "freeValue",
                        "freeDual", "timeDual"):
                d[key] = "0.001"
    cert["adjoint_quad"] = {str(j): {"cubic": False,
                                     "sizeNum": repr(dnorm * 1.05)}
                            for j in cert["adjoint_set"]}
    cert["binding"] = {"claim": f"triad-sweep/CELLATTACK-1213B/{kind}/m{m}"}

    # rank-1 prepruner first (handoff gates i-iii, cheap closed forms)
    pruner = {
        "gate_i_residual": {"defect_vs_5e-4": dnorm / AB_DEFECT,
                            "pass": dnorm < AB_DEFECT},
        "corner": {"sizeBound": size, "defect_delta": delta,
                   "supBound": sup, "coerciveTotal": total,
                   "transferLoss": tl},
        "gate_iii_eps_tolerance": 1.0,   # eps=0 chosen; tolerance = 1 - 1 = 0 used
        "note": "gate (i) is the binding cheap test: class defect at the "
                "self-consistent corner exceeds even the corner delta by "
                "the analytic wall",
    }
    return cert, pruner, {"kind": kind, "m": m, "kappa": kappa * m,
                          "I_cert": I, "defect_cert": dnorm,
                          "corner_delta": delta,
                          "AB_defect_ceiling": AB_DEFECT,
                          "wall_vs_AB": dnorm / AB_DEFECT,
                          "wall_vs_corner": dnorm / delta,
                          "wall_vs_ceiling_K": (dnorm / math.sqrt(I)) / CEILING}


def main(argv=None) -> int:
    ident = universal_identity()
    skew = skew_adjoint_check(res=12)
    out = {"universal_identity": ident, "skew_adjoint_numeric": skew,
           "mints": {}}
    for kind in ("TG2D", "DS"):
        for m in (1, 2, 3):
            cert, pruner, meas = mint_triad(kind, m)
            r = verify_certificate(cert)
            fails = []
            for f in r["fields"]:
                for c in f["clauses"]:
                    if c["status"] in ("FAIL", "ERROR"):
                        fails.append((f["field"], c["name"], c["status"],
                                      c.get("lhs"), c.get("rhs")))
            out["mints"][f"{kind}/m={m}"] = {
                "measured": meas, "pruner": pruner, "verdict": r["verdict"],
                "failing_clauses": fails[:8]}
    Path("/tmp/cell-triad-sweep.json").write_text(
        json.dumps(out, indent=2, sort_keys=True))
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
