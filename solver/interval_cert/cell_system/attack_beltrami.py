"""CELLATTACK-1213 follow-up: Beltrami/Euler-stationary family sweep.

The escape condition named by attack_scalar's Pareto was
advection-Laplacian cancellation: (u.grad)u = grad(p) kills the nonlinear
leg exactly (Beltrami: curl psi = kappa psi). This module measures what
that cancellation buys AGAINST the chain targets, mints the best family
points as awkronos.cell-certificate/v1 candidates, and runs them through
the full verifier.

Surrogate convention (declared; testable; ALL quantities in CERTIFICATE
units — the domain the certificate blocks declare is the unit cell
[0,1) x T^3 with sigma-period 1, matching schema.py grid defaults):

    L[W] = d_sigma W  -  nu*Lap W  +  P[(W.grad)W]  +  c*W

For the sigma-modulated Beltrami family W = a(sigma) psi(y), a = A*sin
(2pi sigma), psi = the ABC-type Beltrami mode of integer index m
(kappa = 2*pi*m, curl psi = kappa psi, Delta psi = -kappa^2 psi, and
P[(psi.grad)psi] = 0 EXACTLY by the Beltrami identity), in certificate
units:

    ||W||^2   = 3 A^2                                (int|psi|^2 = 6, int a^2 = 1/2)
    I         = kappa^2 ||W||^2
    defect^2  = 3 A^2 [ Omega^2 + (nu kappa^2 + c)^2 ],  Omega = 2pi (a' leg)
    => defect = sqrt(I) * sqrt(Omega^2 + (nu kappa^2 + c)^2) / kappa

The advection cancellation removed ONLY the (W.grad)W term; the two
linear legs (diffusion nu kappa^2 W, scaling c W) and the sigma-derivative
leg a'psi cannot cancel it: the sqrt is bounded below by
sqrt(I)*(nu kappa + c/kappa) >= sqrt(I)*sqrt(2 nu c) (AM-GM, attained at
kappa* = sqrt(c/nu) — BELOW the lattice floor kappa >= 2pi for any c,nu
of O(1)), and on the lattice the fundamental mode m=1 gives the wall.

c = 1/2 is reported as the FAVOURABLE end (their adjointTransport carries
a -zeta leg, i.e. c >= 1 in sigma-units; a wall proved at c = 1/2 holds
a fortiori at c = 1). The moving-frame/y.grad leg is what the published
cell system's axialRot/frame data absorbs on cells; this sweep declares
it as absorbed (surrogate leg, NOT a proof their cell system equals it).

SYNTHETIC note: candidates minted here are Beltrami-mode data minted to
test the verifier and this class's wall; they are not PDE solutions, not
blow-up witnesses, and not external-claim evidence. Band-limiting law:
at grid 4x4x4x4 the sigma-period-1, space-index-1 integrands
(quadratic, per-direction Fourier degree <= 2) are EXACTLY integrated by
the declared rectangle rule, so the quadrature envelopes below are
double-rounding-only; m >= 2 aliases at N=4 and is reported as indicative
with enlarged envelopes. Run: python3 -m cell_system.attack_beltrami
"""
from __future__ import annotations

import json
import math
import sys
from fractions import Fraction
from pathlib import Path

from .attack_scalar import chain
from .fixtures import block, build
from .verify import verify_certificate

I_TARGET = 9.988e-3               # chain nontriviality floor (certificate units)
DEFECT_BUDGET = 2.648e-3          # chain size-clause budget (attack_scalar)
C_SCALING = 0.5                   # favourable-end scaling coefficient
NU = 1.0                          # normalization of the attacked problem
OMEGA = 2 * math.pi               # sigma-frequency of a = A sin(2pi sigma)


def family_wall(m: int, c: float = C_SCALING, nu: float = NU) -> dict:
    """Closed-form defect floor of the sigma-modulated Beltrami class at
    the chain energy target, certificate units, lattice index m >= 1."""
    kappa = 2 * math.pi * m
    # grid-exact unit torus: int|psi|^2 = 3, int a^2 = 1/2
    A = math.sqrt(I_TARGET / (1.5 * kappa * kappa))
    defect = math.sqrt(I_TARGET) * math.sqrt(
        OMEGA ** 2 + (nu * kappa ** 2 + c) ** 2) / kappa
    return {"mode": m, "kappa": kappa, "A_at_target": A,
            "defect_floor": defect,
            "diffusion_arm": nu * kappa * math.sqrt(I_TARGET),
            "scaling_arm": c * math.sqrt(I_TARGET) / kappa,
            "sigma_arm": OMEGA * math.sqrt(I_TARGET) / kappa,
            "wall_factor": defect / DEFECT_BUDGET}


def selfconsistent_barrier(c: float = C_SCALING, nu: float = NU) -> dict:
    """Scale-free class exclusion (the sweep's real theorem-shape,
    SURROGATE-scoped): substitute the two coupling chains into each other.

    Chain A (class geometry): every sigma-modulated Beltrami point has
        defect >= sqrt(I) * K(kappa),  K = sqrt(Omega^2+(nu k^2+c)^2)/kappa
    Chain B (verifier web, attack_scalar): size >= L2*defect/(1-tl)
    (size clause), nontrivial: I >= 4 size^2 / w, and L2 >= 1/kappa_p =
    16.6667 (coerciveL2 at zero eps). Combined and cancelled:
        closure requires  K <= sqrt(w) * (1-tl) / (2 * L2_min)
    independent of size/defect/budget choices. K's own minimum over ALL
    kappa > 0 (continuous) is compared against that ceiling: the gap is a
    SCALE-FREE wall — no re-tuning of any scalar of the certificate lets
    a class member through."""
    L2_min = 1.0 / 0.06                      # 1/coercivity at eps=0
    w_f = 39 / 50
    tl = L2_min * 0.001
    ceiling = math.sqrt(w_f) * (1 - tl) / (2 * L2_min)
    # K(kappa) = sqrt(Omega^2 + (nu k^2 + c)^2)/kappa, minimize numerically
    best = min(((math.sqrt(OMEGA ** 2 + (nu * k * k + c) ** 2) / k, k)
                for k in [i / 100 for i in range(1, 3000)]))
    # localization limit: large-period rescaling u_per = L u(L^2 t, L x)
    # drives the sigma-derivative leg OMEGA -> OMEGA/L^2 -> 0 while
    # kappa -> kappa/L; K's floor without the a' leg is
    # inf_kappa (nu kappa^2 + c)/kappa = 2 sqrt(nu c) = sqrt(2) at
    # c = 1/2 — still 54x the ceiling, so the exclusion survives the
    # large-period endpoint route as well.
    k_min_no_sigma = 2 * math.sqrt(nu * c)
    return {"closure_ceiling_K": ceiling,
            "class_min_K": best[0], "kappa_at_min": best[1],
            "localization_limit_K": k_min_no_sigma,
            "localization_margin": k_min_no_sigma / ceiling,
            "lattice_K_m1": math.sqrt(OMEGA ** 2 + (NU * (2 * math.pi) ** 2
                                                   + C_SCALING) ** 2)
            / (2 * math.pi),
            "scale_free_margin": best[0] / ceiling,
            "statement": "no member of the sigma-modulated Beltrami class "
                         "on the declared surrogate can satisfy the "
                         "certificate web at the published pins, at ANY "
                         "choice of the certificate's own bounds"}


def sweep() -> dict:
    rows = [family_wall(m) for m in (1, 2, 3)]
    best = min(rows, key=lambda r: r["defect_floor"])
    lam_star = math.sqrt(C_SCALING / NU)
    amgm = math.sqrt(I_TARGET) * math.sqrt(2 * NU * C_SCALING)
    return {
        "family": "sigma_modulated_beltrami_certificates_units",
        "targets": {"I_min": I_TARGET, "defect_budget": DEFECT_BUDGET,
                    "c": C_SCALING, "nu": NU},
        "continuous_amgm_floor_unreachable": {
            "kappa_star": lam_star,
            "defect_at_floor": amgm,
            "wall": amgm / DEFECT_BUDGET,
            "note": "kappa* < lattice floor 2pi: the AM-GM optimum is not "
                    "on the lattice; even there the wall is > 37x",
        },
        "rows": rows,
        "best": best,
    }


def mint_candidate(m: int = 1, c: float = C_SCALING, nu: float = NU,
                   eps: str = "1e-9", quad: str = "1e-12") -> tuple:
    """Mint the best-conditioned class certificate in OUR wire format at
    lattice index m: amplitudes calibrated so I sits 2% ABOVE the chain
    nontriviality floor (the class's most favourable energy placement),
    every declared bound at its chain optimum; envelopes cover double
    rounding only (band-limited exactness, docstring). The verifier then
    reads the class wall on the DECIDABLE clauses alone."""
    cert = build()
    # band-limited exactness: integrand frequencies are <= 2m per spatial
    # direction, so the rectangle rule needs N > 2m; N = max(4, 4m) keeps
    # every m <= 3 grid-exact (aliasing would falsify the quadrature=1e-12
    # envelope — measured: at m=2, N=4 samples sin(4 pi y) at its zeros).
    N_ = max(4, 4 * m)
    NS_, NY_ = N_, N_
    n = NS_ * NY_ * NY_ * NY_
    kappa = 2 * math.pi * m

    def psi(x, y, z):
        return (math.sin(kappa * y) + math.cos(kappa * z),
                math.sin(kappa * z) + math.cos(kappa * x),
                math.sin(kappa * x) + math.cos(kappa * y))

    w = family_wall(m, c, nu)
    A = w["A_at_target"] * 1.01          # +1% amplitude => I +2%

    grid, resid = [], []
    for i in range(n):
        sa = i // (NY_ ** 3)
        j = (i // (NY_ * NY_)) % NY_
        jj = (i // NY_) % NY_
        k = i % NY_
        s = sa / NS_
        x, y, z = j / NY_, jj / NY_, k / NY_
        a = A * math.sin(2 * math.pi * s)
        ap = A * 2 * math.pi * math.cos(2 * math.pi * s)
        v = psi(x, y, z)
        grid.append([a * v[0], a * v[1], a * v[2]])
        coef = ap + (nu * kappa * kappa + c) * a
        resid.append([coef * v[0], coef * v[1], coef * v[2]])

    def l2c(vals):                       # certificate-unit rectangle integral
        return math.sqrt(sum(sum(cc * cc for cc in vv) for vv in vals) / n)

    wnorm, dnorm = l2c(grid), l2c(resid)
    I = kappa * kappa * wnorm * wnorm

    shp = [NS_, NY_, NY_, NY_]
    cert["grids"]["defect_norm"] = block(
        "vector", resid, pointwise=eps, quadrature=quad, shape=shp)
    cert["grids"]["actuator_sum"] = block(
        "vector", grid, pointwise=eps, quadrature=quad, shape=shp)
    cert["grids"]["profile_grad"] = block(
        "vector", [[kappa * v for v in g] for g in grid],
        pointwise=eps, quadrature=quad, shape=shp)
    zero_v = [[0.0, 0.0, 0.0] for _ in grid]
    cert["grids"]["shift_centre_diff"] = block("vector", zero_v, shape=shp)
    cert["grids"]["shift_box_diff"] = block("vector", zero_v, shape=shp)
    for j in cert["adjoint_set"]:
        cert["grids"][f"adjoint_{j}"] = block(
            "vector", resid, pointwise=eps, quadrature=quad, shape=shp)
        cert["grids"][f"adjoint_quad_{j}"] = block(
            "vector", resid, pointwise=eps, quadrature=quad, shape=shp)
    cert["coercive"] = {"epsSup": "0", "epsGradSup": "0", "ratio": "0",
                        "globalError": "0.1", "cMu0": "1"}

    ch = chain({})
    size_ub = float(ch["sizeBound_max_small_second"])
    tl = 16.6667 * 0.001
    ct = 16.6667 / (1 - tl) * 1.001
    sbf = float(ch["supBound_factor_weight"])
    S = cert["scalars"]
    S["sizeBound"] = str(size_ub)
    S["defectMax"] = "2.601e-3"          # chain budget x (1-tl) x 0.999
    cert["param_sup"]["defectBound"] = S["defectMax"]
    cert["param_sup"]["defectRowBound"] = "0"
    cert["param_sup"]["targetGapNorm"] = "0"
    S["supBound"] = str(1 / (2 * ct * sbf) * 0.999)
    S["coerciveTotal"] = str(ct)
    S["coerciveL2"] = "16.6667"
    S["rowBound"] = "0"
    S["gapSize"] = "0.001"
    S["actuatorBound"] = repr(wnorm * 1.05)
    S["multiplierWeight"] = "1"
    S["periodMax"] = "1"
    S["formBound"] = "0.01"
    S["modelFormBound"] = "0.005"
    S["formShift"] = "0.005"
    S["stiffRadius"] = "0.001"
    for j in cert["adjoint_set"]:
        pa = cert["per_adjoint"][str(j)]
        pa["adjointL2"] = repr(dnorm * 1.05)
        pa["adjointDefect"] = repr(dnorm * 1.05)
        pa["adjointQuad"] = repr(0.35 * dnorm * 1.05 * 1.01)
        pa["adjointOffset"] = "0"
        pa["radius"] = "0.5"
        pa["coordBound"] = "0.5"
        if "defect" in pa:
            d = pa["defect"]
            for key in ("pinError", "pinRound", "pinCoefNorm", "freeValue",
                        "freeDual"):
                d[key] = "0.001"
            d["timeDual"] = "0.001"
            d["fitted_set"] = []
            for key in pa["potentialNumbers"]:
                pa["potentialNumbers"][key] = "0.001"
    cert["adjoint_quad"] = {str(j): {"cubic": False,
                                     "sizeNum": repr(dnorm * 1.05)}
                            for j in cert["adjoint_set"]}
    cert["binding"] = {"claim": f"beltrami-sweep/CELLATTACK-1213/m{m}"}
    return cert, {"mode": m, "kappa": kappa, "I_cert": I,
                  "defect_cert": dnorm, "wnorm": wnorm,
                  "defect_budget": 2.601e-3,
                  "wall_factor_cert": dnorm / 2.601e-3,
                  "wall_factor_closed_form": w["wall_factor"]}


def main(argv: list[str]) -> int:
    sw = sweep()
    sw["selfconsistent_barrier"] = selfconsistent_barrier()
    print(json.dumps({"sweep": sw}, indent=2, sort_keys=True))
    out = {}
    for m in (1, 2, 3):
        cert, meas = mint_candidate(m=m)
        r = verify_certificate(cert)
        fails = []
        for f in r["fields"]:
            for cl in f["clauses"]:
                if cl["status"] in ("FAIL", "ERROR"):
                    fails.append((f["field"], cl["name"], cl["status"],
                                  cl.get("lhs"), cl.get("rhs")))
        adverse = {f["index"]: (f["field"], f["status"]) for f in r["fields"]
                   if f["status"] in ("FAIL", "WIDE", "ERROR")}
        out[f"mode={m}"] = {"measured": meas, "verdict": r["verdict"],
                            "adverse_fields": adverse,
                            "failing_clauses": fails[:14]}
        print(json.dumps({f"mode={m}": {
            "measured": meas, "verdict": r["verdict"],
            "adverse": adverse,
            "defect_l2": [c for c in fails if c[1] == "defect_l2"]}},
            indent=2, sort_keys=True))
    Path("/tmp/cell-beltrami-sweep.json").write_text(
        json.dumps({"sweep": sw, "mints": out}, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
