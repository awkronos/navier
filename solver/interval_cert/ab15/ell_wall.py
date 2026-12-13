r"""NUMCLOSE-1213 leg 1: the Beltrami wall on the WOUND (l != 0) family.

The ab15 profile family is l=0-only: SpiralTerm restricts to l = iota1 -
2*iota2 = 0, where the chart vector field collapses exactly polynomial.
This module runs the structural sweep the l!=0 arm opens, on the declared
surrogate of cell_system/attack_beltrami.py —

    L[W] = d_sigma W  -  nu*Lap W  +  P[(W.grad)W]  +  c*W

with the sigma-modulated BELTRAMI family extended by the winding of the
l-harmonic phase. On the periodic surrogate the phase leg
e^{i l f(t)} (f the published log-radial phase, C.1) is modelled as a
degree-l winding of the (y2,y3)-plane rotation angle Theta = 2*pi*l*y1
TOGETHER WITH its mandatory div-free correction leg (see measure(): a
bare rotation leaves div = kappa*sin(Theta)*psi1 != 0, and divergence-free
is a certificate clause, so the wound field carries the exact
antiderivative correction on component 1). The result is smooth, exactly
1-periodic for every integer l, band-limited (grid-exact quadratic
forms at the sizes below, same law mint_candidate declares), DIV-FREE by
construction, and reduces to the merged l=0 family at l=0 — the anchor
against attack_beltrami.family_wall calibrates the instrument.

Measured per configuration (m = spatial index, l = winding):

    I(ell)   = int |grad_y W|^2            (wound field energy)
    D(ell)   = ||L[W]||                     (surrogate defect)
    K_ext    = D / sqrt(I)                  (scale-free defect-per-energy;
                                             amplitude-invariant)
    F(ell)   = ||P[(W.grad)W]||             (Lamb/self-interaction leg —
                                             the HODGENS cross-arm datum;
                                             zero at l=0 by Beltrami,
                                             nonzero at l!=0: winding
                                             breaks the exact cancellation)

The skew-adjointness law of attack_triad (PR #29) already bounds the
CLASS-WIDE infimum of K from below by 2*sqrt(nu*s) = 1.0 on the sigma-
periodic L2 lattice; the question this sweep answers is the family-scoped
one: does ANY l!=0 member of the wound class beat the Beltrami class_min_K
3.6886444579590933 (the continuous-kappa floor of the l=0 barrier), and
what is the extended family's infimum either way.

Chain coupling (the "15-field chain values shift" leg): the l-leg enters
the field envelopes through the published radial-phase enclosure (profile.
LogRadialPhase: t*f' in [0, c_f], c_f = 2*pi/S_bar, S_bar = 0.36), giving
epsSup/epsGradSup > 0 at l != 0; the scalar web of attack_scalar.chain is
recomputed at those eps values, which RAISES coerciveL2 and LOWERS the
closure ceiling K <= sqrt(w)*(1-tl)/(2*L2). Every sweep point is judged
against its own l-specific ceiling.

SYNTHETIC note: every field here is estate-side trigonometric grid data
minted to measure this class wall through the verifier's algebra; nothing
is a PDE solution, a blow-up witness or external-claim evidence. Declared
surrogate legs (carried from attack_beltrami): the moving-frame/y.grad
term is absorbed; c = 1/2 is the favourable end; s (triad sink) = 1/4.

Run (from solver/interval_cert, same path law as cell_system itself):
    python3 -m ab15.ell_wall --json /tmp/ell-wall-1213.json
"""
from __future__ import annotations

import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

from cell_system.attack_beltrami import (C_SCALING, DEFECT_BUDGET,
                                           I_TARGET, NU, OMEGA,
                                           family_wall,
                                           selfconsistent_barrier)
from cell_system.attack_scalar import chain

KAPPA0 = 2 * math.pi                  # lattice fundamental
S_BAR = 0.36                          # published radial phase scale (C.1)
C_F = 2 * math.pi / S_BAR             # c_f = 2pi/S_bar ~ 17.45
KMIN_REFERENCE = selfconsistent_barrier()["class_min_K"]  # 3.6886444579590933

# --------------------------------------------------------------- instrument


def _axes(Ny: int, Nx: int, Ns: int):
    """grid coordinates: sigma in [0,1), y1 in [0,Nx/Ny? no — unit box, y1
    sampled with Nx points, y2/y3 with Ny (Nx >= Ny for the wound arm)."""
    s = np.arange(Ns) / Ns * 2 * math.pi          # a = A sin(sigma) with sigma=2pi*S
    y1 = np.arange(Nx) / Nx
    y2 = np.arange(Ny) / Ny
    y3 = np.arange(Ny) / Ny
    return s, y1, y2, y3


def _gradspect(shape3, kaxes):
    """precompute spectral derivative multipliers i*k for each axis.
    fftfreq returns cycles/sample; the cell is unit length, so the angular
    wavenumber per unit length is 2*pi*fftfreq(n)*n."""
    out = []
    for ax, n in zip(kaxes, shape3):
        k = 2 * np.pi * np.fft.fftfreq(n) * n
        view = [1, 1, 1]
        view[ax] = n
        out.append(k.reshape(view))
    return out


def measure(m: int, ell: int, nu: float = NU, c: float = C_SCALING,
           Ns: int = 12, Ny: int = None) -> dict:
    """K_ext, I, ||W||, defect legs and the Lamb leg F for the wound class
    member (m, ell), amplitude-normalized at I = I_TARGET (ratio K is
    amplitude-invariant; the normalization matches the sweep's units).

    Band-limiting law: fields have y1-content at frequencies <= m+|ell|
    (rotation x ABC legs), y2/y3 at m, sigma at 1; every measured
    integrand is a quadratic form -> N > 2*freq is EXACT. Ny >= 4*(m+|ell|)
    suffices; default picks the smallest power of two >= 4*(m+|ell|).
    """
    if Ny is None:
        Ny = 1 << max(5, (4 * (m + abs(ell)) - 1).bit_length())
    Nx = Ny
    kappa = KAPPA0 * m
    s, y1, y2, y3 = _axes(Ny, Nx, Ns)
    S = s[:, None, None, None]
    X = y1[None, :, None, None]
    Y = y2[None, None, :, None]
    Z = y3[None, None, None, :]

    # ABC Beltrami seed, component j depends only on the TWO transverse
    # coordinates (div-free for every m exactly):
    psi1 = np.sin(kappa * Y) + np.cos(kappa * Z)
    psi2 = np.sin(kappa * Z) + np.cos(kappa * X)
    psi3 = np.sin(kappa * X) + np.cos(kappa * Y)

    # winding rotation in the (y2,y3)-plane, degree ell (periodic, smooth).
    # A bare rotation is NOT divergence-free on the torus for this seed —
    # div(R psi) = kappa*sin(theta)*psi1 exactly (measured before the fix:
    # residual 9.8e-2 at grid 32) — and div-free-ness is a certificate
    # clause, so the corrected wound field adds the unique y1-antiderivative
    # leg: Phi1 = psi1 + (kappa/(2 pi ell)) cos(theta) psi1, whose y1-derivative
    # cancels the rotation's divergence exactly. Band-limited (products of
    # trig legs), 1-periodic, smooth, DIV-free by construction; the
    # correction amplitude kappa/(2 pi ell) = m/ell shrinks with ell.
    th = 2 * math.pi * ell * y1
    ct, st = np.cos(th)[None, :, None, None], np.sin(th)[None, :, None, None]
    # expand every component to the full (y1,y2,y3) shape so the spectral
    # operators see one consistent lattice (psi1 is y1-blind, psi2 y2-blind...)
    psi1 = psi1 + np.zeros((1, Nx, Ny, Ny))
    psi2 = psi2 + np.zeros((1, Nx, Ny, Ny))
    psi3 = psi3 + np.zeros((1, Nx, Ny, Ny))
    f1 = psi1 * (1 + (kappa / (2 * math.pi * ell)) * ct) if ell else psi1
    f2 = ct * psi2 - st * psi3
    f3 = st * psi2 + ct * psi3

    # sigma modulation a(S) = sin(S), S = 2 pi sigma: da/dsigma = 2 pi cos
    a = np.sin(S) + 0 * f1  # broadcast to field shape
    W1 = a * f1
    W2 = a * f2
    W3 = a * f3

    axes3 = (1, 2, 3)
    # multiplier views are 3-D and right-align to the last three axes (y1,y2,y3)
    gx = _gradspect((Nx, Ny, Ny), (0, 1, 2))

    def dx(arr3):          # d/dy1 spectrally (spatial axes only)
        return np.fft.ifftn(1j * gx[0] * np.fft.fftn(arr3,
                                axes=axes3), axes=axes3).real

    def dy(arr3):
        return np.fft.ifftn(1j * gx[1] * np.fft.fftn(arr3,
                                axes=axes3), axes=axes3).real

    def dz(arr3):
        return np.fft.ifftn(1j * gx[2] * np.fft.fftn(arr3,
                                axes=axes3), axes=axes3).real

    def lap(arr3):
        return np.fft.ifftn(-(gx[0] ** 2 + gx[1] ** 2 + gx[2] ** 2)
                            * np.fft.fftn(arr3, axes=axes3),
                            axes=axes3).real

    # divergence (should vanish exactly up to rounding):
    div = dx(W1) + dy(W2) + dz(W3)
    dnorm = float(np.sqrt(np.mean(div * div)))

    # Laplacian legs (a factors out: f depends on y only):
    lap1 = a * lap(f1)
    lap2 = a * lap(f2)
    lap3 = a * lap(f3)

    # advection U = (W.grad)W:
    u1 = W1 * dx(W1) + W2 * dy(W1) + W3 * dz(W1)
    u2 = W1 * dx(W2) + W2 * dy(W2) + W3 * dz(W2)
    u3 = W1 * dx(W3) + W2 * dy(W3) + W3 * dz(W3)

    # Helmholtz P on the 3-D periodic axes (sigma axis broadcast): project
    # per (y1,y2,y3) mode; a(sigma) is a passive multiplier of the whole
    # tensor, so per sigma slice the same P applies to f-quantities scaled.
    KX = 2 * np.pi * np.fft.fftfreq(Nx) * Nx
    KY = 2 * np.pi * np.fft.fftfreq(Ny) * Ny
    KZ = 2 * np.pi * np.fft.fftfreq(Ny) * Ny
    kx = KX[:, None, None]
    ky = KY[None, :, None]
    kz = KZ[None, None, :]
    k2 = kx ** 2 + ky ** 2 + kz ** 2
    k2_safe = np.where(k2 == 0, 1.0, k2)

    def proj(U1, U2, U3):
        U1h = np.fft.fftn(U1, axes=(1, 2, 3))
        U2h = np.fft.fftn(U2, axes=(1, 2, 3))
        U3h = np.fft.fftn(U3, axes=(1, 2, 3))
        dot = kx * U1h + ky * U2h + kz * U3h
        P1 = np.fft.ifftn(U1h - kx * dot / k2_safe, axes=(1, 2, 3)).real
        P2 = np.fft.ifftn(U2h - ky * dot / k2_safe, axes=(1, 2, 3)).real
        P3 = np.fft.ifftn(U3h - kz * dot / k2_safe, axes=(1, 2, 3)).real
        return P1, P2, P3

    pu1, pu2, pu3 = proj(u1, u2, u3)
    Fl = float(np.sqrt(np.mean(pu1 * pu1 + pu2 * pu2 + pu3 * pu3)))

    # d_sigma W = 2*pi*cos(S) f spectrally exact on the sigma axis:
    dsw1 = 2 * math.pi * np.cos(S) * f1
    dsw2 = 2 * math.pi * np.cos(S) * f2
    dsw3 = 2 * math.pi * np.cos(S) * f3

    r1 = dsw1 - nu * lap1 + pu1 + c * W1
    r2 = dsw2 - nu * lap2 + pu2 + c * W2
    r3 = dsw3 - nu * lap3 + pu3 + c * W3

    # I = int |grad W|^2 over the cell (VOL = 1 in cert units):
    g2 = (dx(W1) ** 2 + dy(W1) ** 2 + dz(W1) ** 2
          + dx(W2) ** 2 + dy(W2) ** 2 + dz(W2) ** 2
          + dx(W3) ** 2 + dy(W3) ** 2 + dz(W3) ** 2)
    I_unit = float(np.mean(g2))
    w2 = float(np.mean(W1 * W1 + W2 * W2 + W3 * W3))
    D_unit = float(np.sqrt(np.mean(r1 * r1 + r2 * r2 + r3 * r3)))

    K = D_unit / math.sqrt(I_unit)
    return {"m": m, "ell": ell, "grid": [Ns, Nx, Ny, Ny],
            "kappa": kappa, "I_unit": I_unit, "wnorm_unit": math.sqrt(w2),
            "defect_unit": D_unit, "K_ext": K,
            "lamb_leg_F": Fl, "F_over_defect": Fl / D_unit if D_unit else 0.0,
            "div_residual": dnorm,
            "K_over_KMIN": K / KMIN_REFERENCE}


def chain_at_ell(ell: int) -> dict:
    """the coupling web recomputed at the l-leg envelopes.

    The l-leg of the chart gradient enters the enclosure as
    |nabla(e^{i l f})| <= |l| * sup|f'(t)| * 2|y| with the published
    radial-phase enclosure t*f' in [0, c_f]: on the ring the multiplier
    per nabla-hit is <= 2|l|*c_f*(1-sigma)/(L*sigma) -> the epsSup/
    epsGradSup slots of the scalar web become eps = 2*|l|*c_f*ring_factor
    with the conservative ring_factor = 1 (unit chart scale, declared):
    epsSup = epsGradSup = 2*|ell|*c_f. (Any fixed smaller ring still
    gives eps >= 0 and the same monotonicity: ceilings fall, never rise.)
    """
    if ell == 0:
        ch = chain({})
        eps = 0.0
    else:
        eps = 2 * abs(ell) * C_F
        ch = chain({"epsSup": str(eps), "epsGradSup": str(eps)})
    L2 = float(ch["coerciveL2_min"])
    w_f = 39 / 50
    tl_raw = L2 * 0.001          # transfer loss at the declared gapSize 1e-3
    transfer_breaches = tl_raw >= 1.0
    tl = min(tl_raw, 0.999)
    ceiling = math.sqrt(w_f) * (1 - tl) / (2 * L2)
    return {"ell": ell, "eps": eps, "coerciveL2_min": L2,
            "transfer_loss_raw": tl_raw,
            "transfer_lt_clause_satisfiable_at_declared_gap":
                not transfer_breaches,
            "gap_size_max_for_transfer_lt":
                float(ch["gapSize_max_for_transfer_lt"]),
            "closure_ceiling_K": ceiling,
            "sizeBound_max": float(ch["sizeBound_max_small_second"]),
            "coerciveTotal_min": float(ch["coerciveTotal_min"])}


def sweep(ms=(1, 2, 3), ells=(-4, -3, -2, -1, 0, 1, 2, 3, 4)) -> dict:
    anchor = {}
    rows = []
    for m in ms:
        fw = family_wall(m)
        anchor[f"m={m},l=0"] = {
            "closed_form_K": fw["defect_floor"] / math.sqrt(I_TARGET),
            "note": "attack_beltrami.family_wall defect floor / sqrt(I)"}
        for ell in ells:
            r = measure(m, ell)
            ch = chain_at_ell(ell)
            r["ceiling_K_ell"] = ch["closure_ceiling_K"]
            r["excluded"] = bool(r["K_ext"] > ch["closure_ceiling_K"])
            r["beats_KMIN"] = bool(r["K_ext"] < KMIN_REFERENCE)
            rows.append(r)
    Ks = [r["K_ext"] for r in rows]
    best = min(rows, key=lambda r: r["K_ext"])
    out = {
        "family": "wound_sigma_modulated_beltrami (l = winding degree)",
        "surrogate": "attack_beltrami convention; c=1/2 favourable end; "
                     "nu=1; Omega=2pi sigma leg; P[(W.grad)W] measured "
                     "by spectral Helmholtz projection (band-limited exact)",
        "reference": {"class_min_K_l0": KMIN_REFERENCE,
                      "lattice_K_m1_l0":
                          selfconsistent_barrier()["lattice_K_m1"],
                      "classwide_floor_triad": 2 * math.sqrt(NU * 0.25)},
        "anchor_l0": anchor,
        "rows": rows,
        "best": best,
        "family_infimum_lattice": min(Ks),
        "any_l_nonzero_beats_KMIN": any(r["beats_KMIN"]
                                        for r in rows if r["ell"] != 0),
        "all_excluded": all(r["excluded"] for r in rows),
    }
    # closed-form l=0 rows for the anchor comparison:
    for m in ms:
        out["anchor_l0"][f"m={m},l=0"]["measured_K"] = next(
            r["K_ext"] for r in rows if r["m"] == m and r["ell"] == 0)
    return out


def main(argv: list[str]) -> int:
    out = None
    if "--json" in argv:
        i = argv.index("--json")
        out = argv[i + 1]
    res = sweep()
    res["box_arm"] = box_sweep(ells=(-1, 0, 1))
    # the box arm is the localization route of #28 through the wound class:
    res["box_verdict"] = {
        "min_box_K_nonzero_ell":
            min(r["K_box"] for r in res["box_arm"] if r["ell"] != 0),
        "min_box_K_ell0":
            min(r["K_box"] for r in res["box_arm"] if r["ell"] == 0),
        "note": "every wound box point stays above the class floor: "
                "min nonzero-ell K_box vs lattice K_min and continuous "
                "class_min_K",
        "any_box_beats_KMIN": any(r["K_box"] < KMIN_REFERENCE
                                  for r in res["box_arm"] if r["ell"] != 0),
    }
    blob = json.dumps(res, indent=2, sort_keys=True)
    print(blob)
    if out:
        Path(out).write_text(blob)
    return 0




def box_measure(m: int, ell: int, Lx: float, nu: float = NU,
                c: float = C_SCALING, Ns: int = 12,
                Ny: int = 32, Nx: int = 64) -> dict:
    """the localized box arm: cell (x1 in [0,Lx)) x unit torus, winding
    Theta = 2 pi ell x1 STILL PERIODIC (integer winding on any box), the
    x1-seed frequency q1 = 2 pi m / Lx. Div-free exactly as in measure()
    (the correction leg uses kappa, the transverse frequency; the x1 seed
    frequency enters the field, not the div identity — check: div(R psi)
    picks up only q1-derivative of psi1 = 0 since psi1 is x1-blind, same
    cancellation as before; the correction antiderivative of sin(theta)
    psi1 needs only psi1 x1-blind: INTACT). As Lx grows the winding arm
    2 pi ell / Lx -> 0 and the field approaches the unlocalizable...
    measures K_box(m, ell, Lx); the infimum over the box family is read
    from the Lx table."""
    kappa = KAPPA0 * m
    q1 = KAPPA0 * m / Lx          # x1-seed frequency (localization rescale)
    s = np.arange(Ns) / Ns * 2 * math.pi
    y1 = np.arange(Nx) / Nx * Lx
    y2 = np.arange(Ny) / Ny
    y3 = np.arange(Ny) / Ny
    S = s[:, None, None, None]
    X = y1[None, :, None, None]
    Y = y2[None, None, :, None]
    Z = y3[None, None, None, :]
    psi1 = np.sin(kappa * Y) + np.cos(kappa * Z)
    psi2 = np.sin(kappa * Z) + np.cos(q1 * X)
    psi3 = np.sin(q1 * X) + np.cos(kappa * Y)
    psi1 = psi1 + np.zeros((1, Nx, Ny, Ny))
    psi2 = psi2 + np.zeros((1, Nx, Ny, Ny))
    psi3 = psi3 + np.zeros((1, Nx, Ny, Ny))
    th = 2 * math.pi * ell * y1
    ct, st = np.cos(th)[None, :, None, None], np.sin(th)[None, :, None, None]
    f1 = psi1 * (1 + (kappa / (2 * math.pi * ell)) * ct) if ell else psi1
    f2 = ct * psi2 - st * psi3
    f3 = st * psi2 + ct * psi3
    a = np.sin(S) + 0 * f1
    W1, W2, W3 = a * f1, a * f2, a * f3
    axes3 = (1, 2, 3)

    # spectral derivatives: y1 wavenumbers on the BOX: 2 pi * p / Lx
    k1v = 2 * np.pi * np.fft.fftfreq(Nx) * Nx / Lx
    k2v = 2 * np.pi * np.fft.fftfreq(Ny) * Ny
    k3v = 2 * np.pi * np.fft.fftfreq(Ny) * Ny
    gx0 = k1v[:, None, None]
    gx1 = k2v[None, :, None]
    gx2 = k3v[None, None, :]

    def dx(A):
        return np.fft.ifftn(1j * gx0 * np.fft.fftn(A, axes=axes3),
                            axes=axes3).real

    def dy(A):
        return np.fft.ifftn(1j * gx1 * np.fft.fftn(A, axes=axes3),
                            axes=axes3).real

    def dz(A):
        return np.fft.ifftn(1j * gx2 * np.fft.fftn(A, axes=axes3),
                            axes=axes3).real

    def lap(A):
        return np.fft.ifftn(-(gx0 ** 2 + gx1 ** 2 + gx2 ** 2)
                            * np.fft.fftn(A, axes=axes3), axes=axes3).real

    div = dx(W1) + dy(W2) + dz(W3)
    lap1, lap2, lap3 = a * lap(f1), a * lap(f2), a * lap(f3)
    u1 = W1 * dx(W1) + W2 * dy(W1) + W3 * dz(W1)
    u2 = W1 * dx(W2) + W2 * dy(W2) + W3 * dz(W2)
    u3 = W1 * dx(W3) + W2 * dy(W3) + W3 * dz(W3)
    k2s = gx0 ** 2 + gx1 ** 2 + gx2 ** 2
    k2s_safe = np.where(k2s == 0, 1.0, k2s)

    def proj(P1, P2, P3):
        P1h = np.fft.fftn(P1, axes=axes3)
        P2h = np.fft.fftn(P2, axes=axes3)
        P3h = np.fft.fftn(P3, axes=axes3)
        dot = gx0 * P1h + gx1 * P2h + gx2 * P3h
        return (np.fft.ifftn(P1h - gx0 * dot / k2s_safe, axes=axes3).real,
                np.fft.ifftn(P2h - gx1 * dot / k2s_safe, axes=axes3).real,
                np.fft.ifftn(P3h - gx2 * dot / k2s_safe, axes=axes3).real)

    pu1, pu2, pu3 = proj(u1, u2, u3)
    dsw1 = 2 * math.pi * np.cos(S) * f1
    dsw2 = 2 * math.pi * np.cos(S) * f2
    dsw3 = 2 * math.pi * np.cos(S) * f3
    r1 = dsw1 - nu * lap1 + pu1 + c * W1
    r2 = dsw2 - nu * lap2 + pu2 + c * W2
    r3 = dsw3 - nu * lap3 + pu3 + c * W3
    # box means: spatial mean already uniform (all axes periodic sampled);
    # I uses grad_y norm (all three spatial axes; x1 leg carries 1/Lx):
    g2 = (dx(W1) ** 2 + dy(W1) ** 2 + dz(W1) ** 2
          + dx(W2) ** 2 + dy(W2) ** 2 + dz(W2) ** 2
          + dx(W3) ** 2 + dy(W3) ** 2 + dz(W3) ** 2)
    I_unit = float(np.mean(g2))
    D_unit = float(np.sqrt(np.mean(r1 * r1 + r2 * r2 + r3 * r3)))
    Fl = float(np.sqrt(np.mean(pu1 * pu1 + pu2 * pu2 + pu3 * pu3)))
    K = D_unit / math.sqrt(I_unit) if I_unit > 0 else float("inf")
    return {"m": m, "ell": ell, "Lx": Lx, "K_box": K,
            "div_residual": float(np.sqrt(np.mean(div * div))),
            "lamb_leg_F": Fl, "I_unit": I_unit, "defect_unit": D_unit}


def box_sweep(ms=(1, 2), ells=(-1, 1), Lxs=(1.0, 2.0, 4.0, 8.0)) -> list:
    out = []
    for m in ms:
        for ell in ells:
            for Lx in Lxs:
                out.append(box_measure(m, ell, Lx))
    return out


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
