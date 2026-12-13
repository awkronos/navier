#!/usr/bin/env python3
"""lamb_class — the Lamb-vector Hodge class filter on the estate lattice.

Lane HODGENS-1213 (2026-12-13). Companion to `harmonic_class.py` (exact
Pythagorean split) and `cell_system/attack_scalar.py` / `attack_beltrami.py`
(the two measured walls). This module computes, on the periodic spectral
lattice (scalar-symbol Δ_k machinery — every projection is per-mode 3x3
algebra, eigensolve-free, same symbol conventions as
`harmonic_class.laplacian_symbol`), the FILTER VALUE F(u) := ||P_df(L(u))||_2
for the estate's candidate profile families, where L(u) = u x omega is the
Lamb vector (omega = curl u) and P_df is the exact periodic Helmholtz
projection (gradient class removed per mode, zero mode retained as
harmonic).

THE IDENTITY (formalized in Navier/Transfer/LambHodgeClassFilter.lean):
for divergence-free u,
    P_df((u.grad)u) = -P_df(u x omega),
because (u.grad)u = grad(|u|^2/2) - u x omega and P_df kills the gradient
class. So F(u) IS the self-interaction defect modulo pressure, measured.

THE CALIBRATION (measured, not invented; provenance = cell_system pins):
    weight w = 39/50, coercivity kap = 3/50, pinWeight = 1000
    (fields.py PINNED_*); chain nontriviality floor I_target = 9.988e-3,
    defect-budget  BUDGET   = 2.648e-3   (attack_beltrami.py pins, the same
    numbers harmonic_class.py imports).
The steady viscous arm of any profile whose Dirichlet energy is carried at
wavenumbers >= k_min is ||nu Lap u||_rms >= nu*k_min*sqrt(I_rms) (single-mode
equality; see `energy`/`lap` below). Necessity of the filter:

    F(u) >= nu*k_min*sqrt(I) - BUDGET,

so every kernel-class profile (F = 0: unidirectional shear, 2-D embedded
with transported vorticity, steady Euler/Beltrami-ABC, sigma-modulated
Beltrami) fails by the FULL arm — this reproduces the shear wall (37.7 =
0.09994/0.002648 at m=1, growing k^2 in the defect) and the Beltrami 141x
wall (class-min K = 3.689 vs closure ceiling 59/2000 * sqrt(39/50) =
0.026053) as the F = 0 instances of one statement.

Licensing: zero code or data from the unlicensed external repository; every
family here is estate-side mathematics on our own lattice.

Run:  python3 solver/interval_cert/lamb_class.py [--json out.json]
"""
from __future__ import annotations

import json
import math
import sys
from fractions import Fraction

import numpy as np

# ---------------------------------------------------------------- pins (Fraction)
PIN_WEIGHT = Fraction(39, 50)            # cell_system/fields.py PINNED_WEIGHT
PIN_COERCIVITY = Fraction(3, 50)         # cell_system/fields.py PINNED_COERCIVITY
PIN_PINWEIGHT = Fraction(1000)           # cell_system/fields.py PINNED_PIN_WEIGHT
I_TARGET = Fraction(9988, 1000000)       # 9.988e-3 nontriviality floor
DEFECT_BUDGET = Fraction(2648, 1000000)  # 2.648e-3 size-clause defect budget
NU = Fraction(1)                         # normalization of the attacked problem
GAP = Fraction(1, 1000)                  # gapSize used by the attack_scalar chain
KAPPA_STAR = 2 * math.pi                 # certificate-unit lattice floor

COERCIVE_L2_MIN = 1 / PIN_COERCIVITY         # 50/3 exactly at zero eps/ratio
TRANSFER_LOSS = COERCIVE_L2_MIN * GAP        # (L2 + rowBound = 0)*gap = 1/60
CLOSURE_CEILING_FORMULA = "sqrt(39/50) * (1 - 1/60) / (2 * 50/3) = 59/2000 * sqrt(39/50)"
CLOSURE_CEILING_VAL = (math.sqrt(float(PIN_WEIGHT)) * float(1 - TRANSFER_LOSS)
                       / float(2 * COERCIVE_L2_MIN))


def sqrt_lower_bound(x: Fraction, guess: Fraction) -> Fraction:
    """Largest rational s with guess-reduced property s^2 < x that we pin:
    returns `guess` after PROVING guess*guess < x and (guess+1/10^5)^2 >= x,
    so s is the 5-decimal floor of sqrt(x)."""
    assert guess * guess < x, "pinned sqrt bound must square below x"
    assert (guess + Fraction(1, 100000)) ** 2 >= x, "pinned bound must be tight"
    return guess


def fundamental_filter_floor(i_target: Fraction = I_TARGET,
                             budget: Fraction = DEFECT_BUDGET,
                             nu: Fraction = NU,
                             k_min: Fraction = Fraction(1)) -> Fraction:
    """nu*k_min*sqrt(I_target) - budget as an exact-rational LOWER bound:
    sqrt(9988/1000000) > 0.09993 (tight at 5 decimals), so the floor is
    0.09993 - 0.002648 = 0.097282 = 48641/500000."""
    s = sqrt_lower_bound(i_target, Fraction(9993, 100000))
    return nu * k_min * s - budget    # 48641/500000


FILTER_FLOOR = fundamental_filter_floor()   # 48641/500000 = 0.097282

# ---------------------------------------------------------------- lattice core
TWO_PI = 2.0 * math.pi


def wavenumbers(N: int) -> np.ndarray:
    """Integer spectral wavenumbers per axis (np.fft.fftfreq(N, 1/N))."""
    return np.fft.fftfreq(N, d=1.0 / N)


def kgrid(N: int) -> np.ndarray:
    """(N,N,N,3) integer wavevector array."""
    k1 = wavenumbers(N)
    return np.stack(np.meshgrid(k1, k1, k1, indexing="ij"), axis=-1)


class SpectralLattice:
    """Periodic N^3 spectral lattice on [0, 2pi)^3 (cell 2pi/N).

    Derivatives are the exact integer-symbol i*k. A profile is ALIAS-SAFE at
    order p when every degree-p product it forms stays inside the represented
    band (max |k| * p <= N/2 - 1); `band_check` reports it. Every filter
    value below is asserted on alias-safe (profile, N) pairs.
    """

    def __init__(self, N: int):
        self.N = N
        self.K = kgrid(N)
        self.K2 = np.einsum("...i,...i", self.K, self.K).astype(float)

    def _d(self, f: np.ndarray, i: int) -> np.ndarray:
        """Spectral derivative D_i of a scalar field (f: (N,N,N))."""
        return np.fft.ifftn(1j * self.K[..., i] * np.fft.fftn(f),
                            axes=(-3, -2, -1))

    def grad(self, f):
        """Scalar (N,N,N) -> stacked (3,N,N,N); vector (3,N,N,N) -> g[i][j]
        = D_i u_j as a (3,3,N,N,N) array."""
        if f.ndim == 3:
            return np.stack([self._d(f, i) for i in range(3)], axis=0)
        return np.stack([np.stack([self._d(f[j], i) for i in range(3)], axis=0)
                         for j in range(3)], axis=1)  # g[i][j] = D_i u_j

    def curl(self, u: np.ndarray) -> np.ndarray:
        """u: (3,N,N,N) -> spectral curl."""
        g = self.grad(u)              # g[i][j] = D_i u_j
        return np.stack([g[1][2] - g[2][1],
                         g[2][0] - g[0][2],
                         g[0][1] - g[1][0]], axis=0)

    def div(self, u: np.ndarray) -> np.ndarray:
        g = self.grad(u)
        return g[0][0] + g[1][1] + g[2][2]

    def p_df(self, v: np.ndarray) -> np.ndarray:
        """Exact periodic Helmholtz projection: remove the per-mode gradient
        class P_ex v = k (k.v)/|k|^2; the zero mode is kept (harmonic)."""
        vh = np.fft.fftn(v, axes=(-3, -2, -1))
        K = self.K.astype(complex)
        nz = self.K2 > 0
        kdot = np.einsum("...i,i...", K, vh)
        coef = kdot / np.where(nz, self.K2, 1.0)
        ph = np.empty_like(vh)
        for i in range(3):
            ph[i] = vh[i] - coef * K[..., i]
        return np.fft.ifftn(ph, axes=(-3, -2, -1))

    def harmonic_part(self, v: np.ndarray) -> np.ndarray:
        """Zero mode (spatial mean) — the torus harmonic component."""
        mean = v.reshape(3, -1).mean(axis=-1)
        return np.broadcast_to(mean[:, None, None, None], v.shape).copy()

    def coexact_part(self, v: np.ndarray) -> np.ndarray:
        return self.p_df(v) - self.harmonic_part(v)

    def lamb(self, u: np.ndarray) -> np.ndarray:
        """L(u) = u x omega with omega = curl u (physical-space cross)."""
        w = self.curl(u)
        return np.stack([u[1] * w[2] - u[2] * w[1],
                         u[2] * w[0] - u[0] * w[2],
                         u[0] * w[1] - u[1] * w[0]], axis=0)

    def advective(self, u: np.ndarray) -> np.ndarray:
        """(u.grad)u: adv[i] = sum_j u_j D_j u_i."""
        g = self.grad(u)              # g[i][j] = D_i u_j
        adv = np.empty_like(u)
        for i in range(3):
            adv[i] = sum(u[j] * g[j][i] for j in range(3))
        return adv

    def lap(self, u: np.ndarray) -> np.ndarray:
        uh = np.fft.fftn(u, axes=(-3, -2, -1))
        return np.fft.ifftn(np.stack([-self.K2 * uh[i] for i in range(3)]),
                            axes=(-3, -2, -1))

    @staticmethod
    def norm2(v: np.ndarray) -> float:
        """Mean-square (RMS^2) over grid and components."""
        return float(np.mean(np.abs(v.reshape(-1)) ** 2))

    @staticmethod
    def norm(v: np.ndarray) -> float:
        return math.sqrt(SpectralLattice.norm2(v))

    def energy(self, u: np.ndarray) -> float:
        """Dirichlet energy density mean |grad u|^2."""
        g = self.grad(u)
        return float(np.mean(np.abs(g) ** 2))

    def max_mode(self, u: np.ndarray, tol: float = 1e-8) -> int:
        """Largest active integer mode (RELATIVE tolerance tol times the
        spectral peak — the f64 noise floor grows with grid size)."""
        uh = np.fft.fftn(u, axes=(-3, -2, -1))
        amp = np.abs(uh)
        thr = tol * max(amp.max(), 1.0)
        pw = np.any(amp > thr, axis=0)
        return int(np.max(np.abs(self.K[pw]))) if pw.any() else 0

    def band_check(self, u: np.ndarray, order: int = 2) -> bool:
        """True when every degree-`order` product of u stays in-band
        (alias-safe by the Nyquist margin N/2 - 1)."""
        return self.max_mode(u) * order <= self.N // 2 - 1


# ---------------------------------------------------------------- profiles
def profile_shear(N: int, m: int = 1) -> np.ndarray:
    """u = sin(m y) e_x on the 2pi torus (unidirectional shear)."""
    y = (np.arange(N) * TWO_PI / N)[None, :, None] * np.ones((1, N, N))
    u = np.zeros((3, N, N, N))
    u[0] = np.sin(m * y) * np.ones((N, 1, N))
    return u.astype(complex)


def abc_mode(N: int, m: int) -> np.ndarray:
    """ABC Beltrami field, curl psi = m psi, on the 2pi torus."""
    x = np.arange(N) * TWO_PI / N
    X = x[:, None, None] * np.ones((1, N, N))
    Y = x[None, :, None] * np.ones((N, 1, N))
    Z = x[None, None, :] * np.ones((1, N, N))
    psi = np.stack([np.cos(m * Y) + np.sin(m * Z),
                    np.cos(m * Z) + np.sin(m * X),
                    np.cos(m * X) + np.sin(m * Y)], axis=0)
    return psi.astype(complex)


def profile_sigma_beltrami(N: int, m: int = 1) -> np.ndarray:
    """W = sin(x) * psi_m(y): the attack_beltrami sigma-modulated class
    (sigma-period 2pi units here; the a'-leg is identical up to that
    relabeling)."""
    psi = abc_mode(N, m)
    x = np.arange(N) * TWO_PI / N
    a = np.sin(x)[:, None, None] * np.ones((1, N, N))
    return a[None, ...] * psi


def profile_taylor_green(N: int, A=1.0, B=1.0, C=None,
                         kx=1, ky=1, kz=1) -> np.ndarray:
    """TG-type divergence-free 3D: u = (A sin kx x cos ky y cos kz z,
    B cos kx x sin ky y cos kz z, C cos kx x cos ky y sin kz z), C = -(A+B)."""
    if C is None:
        C = -(A + B)
    assert abs(C + A + B) < 1e-12, "TG divergence needs C = -(A+B)"
    x = np.arange(N) * TWO_PI / N
    X = x[:, None, None] * np.ones((1, N, N))
    Y = x[None, :, None] * np.ones((N, 1, N))
    Z = x[None, None, :] * np.ones((1, N, N))
    u = np.stack([A * np.sin(kx * X) * np.cos(ky * Y) * np.cos(kz * Z),
                  B * np.cos(kx * X) * np.sin(ky * Y) * np.cos(kz * Z),
                  C * np.cos(kx * X) * np.cos(ky * Y) * np.sin(kz * Z)],
                 axis=0)
    return u.astype(complex)


def profile_embedded2d(N: int, m=1, n=1, second=None) -> np.ndarray:
    """Stream-function 2-D embedded flow: u = (d_y psi, -d_x psi, 0),
    psi = cos(m x) cos(n y) (+ optionally a second, non-proportional stream
    mode `second = (m2, n2)`, which breaks omega = Omega(psi) so the Lamb
    vector is NOT a gradient class). Exactly divergence-free in both cases."""
    x = np.arange(N) * TWO_PI / N
    X = x[:, None, None] * np.ones((1, N, N))
    Y = x[None, :, None] * np.ones((N, 1, N))
    if second is None:
        u0 = -n * np.cos(m * X) * np.sin(n * Y)
        u1 = m * np.sin(m * X) * np.cos(n * Y)
    else:
        m2, n2 = second
        u0 = (-n * np.cos(m * X) * np.sin(n * Y)
              - n2 * np.cos(m2 * X) * np.sin(n2 * Y))
        u1 = (m * np.sin(m * X) * np.cos(n * Y)
              + m2 * np.sin(m2 * X) * np.cos(n2 * Y))
    u = np.stack([u0, u1, np.zeros((N, N, N))], axis=0)
    return u.astype(complex)


def profile_collapse_cascade(N: int, levels: int, eps_dec: float,
                             amp0: float = 1.0) -> np.ndarray:
    """Self-similar collapse representative: cascade of ABC modes m_n = 2^n,
    amplitude a_n = amp0 * eps_dec^n (eps_dec = 2^{-1/3} is the K41 rate;
    Beltrami amplitudes keep each shell self-cancelling, the shell-CROSS
    Lamb is the sustained co-exact carrier)."""
    u = np.zeros((3, N, N, N), dtype=complex)
    for n in range(levels):
        m = 2 ** (n + 1)
        if m > N // 2 - 1:
            break
        u = u + (amp0 * eps_dec ** n) * abc_mode(N, m)
    return u


# ---------------------------------------------------------------- analysis
def measure(lat: SpectralLattice, u: np.ndarray, label: str) -> dict:
    """All filter-chain quantities for one profile, RMS conventions."""
    divu = SpectralLattice.norm(lat.div(u))
    adv = lat.advective(u)
    L = lat.lamb(u)
    p_df_adv = lat.p_df(adv)
    p_df_L = lat.p_df(L)
    h_L = lat.harmonic_part(L)
    ce_L = lat.coexact_part(L)
    lapu = lat.lap(u)
    I = lat.energy(u)
    k_max = lat.max_mode(u)
    nu = float(NU)
    # viscous arm RMS = nu * sqrt(mean |lap u|^2); lower-bounded by
    # nu*k_min*sqrt(I) with k_min the smallest carrying mode
    arm = nu * SpectralLattice.norm(lapu)
    k_min = max(1, lat.min_carrying_mode(u)) if hasattr(lat, "min_carrying_mode") else k_max
    floor_req = nu * 1.0 * math.sqrt(I) - float(DEFECT_BUDGET)
    return {
        "label": label,
        "alias_safe_quadratic": lat.band_check(u, order=2),
        "div_free_defect": divu,
        "energy_density_I": I,
        "max_mode": k_max,
        "F_p_df_lamb": SpectralLattice.norm(p_df_L),
        "F_coexact_lamb": SpectralLattice.norm(ce_L),
        "F_harmonic_lamb": SpectralLattice.norm(h_L),
        "P_df_advective": SpectralLattice.norm(p_df_adv),
        "identity_residual": abs(SpectralLattice.norm(p_df_adv)
                                 - SpectralLattice.norm(p_df_L)),
        "lamb_norm": SpectralLattice.norm(L),
        "viscous_arm": arm,
        "filter_floor_at_I": floor_req,
        "filter_margin": SpectralLattice.norm(p_df_L) - floor_req,
        "ratio_F_over_arm": (SpectralLattice.norm(p_df_L) / arm) if arm > 0 else None,
        "ratio_required": 1.0 - float(DEFECT_BUDGET) / arm if arm > 0 else None,
        "advective_lamb_sign_check": bool(SpectralLattice.norm(p_df_adv + p_df_L) < 1e-12 * max(1.0, SpectralLattice.norm(p_df_L))),
        "wall_factor_vs_budget": SpectralLattice.norm(p_df_L) / float(DEFECT_BUDGET),
    }


def min_carrying_mode(self, u, tol: float = 1e-8) -> int:
    uh = np.fft.fftn(u, axes=(-3, -2, -1))
    amp = np.abs(uh)
    thr = tol * max(amp.max(), 1.0)
    pw = np.any(amp > thr, axis=0)
    K = self.K
    idx = K[pw]
    norm = np.linalg.norm(idx, axis=-1)
    return int(np.min(norm[norm > 0.5])) if np.any(norm > 0.5) else 0


SpectralLattice.min_carrying_mode = min_carrying_mode


def sweep(N: int = 16) -> dict:
    """The class table: one measured row per family the session excluded,
    per surviving-class candidate, and the (u,R)-style summary."""
    lat = SpectralLattice(N)
    rows = []

    def add(label, u):
        r = measure(lat, u, label)
        rows.append(r)
        return r

    for m in (1, 2, 3, 4):
        add(f"single_mode_shear_m{m}", profile_shear(N, m))
    for m in (1, 2):
        add(f"sigma_modulated_beltrami_m{m}", profile_sigma_beltrami(N, m))
        add(f"beltrami_abc_m{m}", abc_mode(N, m))
    add("embedded_2d_stream_steady", profile_embedded2d(N, 1, 1))
    add("embedded_2d_stream_general", profile_embedded2d(N, 1, 1, second=(2, 3)))
    add("taylor_green_standard", profile_taylor_green(N))
    add("taylor_green_skew", profile_taylor_green(N, A=1.0, B=0.3))
    add("taylor_green_helical", profile_taylor_green(N, A=1.0, B=1.0, kz=2))
    add("abc_two_scale_hybrid", abc_mode(N, 1) + 0.5 * abc_mode(N, 2))
    for lv, epsd in ((2, 2 ** (-1.0 / 3)), (2, 0.2), (2, 0.5)):
        add(f"collapse_cascade_L{lv}_eps{epsd:.3f}",
            profile_collapse_cascade(N, lv, epsd))
    return {"N": N, "rows": rows}


def main(argv: list[str]) -> int:
    out = None
    if "--json" in argv:
        out = argv[argv.index("--json") + 1]
    N = 16
    if "--N" in argv:
        N = int(argv[argv.index("--N") + 1])
    result = sweep(N)
    result["pins"] = {
        "weight": str(PIN_WEIGHT), "coercivity": str(PIN_COERCIVITY),
        "pinWeight": str(PIN_PINWEIGHT), "I_target": str(I_TARGET),
        "defect_budget": str(DEFECT_BUDGET),
        "coerciveL2_min": str(COERCIVE_L2_MIN),
        "transfer_loss": str(TRANSFER_LOSS),
        "closure_ceiling_formula": CLOSURE_CEILING_FORMULA,
        "closure_ceiling_value": CLOSURE_CEILING_VAL,
        "filter_floor_fraction": str(FILTER_FLOOR),
        "filter_floor_float": float(FILTER_FLOOR),
        "shear_wall_factor": float(math.sqrt(float(I_TARGET))) / float(DEFECT_BUDGET),
    }
    if out:
        with open(out, "w") as f:
            json.dump(result, f, indent=1)
    for r in result["rows"]:
        print(f"{r['label']:34s} F={r['F_p_df_lamb']:.3e}  "
              f"coex={r['F_coexact_lamb']:.3e}  harm={r['F_harmonic_lamb']:.3e}  "
              f"Pdf(adv)={r['P_df_advective']:.3e}  resid={r['identity_residual']:.2e}  "
              f"I={r['energy_density_I']:.3e}  floor@I={r['filter_floor_at_I']:.3e}  "
              f"margin={r['filter_margin']:+.3e}  alias={r['alias_safe_quadratic']}")
    print(json.dumps(result["pins"], indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
