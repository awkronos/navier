#!/usr/bin/env python3
"""Cubic-lattice Epstein zeta Z(s) = sum_{k in Z^3 \\ 0} |k|^{-2s} to 30 digits.

Numerical companion of Navier/ZetaForcing/EpsteinZeta.lean (lane N18-ZETAFORCE,
SHARPEN-1218, 2026-12-18).  This is a numerical evaluation, not a proof; the
kernel-checked statements are the exact threshold s > 3/2 and the closed-form
bracket 3^{-s}(24 zeta(2s-2) + 2 zeta(2s)) <= Z(s) <= 24 zeta(2s-2) + 2 zeta(2s).

Method A (theta/Mellin, exponentially convergent):
  pi^{-s} Gamma(s) Z(s) = int_1^inf (t^{s-1} + t^{1/2-s}) (theta(t)^3 - 1) dt
                          + 1/(s - 3/2) - 1/s,
  theta(t) = sum_n exp(-pi n^2 t), from theta(1/t) = sqrt(t) theta(t).
Method B (independent cross-check): exact sum over r_3(m) for m <= M plus an
  integral tail 2 pi M^{3/2-s} / (s - 3/2) (leading-order lattice-point count);
  agrees with A to the accuracy of the tail estimate.

Usage: python3 epstein_zeta_cubic.py
"""
import mpmath as mp

mp.mp.dps = 40


def theta(t):
    return mp.jtheta(3, 0, mp.exp(-mp.pi * t))


def epstein_theta(s):
    s = mp.mpf(s)
    integrand = lambda t: (t ** (s - 1) + t ** (mp.mpf(1) / 2 - s)) * (theta(t) ** 3 - 1)
    val = mp.quad(integrand, [1, 4, 16, mp.inf])
    val += 1 / (s - mp.mpf(3) / 2) - 1 / s
    return val * mp.pi ** s / mp.gamma(s)


def epstein_direct(s, M=40000):
    s = mp.mpf(s)
    import math
    r3 = [0] * (M + 1)
    R = math.isqrt(M)
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            ab = a * a + b * b
            if ab > M:
                continue
            for c in range(-R, R + 1):
                m = ab + c * c
                if m <= M:
                    r3[m] += 1
    total = mp.fsum(mp.mpf(r3[m]) / mp.mpf(m) ** s for m in range(1, M + 1))
    tail = 2 * mp.pi * mp.mpf(M) ** (mp.mpf(3) / 2 - s) / (s - mp.mpf(3) / 2)
    return total + tail


if __name__ == "__main__":
    for s in (2, mp.mpf(5) / 2, 3):
        z = epstein_theta(s)
        lo = mp.mpf(3) ** (-s) * (24 * mp.zeta(2 * s - 2) + 2 * mp.zeta(2 * s))
        hi = 24 * mp.zeta(2 * s - 2) + 2 * mp.zeta(2 * s)
        print(f"Z({mp.nstr(s, 3)}) = {mp.nstr(z, 30)}")
        print(f"   Lean bracket [{mp.nstr(lo, 12)}, {mp.nstr(hi, 12)}]  inside: {lo <= z <= hi}")
    zd = epstein_direct(2, 20000)
    print(f"cross-check Z(2) direct r_3 sum M=20000 + tail: {mp.nstr(zd, 12)}")
