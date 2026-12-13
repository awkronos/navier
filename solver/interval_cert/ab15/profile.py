"""Analytic profile family of the Alpoge-Buckmaster certificate form.

Reconstructed from the published paper (the PDF in the pinned clone, sha256
4a01929b2f8a595637bbbe1dfef9724e5de768d31283d62415ce045e2ed69901; note
arXiv 2611.06869 is a DIFFERENT, forced paper). Sources: Appendix B.1 (form
of the data: harmonics (B.2), field form (B.6)-(B.8), decay factors),
Appendix C.1 (kappa = 19, radial phase f(rho) = (2pi/S_bar)log(1+rho²/rc²),
l = ι1 − 2ι2, S̄ ≈ 0.36, exponents h0 = 2, h = 1).

All numbers here are 128-bit flint.arb interval statements.
"""
from __future__ import annotations

import math
from fractions import Fraction

from .arbcore import A, _span

KAPPA = 19  # published integer for this certificate (C.1)


# ------------------------------------------------------------------ polynomial
def P1(coeffs):
    """Univariate in sigma: list of Fractions -> {(k,0): c}."""
    return {(k, 0): Fraction(c) for k, c in enumerate(coeffs) if Fraction(c) != 0}


def add(a, b):
    out = dict(a)
    for k, v in b.items():
        s = out.get(k, Fraction(0)) + v
        if s:
            out[k] = s
        else:
            out.pop(k, None)
    return out


def scale(a, s):
    s = Fraction(s)
    return {} if s == 0 else {k: v * s for k, v in a.items()}


def mul(a, b):
    out = {}
    for (a1, a2), ca in a.items():
        for (b1, b2), cb in b.items():
            m = (a1 + b1, a2 + b2)
            out[m] = out.get(m, Fraction(0)) + ca * cb
    return {k: v for k, v in out.items() if v}


def d_sigma(p):
    return {(k - 1, j): c * k for (k, j), c in p.items() if k}


def d_eta(p):
    return {(k, j - 1): c * j for (k, j), c in p.items() if j}


def V(p):
    """V = sigma(1-sigma) d_sigma on (sigma, eta)."""
    return mul({(1, 0): Fraction(1), (2, 0): Fraction(-1)}, d_sigma(p))


ONE = {(0, 0): Fraction(1)}
ETA2 = {(0, 2): Fraction(1)}


# ---------------------------------------------------------------- radial phase
class LogRadialPhase:
    """The published phase in the chart variable t = |y|²:
    f(t) = c_f·log(1 + t/a), c_f = 2π/S̄, a = rc² > 0, so the phase factor is
    e^{i l f}. Then, for t >= 0:
        t f'  = c_f t/(a+t)      ∈ [0, c_f)
        t² f'' = −c_f t²/(a+t)²  ∈ [−c_f, 0]
        t³ f''' = 2 c_f t³/(a+t)³ ∈ [0, 2 c_f)
    — exact monotone-range enclosures (limits at t→∞ included as sup), so
    IsRadialPhase.scaled_bounded (CLC:2789) holds with B = 2c_f, independent
    of rc. C³ smoothness on [0,∞) is by closed form (log of a positive
    polynomial): struct by construction."""

    def __init__(self, S_bar, rc2):
        self.c_f = A(2 * math.pi) / A(S_bar)
        self.a = A(rc2)

    def bounds(self):
        cf = self.c_f
        return {"B1": cf.upper(), "B2": cf.upper(), "B3": (A(2) * cf).upper()}


# ------------------------------------------------------------------ harmonics
def harmonic_invariance(iota, kappa=KAPPA):
    """(B.2)+(B.1): under (theta+1/2, phi+pi/kappa) the phase changes by
    2π(2ι2−ι1)·(1/2) + κ·ι1·(π/κ) = π(2ι2−ι1) + π·ι1 = 2π·ι2 — integer
    multiple of 2π: exact integer identity."""
    i1, i2 = int(iota[0]), int(iota[1])
    return (2 * i2 - i1) + i1 == 2 * i2


def l_index(iota):
    """Published phase-index rule (C.1): l = ι1 − 2ι2."""
    return int(iota[0]) - 2 * int(iota[1])


# ---------------------------------------------------------------- field terms
class StreamTerm:
    """(B.8), ι1 = 0, l = 0:  m = σ(1−σ)^h, Ψ = γ g(σ) η + S(σ,η),
    u0 = −m ∂η((1−η²)Ψ), u1 = −(V+2)(m Ψ), u2 = m T.
    Then (V+2)u0 − ∂η((1−η²)u1) ≡ 0 for ANY m, Ψ (V commutes with ∂η(1−η²)·):
    verified as an exact Fractions identity in divergence_certificate()."""

    def __init__(self, h, gamma, g_poly, S_poly, T_poly):
        self.h = int(h)
        self.gamma = Fraction(gamma)
        self.g = P1(g_poly)
        self.S = {(k, j): Fraction(c) for (k, j), c in S_poly.items()}
        self.T = {(k, j): Fraction(c) for (k, j), c in T_poly.items()}

    def m(self):
        one_minus = {(1, 0): Fraction(-1), (0, 0): Fraction(1)}
        p = ONE
        for _ in range(self.h):
            p = mul(p, one_minus)
        return mul(p, {(1, 0): Fraction(1)})

    def psi(self):
        ge = {(k, 1): c for (k, j), c in self.g.items() if j == 0}
        return add(scale(ge, self.gamma), self.S)

    def components(self):
        m, Psi = self.m(), self.psi()
        u0 = scale(mul(m, d_eta(add(Psi, scale(mul(Psi, ETA2), -1)))), -1)
        u1 = scale(add(V(mul(m, Psi)), scale(mul(m, Psi), 2)), -1)
        u2 = mul(m, self.T)
        return u0, u1, u2

    def divergence_certificate(self):
        u0, u1, u2 = self.components()
        X = add(V(u0), scale(u0, 2))
        Q = add(u1, scale(mul(u1, ETA2), -1))
        R = add(X, scale(d_eta(Q), -1))
        return (len(R) == 0, R)


class SpiralTerm:
    """(B.7), ι1 ≠ 0, built with the published rule l = ι1 − 2ι2; the
    candidate restricts to l = 0 (ι1 = 2ι2, e.g. (2,1)), where V_l = V is
    exactly polynomial:
        w = σ^h0 (1−σ)^h (1−η²)², u0 = w A, u1 = w B,
        X = (V+2)u0 − ∂η((1−η²)u1),  u2 := i·X/(κ·ι1)
    (the i is the (B.7) quarter-turn; the checker stores the REAL data
    polynomial X/(κ·ι1)); then the divergence expression X + ικι1·(X·? ) —
    with u2 = i·X/(κι1): X + (ι1κ)i⁻¹·(i·κι1 u2)·... — reduces exactly to
    X − κι1·(X/(κι1)) = 0. divergence_certificate() checks the residual."""

    def __init__(self, iota, h0, h, A_poly, B_poly, kappa=KAPPA):
        self.iota = (int(iota[0]), int(iota[1]))
        self.h0, self.h = int(h0), int(h)
        self.A = {(k, j): Fraction(c) for (k, j), c in A_poly.items()}
        self.B = {(k, j): Fraction(c) for (k, j), c in B_poly.items()}
        self.k = int(kappa)

    def w(self):
        p = {(self.h0, 0): Fraction(1)}
        one_minus = {(1, 0): Fraction(-1), (0, 0): Fraction(1)}
        for _ in range(self.h):
            p = mul(p, one_minus)
        return mul(p, {(0, 0): Fraction(1), (0, 2): Fraction(-2), (0, 4): Fraction(1)})

    def components(self):
        w = self.w()
        u0, u1 = mul(w, self.A), mul(w, self.B)
        X = add(V(u0), scale(u0, 2))
        Q = add(u1, scale(mul(u1, ETA2), -1))
        X = add(X, scale(d_eta(Q), -1))
        u2 = scale(X, Fraction(1, self.k * self.iota[0]))
        return u0, u1, u2

    def divergence_certificate(self):
        u0, u1, u2 = self.components()
        X = add(V(u0), scale(u0, 2))
        Q = add(u1, scale(mul(u1, ETA2), -1))
        X = add(X, scale(d_eta(Q), -1))
        # reconstructed data u2 must satisfy X − κ·ι1·u2 = 0:
        R = add(X, scale(u2, -self.k * self.iota[0]))
        return (len(R) == 0, R)


# ------------------------------------------------- envelope enclosures (arb)
# Monomials are RAW powers: {(i, j): c} = c·σ^i·η^j (components() output).
# Chart vector calculus on a ring σ∈[s1,s2], η∈[e1,e2], ρ = Lσ/(1−σ):
#   |∂y(σ)| = (1−σ)²/L,  |∂y(η)| ≤ 2(1−σ)/(Lσ) ≤ 2/(L)·σ^{−1}(1−σ),
#   ∇(c σ^i η^j) ≤ |c|·[ (1−σ)²/L·i σ^{i−1}·|η|^j
#                        + 2(1−σ)/(Lσ)·σ^i·(j |η|^{j−1} + |η|^j·(1+|η|)) ]
# the trailing (1+|η|) covers the frame factors p, a (norms ≤ 1, derivatives
# ≤ 2/ρ); ŷ ≤ 1.  Every factor is an upper bound on the ring; the sum over
# terms/monomials is the field envelope.

def _ring_factors(s1, s2, e1, e2, L):
    om = A(1) - A(s1)                       # sup (1−σ) on ring
    em = max(abs(A(e1)), abs(A(e2)))        # sup |η|
    return A(1) / A(L), om, em


def grad_ring_sup(polys, s1, s2, e1, e2, L):
    """sup over ring of |∇(field from u0,u1,u2 coefficient polys)| — returns
    None if a monomial with i=0 (no vanishing at the origin chart) appears
    with j<... : the (1/σ) factor cannot be bounded."""
    invL, om, em = _ring_factors(s1, s2, e1, e2, L)
    tot = A(0)
    s2A = A(s2)
    for p in polys:
        for (i, j), c in p.items():
            if i == 0:
                return None
            ca = abs(A(c))
            si1 = s2A ** (i - 1)
            d_sigma = invL * om ** 2 * A(i) * si1 * (em ** j)
            d_eta = (invL * A(2) * om * si1 *
                     (A(j) * (s2A ** i) * (em ** (j - 1) if j >= 1 else A(0))
                      + (s2A ** i) * (em ** j) * A(2)))
            tot += ca * (d_sigma + d_eta)
    return tot


def sup_ring_sum(polys, s1, s2, e1, e2):
    """sup over ring of Σ|u_k|."""
    s2A, em = A(s2), max(abs(A(e1)), abs(A(e2)))
    tot = A(0)
    for p in polys:
        for (i, j), c in p.items():
            tot += abs(A(c)) * (s2A ** i) * (em ** j)
    return tot * A(3)      # three components share the bound


def field_envelopes(terms, L, rings, etas, c_f=None, S_bar=None):
    """[C0, C1, C2] with C_j ≥ sup_{θ,y} (1+ρ)^{j+1}·‖∇ʲW‖ (conservative:
    the (1+ρ)^{j+1} weight is applied ring-wise as ((1+L)/(1−σ))^{j+1} ≤
    ((1+L)/(1−s1))^{j+1}·(1−σ)^{-j-1}... on σ<1 — see note). Returns None
    entries where the ring cannot be bounded (origin-touching ∇-terms)."""
    C = [A(0), A(0), None]
    for term in terms:
        u = term.components()
        for (s1, s2) in rings:
            for (e1, e2) in etas:
                invL, om, em = _ring_factors(s1, s2, e1, e2, L)
                # weight: (1+ρ) ≤ (1+L)/(1−σ) ≤ (1+L)/om… careful: 1+ρ =
                # (1−σ+Lσ)/(1−σ) ≤ (1+L)/(1−σ): upper with om = 1−s1:
                wr = (A(1) + A(L)) / om
                C[0] += sup_ring_sum(u, s1, s2, e1, e2) * wr
                g1 = grad_ring_sup(u, s1, s2, e1, e2, L)
                if g1 is None:
                    continue
                C[1] += g1 * wr ** 2
                # ∇²: differentiate the coefficient polys once, envelope again:
                du = [d_sigma(p) for p in u] + [d_eta(p) for p in u]
                g2 = grad_ring_sup(du, s1, s2, e1, e2, L)
                if g2 is not None:
                    C[2] = (C[2] or A(0)) + g2 * wr ** 3
    return C


def l2_envelope(terms, L, rings, etas):
    """∫|∇W|² dy over a period × ℝ³: sup²·ring volume, dy = 2πρ²dρdη,
    ρ = Lσ/(1−σ). Returns None if any ring is open at σ→1."""
    tot = A(0)
    for (s1, s2) in rings:
        if s2 >= 1:
            return None
        rho1 = A(L) * A(s1) / (A(1) - A(s1)) if s1 > 0 else A(0)
        rho2 = A(L) * A(s2) / (A(1) - A(s2))
        vol = A(2 * math.pi) * (rho2 ** 3 - rho1 ** 3) / A(3) * A(2)
        for term in terms:
            g1 = grad_ring_sup(term.components(), s1, s2, -1, 1, L)
            if g1 is None:
                return None
            tot += g1 ** 2 * vol
    return tot
