"""Certify a lower lifespan for a scalar Abel restart by integer arithmetic.

Write M = r(a)>0, t = (physical time - a) M²/μ and y(t) = r/M.
For raw heat coefficient ν, take μ = 2 exp(1) ν by sharp_output_bound
in CriticalMildReachableTimes. The full time-kernel comparison below
is an analytical argument separate from the Lean geometric bound.
CriticalMildRestart.criticalMildRestartImage_eq_shifted_trajectory and
CriticalMildPathIntegrand.norm_criticalMildPathIntegrand_le give

    y(t) ≤ 1 + ∫₀ᵗ y(s)²/√(t-s) ds.

For continuous y ≥ 0, a nondecreasing positive step function Y bounding
this RHS strictly with Y in place of y bounds y by first contact. On
each cell the Abel integral of Y² is increasing, since each positive
jump at b contributes twice the jump times √(t-b). Right endpoints
therefore suffice, assigning each endpoint to the cell on its left.

A certificate of k cells of length 1/n² excludes (T*-a) M²/μ ≤ k/n²
at a finite boundary where r diverges. Failure to extend this particular
envelope gives no upper bound. This checks scalar inequalities only.

Log-clock consequence when the inequality holds at every restart.
Set s = -log(T*-time), x = √((T*-time)/μ) r. Then x > √k/n and
    x(s) ≤ exp(-L/2) x(s-L) + ∫₀ᴸ x(s-z)² / √(exp(z)-1) dz.
Integrate on [a+L,b] and bound both RHS integrals by enlarging their
translated intervals to [a,b]. The kernel mass is ≤ π by the substitution
v=exp(-z/2). Thus (1-exp(-L/2)) ∫ₐᵇ x ≤ ∫ₐᵃ⁺ᴸ x + π ∫ₐᵇ x².
Divide by b-a, take liminf as b goes to infinity, then let L grow.
The lower mean of x² is at least √k/(nπ), and μ x² ds = r² d(time).
"""

from decimal import Decimal, Inexact, localcontext
from math import isqrt, pi, sqrt

SCALE = 10**14


def weights(n, count):
    """Round 2 SCALE (√k - √(k-1))/n up by rationalizing the difference."""
    f = SCALE
    last = 0
    for k in range(1, count + 1):
        root = isqrt(k * f**2)
        denominator = n * (root + last)
        yield (2 * f**2 + denominator - 1) // denominator
        last = root


def _cross(kernel, squares, past, lo, mid, hi):
    """Add the completed left half's contribution to the right half."""
    if hi - lo <= 64:
        for k in range(mid, hi):
            past[k] += sum(squares[i] * kernel[k - i] for i in range(lo, mid))
        return
    left = squares[lo:mid]
    lag = kernel[: hi - lo]
    # No digit of this polynomial product can exceed max(left) * sum(lag).
    width = len(str(max(left) * sum(lag)))
    digits = (len(left) + len(lag) - 1) * width

    def encode(values):
        return Decimal("".join(str(x).zfill(width) for x in reversed(values)))

    # Exact radix-10 product, checked separately by the binary verifier.
    with localcontext() as ctx:
        ctx.prec = ctx.Emax = digits
        ctx.traps[Inexact] = True
        raw = format(encode(left) * encode(lag), "f").zfill(digits)
    for k in range(mid, hi):
        end = digits - (k - lo) * width
        past[k] += int(raw[end - width : end])


def envelope(n):
    """Solve each quadratic after accumulating its strictly earlier cells.

    Every earlier/current pair crosses the two halves of exactly one node.
    At the frontier double the solved prefix, stopping at the first failure.
    """
    if type(n) is not int or n <= 0:
        raise ValueError("positive integer resolution required")
    f = SCALE
    stream = weights(n, n * n)
    kernel = [next(stream)]
    first = kernel[0]
    squares, heights, past = [], [], [0]

    def solve(lo, hi):
        if hi - lo > 1:
            mid = (lo + hi) // 2
            if not solve(lo, mid):
                return False
            _cross(kernel, squares, past, lo, mid, hi)
            return solve(mid, hi)
        rhs = f**3 + past[lo] + 1
        disc = f**4 - 4 * first * rhs
        if disc < 0:
            return False
        h = (f**2 - isqrt(disc) + 2 * first - 1) // (2 * first)
        if h * f**2 < rhs + first * h**2:
            return False
        heights.append(h)
        squares.append(h**2)
        return True

    lo, hi = 0, 1
    while solve(lo, hi) and hi < n * n:
        lo, hi = hi, min(2 * hi, n * n)
        kernel.extend(next(stream) for _ in range(hi - lo))
        past.extend([0] * (hi - lo))
        _cross(kernel, squares, past, 0, lo, hi)
    return heights


def verify(n, heights):
    """Independently square out all radicals and check one exact convolution."""
    if type(n) is not int or n <= 0 or not heights:
        raise ValueError("invalid grid or empty witness")
    f = SCALE
    count = len(heights)
    kernel = list(weights(n, count))
    for k, w in enumerate(kernel, 1):
        # (nw)² (2k-1 + 2√(k(k-1))) ≥ 4f²
        z = (n * w) ** 2
        gap = 4 * f**2 - z * (2 * k - 1)
        if w <= 0 or (gap > 0 and gap**2 > 4 * z**2 * k * (k - 1)):
            raise ValueError(f"underestimated Abel weight {k}")
    previous = f
    for h in heights:
        if type(h) is not int or h < previous:
            raise ValueError("nonmonotone or invalid supersolution")
        previous = h
    # Kronecker substitution. Every coefficient is at most this bound,
    # so byte blocks of the product never carry into adjacent cells.
    bound = count * max(kernel) * heights[-1] ** 2
    width = (bound.bit_length() + 7) // 8

    def pack(seq):
        return int.from_bytes(
            b"".join(x.to_bytes(width, "little") for x in seq), "little"
        )

    product = pack(kernel) * pack(h * h for h in heights)
    data = product.to_bytes((2 * count - 1) * width, "little")
    for i, h in enumerate(heights):
        cost = int.from_bytes(data[i * width : (i + 1) * width], "little")
        if (h - f) * f**2 <= cost:
            raise ValueError(f"failed strict comparison at cell {i + 1}")
    return count, n**2


def controls():
    """Pin an exact prefix and reject a monotone but invalid last cell."""
    heights = envelope(32)
    if verify(32, heights) != (51, 1024):
        raise ArithmeticError("unexpected prefix")
    if len(envelope(128)) != 909 or envelope(1):
        raise ArithmeticError("unexpected packed or empty prefix")
    for invalid in ([], [SCALE], [2 * SCALE, SCALE], heights[:-1] + [heights[-2]]):
        try:
            verify(32, invalid)
        except ValueError:
            continue
        raise ArithmeticError("accepted invalid witness")


if __name__ == "__main__":
    controls()
    for resolution in (32, 128, 512, 1024):
        witness = envelope(resolution)
        cells, denominator = verify(resolution, witness)
        print(
            f"certified {cells}/{denominator}, log-clock coefficient ≥ "
            f"√({cells}/{denominator})/π ≈ {sqrt(cells / denominator) / pi:.10f}"
        )
