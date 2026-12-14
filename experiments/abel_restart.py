"""Certify a lower lifespan for a scalar Abel restart by integer arithmetic.

Write M = r(a)>0, t = (physical time - a) M²/μ and y(t) = r/M.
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


def envelope(n):
    """Solve the quadratic for each next height in units of 1/SCALE."""
    if type(n) is not int or n <= 0:
        raise ValueError("positive integer resolution required")
    f = SCALE
    kernel = []
    squares = []
    heights = []
    for w in weights(n, n**2):
        kernel.append(w)
        past = sum(x * y for x, y in zip(squares, reversed(kernel)))
        # One unit of strict slack in the integer residual at scale f³.
        rhs = f**3 + past + 1
        first = kernel[0]
        disc = f**4 - 4 * first * rhs
        if disc < 0:
            break
        h = (f**2 - isqrt(disc) + 2 * first - 1) // (2 * first)
        if h * f**2 < rhs + first * h**2:
            break
        heights.append(h)
        squares.append(h**2)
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
    for invalid in ([], [SCALE], [2 * SCALE, SCALE], heights[:-1] + [heights[-2]]):
        try:
            verify(32, invalid)
        except ValueError:
            continue
        raise ArithmeticError("accepted invalid witness")


if __name__ == "__main__":
    controls()
    for resolution in (32, 128, 512):
        witness = envelope(resolution)
        cells, denominator = verify(resolution, witness)
        print(
            f"certified {cells}/{denominator}, log-clock coefficient ≥ "
            f"√({cells}/{denominator})/π ≈ {sqrt(cells / denominator) / pi:.10f}"
        )
