"""Dealiased spacetime curvature density for finite incompressible snapshots.

Use Fourier series coefficients on a cube of side period. The spectrum is
indexed in FFT order. Each dictionary entry must include its conjugate partner.
Run directly for exact-flow controls. See solver_modes for Reality snapshots.
"""

from itertools import product
from math import pi

import numpy as np


def solver_modes(half, cutoff, *, tolerance=1e-12):
    """Convert Reality's unnormalized (3,N,N,N//2+1) rfftn on [0,2π)^3.

    Reject Nyquist modes or unresolved input above tolerance. The caller
    specifies the actual coordinate band, typically (N-1)//3 after dealiasing.
    """
    half = np.asarray(half)
    if half.ndim != 4:
        raise ValueError("expected a vector half spectrum")
    n = half.shape[1]
    if half.shape != (3, n, n, n // 2 + 1) or not 0 <= cutoff < n / 2:
        raise ValueError("invalid grid or band")
    if not np.isfinite(half).all() or not np.isfinite(tolerance) or tolerance < 0:
        raise ValueError("invalid coefficients or tolerance")
    modes = {}
    for i, j, k in product(range(n), range(n), range(n // 2 + 1)):
        a, b = (i + n // 2) % n - n // 2, (j + n // 2) % n - n // 2
        v = half[:, i, j, k] / n**3
        if max(abs(a), abs(b), k) > cutoff:
            if np.max(abs(v)) > tolerance:
                raise ValueError("source outside declared band")
            continue
        modes[a, b, k] = v
        if k:
            modes[-a, -b, -k] = v.conj()
    return modes


def curvature(modes, nu, *, period=2 * pi, max_side=128):
    """Return signed F∧F coefficients and diagnostics for the specified field.

    The companion is the sum of |wavevector|^3 weighted modal energies, with
    opposite helicities counted positively. It detects cancellation in the
    spatial average, including cancellation inside one shell.
    """
    if not modes or not np.isfinite([nu, period]).all() or nu <= 0 or period <= 0:
        raise ValueError("expected modes, positive viscosity and period")
    k = np.asarray(list(modes))
    v = np.asarray(list(modes.values()), dtype=complex)
    if (
        k.shape != (len(modes), 3)
        or k.dtype.kind != "i"
        or v.shape != k.shape
        or not np.isfinite(v).all()
    ):
        raise ValueError("expected integer triples and finite complex vectors")
    band = max(abs(int(i)) for i in k.flat)
    n = 1 << (4 * band).bit_length()
    if n > max_side:
        raise ValueError(f"full quadratic spectrum requires side {n}")
    partner = np.asarray([modes.get(tuple(-p), np.zeros(3)) for p in k])
    if not np.allclose(partner, v.conj(), rtol=1e-11, atol=1e-13):
        raise ValueError("missing Hermitian symmetry")
    wave = (2 * pi / period) * k
    radius = np.linalg.norm(wave, axis=1)
    if np.any(
        abs((wave * v).sum(axis=1)) > 1e-11 * (1 + radius * np.linalg.norm(v, axis=1))
    ):
        raise ValueError("non-solenoidal input")
    omega = 1j * np.cross(wave, v)
    current = 1j * np.cross(wave, omega)
    # Both inverse images are real. Pack each pair into one complex transform.
    packed = np.zeros((n, n, n, 3), complex)
    # Balance the two derivative orders by a characteristic wavenumber.
    scale = max(radius) if band else 1.0
    packed[tuple(k.T)] = omega + 1j * (current / scale)
    field = np.fft.ifftn(packed, axes=(0, 1, 2), norm="forward")
    density = -2 * nu * scale * np.einsum("...i,...i->...", field.real, field.imag)
    coeff = np.fft.fftn(density, norm="forward")
    # Helical projectors on nonzero modes. The zero mode has zero weight.
    unit = omega / np.where(radius > 0, radius, 1)[:, None]
    shells = (k * k).sum(axis=1)
    plus, minus = (
        np.bincount(
            shells, weights=radius**3 * (abs(v + sign * unit) ** 2).sum(axis=1) / 4
        )
        for sign in (1, -1)
    )
    return coeff, {
        "side": n,
        "mean": coeff[0, 0, 0].real,
        "rms": np.linalg.norm(coeff),
        "positive": plus,
        "negative": minus,
        "vorticity_sample_max": np.linalg.norm(field.real, axis=-1).max(),
        "vorticity_sup_bound": np.linalg.norm(omega, axis=1).sum(),
    }


def convolution(modes, nu, side):
    """Independent ordered-pair reference for tiny real solenoidal examples."""
    ref = np.zeros((side,) * 3, complex)
    for p, u in modes.items():
        for q, v in modes.items():
            r = tuple(i + j for i, j in zip(p, q))
            if any(2 * abs(i) >= side for i in r):
                raise ValueError("reference would wrap")
            ref[r] += -2j * nu * np.dot(q, q) * np.dot(np.cross(p, u), v)
    return ref


def controls():
    # Exact transverse solutions depending only on z. Each decays by heat.
    h = {(0, 0, 1): np.array([1, 1j, 0]) / 2}
    mixed = {**h, (0, 0, 4): np.array([1, -1j, 0]) / 16}
    # A source grid carries only the positive z half. Reject an omitted high mode.
    half = np.zeros((3, 12, 12, 7), complex)
    for key, value in mixed.items():
        half[(slice(None), *key)] = value * 12**3
    with np.testing.assert_raises(ValueError):
        solver_modes(half, 3)
    from_half, _ = curvature(solver_modes(half, 4), 1)
    with np.testing.assert_raises(ValueError):
        curvature(h, 1)
    for name, positive in [
        ("beltrami", h),
        ("mixed", mixed),
        ("shear", {(0, 0, 4): np.array([0.5, 0, 0])}),
        (
            "triad",
            {
                (1, 0, 1): 1j * np.array([1, -1, -1]),
                (0, 1, 0): 1j * np.array([0, 0, -1]),
                (1, 1, 1): 1j * np.array([-1, 1, 0]),
                (1, 0, 0): 1j * np.array([0, 1, 0]),
            },
        ),
    ]:
        modes = {
            **positive,
            **{tuple(-np.array(k)): v.conj() for k, v in positive.items()},
        }
        c, d = curvature(modes, 1)
        ref = convolution(modes, 1, d["side"])
        np.testing.assert_allclose(c, ref, atol=1e-12, rtol=1e-12)
        pos, neg = d["positive"].sum(), d["negative"].sum()
        np.testing.assert_allclose(d["mean"], -2 * (pos - neg), atol=1e-12)
        if name == "mixed":
            np.testing.assert_allclose(from_half, c, atol=1e-12)
            with np.testing.assert_raises(ValueError):
                curvature(modes, 1, max_side=16)
            np.testing.assert_allclose(
                [c[0, 0, 5], c[0, 0, -5], pos, neg], [-1.5, -1.5, 1, 1], atol=1e-12
            )
        if name == "shear":
            np.testing.assert_allclose([d["rms"], pos, neg], [0, 16, 16], atol=1e-12)
        print(name, d["side"], d["mean"], d["rms"], pos, neg, np.max(abs(c - ref)))


if __name__ == "__main__":
    controls()
