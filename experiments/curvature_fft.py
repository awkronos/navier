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


def _shell_geometry(plus, minus, period, *, channels=None):
    """M/(S G) from the two helical H^(3/2) shell energies.

    For each sign with H^(1/2) weights m, let A,B,C be the moments
    of orders 0,1,2 in radius. Compute D = AC - B² by centering.
    Project curl u off u in H^(1/2) before Hölder. The squared
    residual times S is the Gram determinant of the constraints.
    This cancels the denominator of the target projection, giving
    |transfer|² <= 4 K^6 M for the H^(1/2) -> L³ constant K,
    M = C_minus D_plus + C_plus D_minus (Cauchy-Binet).
    """
    r = (2 * pi / period) * np.sqrt(np.arange(1, len(plus)))

    def moments(shell):
        weights = shell[1:] / r**2
        a = weights.sum()
        center = (weights @ r) / a if a else 0.0
        return a, a * center, shell[1:].sum(), a * (weights @ ((r - center) ** 2))

    a, b, c, d = moments(plus)
    x, y, z, e = moments(minus)
    S, G = a + x, c + z
    if not S or not G:
        return {
            "shell_cost": 0.0,
            "growth_cost": 0.0,
            "lift": None,
            "discriminant": 0.0,
            "S": float(S),
            "G": float(G),
        }

    # Equal-norm quaternion pair in S^7. The first quaternion records
    # dissipation fractions. The second splits coherent and dispersed
    # parts of each sign. Missing signs contribute two zeros.
    q = np.sqrt([c / G, z / G, 0.0, 0.0])

    def component(first, second, spread):
        if not second:
            return 0.0, 0.0
        scale = np.sqrt(S) * np.sqrt(second)
        return first / scale, np.sqrt(spread) / scale

    u, v = component(b, c, d)
    w, f = component(y, z, e)
    p = np.array([u, w, v, f])
    # 4M/(S G²) = (1-beta²)(1-eta²) - (theta-beta*eta)²
    # with beta=q0*p0+q1*p1, eta=q0*p0-q1*p1, theta=q0²-q1².
    # Avoid subtracting close terms at the boundary. With Sobolev
    # constant K, |transfer|/G <= K^3 sqrt(S * delta). The unit lift
    # omits both scales and cannot distinguish v from -v.
    delta = 4 * (q[0] * q[1]) ** 2 * (v * v + f * f)
    # Rescaling u+ and u- independently bounds the odd channels in an
    # ellipse with squared axes proportional to C+ D- and C- D+.
    # Retain only positive channels for a one-sided growth diagnostic.
    active = delta
    if channels is not None:
        plus_odd, minus_odd = channels
        active = (
            4
            * (q[0] * q[1]) ** 2
            * ((f * f if plus_odd > 0 else 0.0) + (v * v if minus_odd > 0 else 0.0))
            if plus_odd + minus_odd > 0
            else 0.0
        )
    return {
        "growth_cost": float(G * active / 4),
        "shell_cost": float(G * delta / 4),
        "lift": (np.concatenate((q, p)) / np.sqrt(2)).tolist(),
        "discriminant": float(delta),
        "S": float(S),
        "G": float(G),
    }


def _transfer_projection(k, wave, radius, v, omega, packed, curl_field):
    """Leray projection followed by the energy/helicity Gram residual.

    For mean-free velocity u, L = u × curl u, F = Λ^(-1/2) P L and
    Y = Λ^(3/2) u, the critical transfer <L,Λu> is <F,Y>.  F is
    orthogonal to both Λ^(1/2)u and Λ^(1/2)curl u.  Project Y away
    from their real span before Cauchy-Schwarz. Only occupied velocity
    modes can pair with Y or these two vectors. Their complement is
    discarded in F as well. This is a floating-point diagnostic.
    """
    keep = (radius > 0) & np.any(v != 0, axis=1)
    idx = tuple(k[keep].T)
    r = radius[keep, None]
    u = v[keep]
    w = omega[keep]
    # Reuse the dealiased transform buffer. Subtract mean by Galilean shift.
    packed.fill(0)
    # J = curl / Λ is an involution. Pack u + iJu into the same FFT
    # pair. Integrating the complex volume det(Λu, u+iJu, curl u)
    # yields tau(u) - i tau(Ju) since curl(Ju)=Λu and ΛJu=curl u.
    packed[idx] = u + 1j * w / r
    velocity = np.fft.ifftn(packed, axes=(0, 1, 2), norm="forward")
    lamb = np.cross(velocity, curl_field)
    del velocity
    spectrum = np.fft.fftn(lamb, axes=(0, 1, 2), norm="forward")
    combined = spectrum[idx]
    dual = -float(np.vdot(r * u, combined).imag)
    raw = (combined + spectrum[tuple(-k[keep].T)].conj()) / 2
    del spectrum, lamb
    unit = wave[keep] / r
    projected = raw - unit * (unit * raw).sum(axis=1, keepdims=True)
    root = np.sqrt(r)
    force = projected / root
    target = r * root * u

    # Work in a real Hilbert space. Normalize columns to make rank tests
    # insensitive to the units of vorticity. Never invert a Gram determinant.
    def vector(z):
        return np.concatenate((z.real.ravel(), z.imag.ravel()))

    basis = np.column_stack((vector(root * u), vector(root * w)))
    lengths = np.linalg.norm(basis, axis=0)
    basis /= np.where(lengths > 0, lengths, 1)
    y = vector(target)
    # One factorization for the critical and enstrophy pairings.
    # On signed curl eigenvalue s these targets weight the first
    # constraint by |s| and s² respectively. Their zeros differ.
    targets = np.column_stack((y, vector(r * target)))
    amplitudes, _, rank, _ = np.linalg.lstsq(basis, targets, rcond=None)
    residual, stretch_residual = (targets - basis @ amplitudes).T
    f = vector(force)
    norm_y = np.linalg.norm(y)
    norm_f = np.linalg.norm(f)
    norm_r = np.linalg.norm(residual)
    tau = float(f @ y)
    stretch = float(f @ targets[:, 1])
    stretch_norm = np.linalg.norm(stretch_residual)
    # Stable Gram volume instead of subtracting near-equal moments.
    # G = lengths[1]². The remaining variance is 1 - eta².
    ortho = basis[:, 1] - (basis[:, 0] @ basis[:, 1]) * basis[:, 0]
    sine = np.linalg.norm(ortho)
    gram = float(np.prod(lengths) * sine * stretch_norm)
    B = float(np.vdot(w, w).real)
    Y = float(np.vdot(r * w, r * w).real)
    G = lengths[1] ** 2
    ratio = B * Y / G**2 if G else None
    # For a common tensor Sobolev constant K, multiply the minimum
    # by K³ for the coefficient in |stretch| <= C G^(3/2).
    coeff = (
        min(1 / (3 * np.sqrt(3)), sine**2 / np.sqrt(3), gram / lengths[1] ** 3)
        if G
        else 0.0
    )

    # Only mixed helicity triples survive. The signs below label the
    # single (odd multiplicity) helicity, not the repeated one.
    return {
        "enstrophy": B,
        "palinstrophy": Y,
        "stretch": stretch,
        "stretch_projected": float(f @ stretch_residual),
        "stretch_bound": float(norm_f * stretch_norm),
        "stretch_gram_volume": gram,
        "stretch_coefficient_over_K3": float(coeff),
        "interpolation_ratio": float(ratio) if G else None,
        "transfer": tau,
        "transfer_J": dual,
        "odd_plus": (tau + dual) / 2,
        "odd_minus": (tau - dual) / 2,
        "transfer_residual": float(f @ residual),
        "transfer_before_gram": float(norm_f * norm_y),
        "transfer_bound": float(norm_f * norm_r),
        "projected_force": float(norm_f * norm_r / norm_y) if norm_y else 0.0,
        "constraint_rank": int(rank),
        "cancellation_error": float(np.linalg.norm(basis.T @ f)),
    }


def curvature(modes, nu, *, period=2 * pi, max_side=128, transfer=False):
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
    diagnostics = {
        "side": n,
        "mean": coeff[0, 0, 0].real,
        "rms": np.linalg.norm(coeff),
        "positive": plus,
        "negative": minus,
        "vorticity_sample_max": np.linalg.norm(field.real, axis=-1).max(),
        "vorticity_sup_bound": np.linalg.norm(omega, axis=1).sum(),
    }
    if transfer:
        diagnostics["projection"] = _transfer_projection(
            k, wave, radius, v, omega, packed, field.real
        )
        info = diagnostics["projection"]
        info["enstrophy_rate"] = 2 * (info["stretch"] - nu * info["palinstrophy"])
        info.update(
            _shell_geometry(
                plus, minus, period, channels=(info["odd_plus"], info["odd_minus"])
            )
        )
    return coeff, diagnostics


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
    # A pure sign with three radii can produce enstrophy despite zero
    # critical transfer. Choose orientation for positive stretching.
    a = 1j / np.sqrt(2)
    b = 1j / np.sqrt(3)
    pure = {
        (1, 0, 0): np.array([0, 1, 1j]),
        (0, 1, 1): np.array([1, a, -a]),
        (1, 1, 1): np.array([1 + b, -1 + b, -2 * b]),
    }
    for name, positive in [
        ("pure", pure),
        ("constant", {(0, 0, 0): np.array([1.0, 2.0, 3.0])}),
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
        c, d = curvature(modes, 1, transfer=True)
        info = d["projection"]
        transfer = info["transfer"]
        if info["lift"] is not None:
            q, p = (np.sqrt(2) * np.asarray(info["lift"])).reshape(2, 4)
            beta = q @ p
            eta = q[0] * p[0] - q[1] * p[1]
            theta = q[0] ** 2 - q[1] ** 2
            np.testing.assert_allclose([q @ q, p @ p], 1, atol=1e-13, rtol=0)
            np.testing.assert_allclose(
                info["discriminant"],
                (1 - beta**2) * (1 - eta**2) - (theta - beta * eta) ** 2,
                atol=1e-13,
                rtol=0,
            )
        elif info["G"] != 0:
            raise ArithmeticError("missing nonzero lift")
        if name in ("constant", "beltrami"):
            np.testing.assert_allclose(info["shell_cost"], 0, atol=1e-13)
        if (
            not 0
            <= info["shell_cost"]
            <= min(d["positive"].sum(), d["negative"].sum()) + 1e-11
        ):
            raise ArithmeticError("minority helicity bound failed")
        # Reference the actual signed transfer via independent ordered pairs.
        ref_transfer = ref_stretch = 0j
        for p, up in modes.items():
            for q, uq in modes.items():
                key = tuple(np.add(p, q))
                if key in modes:
                    pair = np.vdot(modes[key], np.cross(up, 1j * np.cross(q, uq)))
                    ref_transfer += np.linalg.norm(key) * pair
                    ref_stretch += np.dot(key, key) * pair
        np.testing.assert_allclose(
            [info["stretch"], info["stretch_projected"]], ref_stretch.real, atol=1e-11
        )
        if abs(info["stretch"]) > info["stretch_bound"] + 1e-11:
            raise ArithmeticError("stretch projection failed")
        if name == "pure":
            np.testing.assert_allclose([transfer, d["negative"].sum()], 0, atol=1e-11)
            exact = 2 - 2 * np.sqrt(3) + 2 * np.sqrt(6) / 3
            np.testing.assert_allclose(
                [info["stretch"], info["enstrophy"], info["palinstrophy"]],
                [exact, 36, 92],
                atol=1e-11,
                rtol=1e-12,
            )
            # At viscosity 1/600 these two fields have opposite rates.
            for sign in (-1, 1):
                _, test = curvature(
                    {k: sign * v for k, v in modes.items()}, 1 / 600, transfer=True
                )
                record = test["projection"]
                np.testing.assert_allclose(record["lift"], info["lift"], atol=1e-12)
                np.testing.assert_allclose(
                    record["enstrophy_rate"], 2 * (sign * exact - 92 / 600), atol=1e-11
                )
                if sign * record["enstrophy_rate"] <= 0:
                    raise ArithmeticError("pure sign stretching control lost")
        np.testing.assert_allclose(
            [transfer, info["transfer_residual"], info["cancellation_error"]],
            [ref_transfer.real, ref_transfer.real, 0],
            atol=1e-11,
        )
        if (
            not abs(transfer)
            <= info["transfer_bound"] + 1e-11
            <= info["transfer_before_gram"] + 2e-11
        ):
            raise ArithmeticError("projection inequality failed")
        if name == "beltrami" and info["constraint_rank"] != 1:
            raise ArithmeticError("lost the singular Gram case")
        if name == "triad":
            # Break reflection symmetry for a nontrivial parity control.
            perturbed = {k: v.copy() for k, v in modes.items()}
            perturbed[1, 0, 1] = perturbed[1, 0, 1] + np.array([1.0, 0.0, -1.0])
            perturbed[-1, 0, -1] = perturbed[1, 0, 1].conj()
            _, base = curvature(perturbed, 1, transfer=True)
            parity = base["projection"]
            if abs(parity["transfer_J"]) < 1e-9:
                raise ArithmeticError("degenerate parity test")
            for a, b in [*product((-1, 1), repeat=2), (2, -3), (0, 1), (1, 0)]:
                rotated = {
                    k: ((a + b) * v + (a - b) * 1j * np.cross(k, v) / np.linalg.norm(k))
                    / 2
                    for k, v in perturbed.items()
                }
                _, out = curvature(rotated, 1, transfer=True)
                test = out["projection"]
                if abs(a) == abs(b) == 1:
                    np.testing.assert_allclose(test["lift"], parity["lift"], atol=1e-12)
                if not 0 <= test["growth_cost"] <= test["shell_cost"] + 1e-12:
                    raise ArithmeticError("growth envelope exceeded")
                if (a, b) == (1, -1) and not 0 < test["growth_cost"] < test[
                    "shell_cost"
                ]:
                    raise ArithmeticError("opposing channel did not tighten cost")
                np.testing.assert_allclose(
                    test["transfer"],
                    a * b * b * parity["odd_plus"] + b * a * a * parity["odd_minus"],
                    atol=1e-11,
                    rtol=1e-12,
                )
            print("parity", parity)
            _, flipped = curvature({k: -v for k, v in modes.items()}, 1, transfer=True)
            opposite = flipped["projection"]
            np.testing.assert_allclose(opposite["lift"], info["lift"])
            np.testing.assert_allclose(opposite["transfer"], -transfer)
            if not info["shell_cost"] > 0:
                raise ArithmeticError("mixed radial spread missing")
            if (
                abs(transfer) < 1e-8
                or info["transfer_bound"] >= info["transfer_before_gram"]
            ):
                raise ArithmeticError("missing nontrivial reduction")
            shifted = {**modes, (0, 0, 0): np.array([3.0, -1.0, 4.0])}
            for data, period, scale in ((shifted, 2 * np.pi, 1), (modes, np.pi, 2)):
                _, test = curvature(data, 1, period=period, transfer=True)
                for key, power in (
                    ("transfer", 2),
                    ("transfer_bound", 2),
                    ("projected_force", 0.5),
                    ("shell_cost", 3),
                    ("stretch", 3),
                    ("stretch_gram_volume", 4.5),
                    ("interpolation_ratio", 0),
                    ("stretch_coefficient_over_K3", 0),
                    ("S", 1),
                    ("G", 3),
                    ("discriminant", 0),
                    ("lift", 0),
                ):
                    np.testing.assert_allclose(
                        test["projection"][key], info[key] * scale**power, rtol=1e-11
                    )
            plain, original = curvature(modes, 1)
            np.testing.assert_allclose(plain, c, atol=1e-12)
            if "projection" in original:
                raise ArithmeticError("projection must be opt-in")
            print("transfer", info)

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
    # Unit weights at signed radii 1, 2, -1 give M=1, S=3, G=6.
    pair = np.array([0.0, 1.0, 0.0, 0.0, 4.0])
    single = np.array([0.0, 1.0, 0.0, 0.0, 0.0])
    for first, second in ((pair, single), (single, pair)):
        np.testing.assert_allclose(
            _shell_geometry(first, second, 2 * pi)["shell_cost"], 1 / 18
        )
    np.testing.assert_allclose(_shell_geometry(single, single, 2 * pi)["shell_cost"], 0)
    np.testing.assert_allclose(
        _shell_geometry(pair, single * 0, 2 * pi)["shell_cost"], 0
    )
    controls()
