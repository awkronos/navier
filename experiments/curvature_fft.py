"""Dealiased spacetime curvature density for finite incompressible snapshots.

Use Fourier series coefficients on a cube of side period. The spectrum is
indexed in FFT order. Each dictionary entry must include its conjugate partner.
Run directly for exact-flow controls. See solver_modes for Reality snapshots.
"""

from itertools import product
from math import pi, sqrt
from typing import Any

import numpy as np

try:
    import scipy.fft as _scipy_fft
except ImportError:
    _scipy_fft = None

_INV_SQRT2 = sqrt(0.5)
_QFT_PLAN_CACHE: dict[tuple[int, int], tuple[np.ndarray, tuple[np.ndarray, ...]]] = {}


def _qft_plan(n: int, sign: int) -> tuple[np.ndarray, tuple[np.ndarray, ...]]:
    key = (n, sign)
    plan = _QFT_PLAN_CACHE.get(key)
    if plan is not None:
        return plan
    bits = n.bit_length() - 1
    if n != 1 << bits:
        raise ValueError("expected a power-of-two QFT register")
    rev = np.array(
        [int(format(i, f"0{bits}b")[::-1], 2) for i in range(n)], dtype=np.intp
    )
    phases = tuple(
        np.exp(sign * 1j * np.pi * np.arange(1 << j) / (1 << j)) for j in range(bits)
    )
    plan = (rev, phases)
    _QFT_PLAN_CACHE[key] = plan
    return plan


def solver_modes(half, cutoff, *, tolerance=1e-12):
    """Convert Reality's unnormalized (3,N,N,N//2+1) rfftn on [0,2π)^3.

    Reject Nyquist modes or unresolved input above tolerance. The caller
    specifies the actual coordinate band, typically (N-1)//3 after dealiasing.
    """
    half = np.asarray(half)
    if half.ndim != 4:
        raise ValueError("expected a vector half spectrum")
    n = half.shape[1]
    nh = n // 2 + 1
    if half.shape != (3, n, n, nh) or not 0 <= cutoff < n / 2:
        raise ValueError("invalid grid or band")
    if not np.isfinite(half).all() or not np.isfinite(tolerance) or tolerance < 0:
        raise ValueError("invalid coefficients or tolerance")
    scaled = half / (n**3)
    signed = (np.arange(n) + n // 2) % n - n // 2
    in_xy = np.abs(signed) <= cutoff
    in_k = np.arange(nh) <= cutoff
    outside_mask = ~(in_xy[:, None, None] & in_xy[None, :, None] & in_k[None, None, :])
    if outside_mask.any() and float(np.max(np.abs(scaled[:, outside_mask]))) > tolerance:
        raise ValueError("source outside declared band")
    idx_xy = np.nonzero(in_xy)[0]
    a_vals = [int(signed[i]) for i in idx_xy]
    k_max = int(cutoff) + 1
    sub = np.ascontiguousarray(
        scaled[:, idx_xy][:, :, idx_xy, :k_max].transpose(1, 2, 3, 0)
    )
    sub_conj = sub.conj()
    modes = {}
    for ii, a in enumerate(a_vals):
        neg_a = -a
        row = sub[ii]
        row_c = sub_conj[ii]
        for jj, b in enumerate(a_vals):
            neg_b = -b
            col = row[jj]
            col_c = row_c[jj]
            modes[a, b, 0] = col[0]
            for k in range(1, k_max):
                modes[a, b, k] = col[k]
                modes[neg_a, neg_b, -k] = col_c[k]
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


def _qft_axis(values, axis, sign):
    """Simulate the normalized radix-2 butterfly of Quantum.QFT.FFT."""
    a = values.swapaxes(0, axis)
    n = len(a)
    rev, phases = _qft_plan(n, sign)
    # Bit-reversed input, then relative phase and Hadamard at each stage.
    a = np.ascontiguousarray(a[rev], dtype=complex)
    tail_ones = (1,) * (a.ndim - 1)
    for j, phase in enumerate(phases):
        half = 1 << j
        pair = a.reshape((-1, 2, half) + a.shape[1:])
        even = pair[:, 0].copy()
        odd = pair[:, 1] * phase.reshape((half,) + tail_ones)
        np.add(even, odd, out=pair[:, 0])
        pair[:, 0] *= _INV_SQRT2
        np.subtract(even, odd, out=pair[:, 1])
        pair[:, 1] *= _INV_SQRT2
    return a.swapaxes(0, axis)


def _series(values, *, synthesis, simulate_qft):
    """Change between Fourier-series coefficients and spatial samples."""
    if not simulate_qft:
        if _scipy_fft is not None:
            fn: Any = _scipy_fft.ifftn if synthesis else _scipy_fft.fftn
            return np.asarray(fn(values, axes=(0, 1, 2), norm="forward"))
        fft = np.fft.ifftn if synthesis else np.fft.fftn
        return fft(values, axes=(0, 1, 2), norm="forward")
    scale = np.sqrt(np.prod(values.shape[:3]))
    for axis in range(3):
        values = _qft_axis(values, axis, 1 if synthesis else -1)
    return values * scale if synthesis else values / scale


def _validated_modes(modes, period):
    k = np.asarray(list(modes))
    v = np.asarray(list(modes.values()), dtype=complex)
    if (
        k.shape != (len(modes), 3)
        or k.dtype.kind != "i"
        or v.shape != k.shape
        or not np.isfinite(v).all()
    ):
        raise ValueError("expected integer triples and finite complex vectors")
    partner = np.asarray([modes.get(tuple(-p), np.zeros(3)) for p in k])
    if not np.allclose(partner, v.conj(), rtol=1e-11, atol=1e-13):
        raise ValueError("missing Hermitian symmetry")
    wave = (2 * pi / period) * k
    radius = np.linalg.norm(wave, axis=1)
    if np.any(
        abs((wave * v).sum(axis=1)) > 1e-11 * (1 + radius * np.linalg.norm(v, axis=1))
    ):
        raise ValueError("non-solenoidal input")
    return k, wave, radius, v


def _momentum(spectrum, out, k, wave, radius, v, nu, tangent):
    """Pressure-minimized residual on the entire padded Fourier grid.

    out reuses the packed input. Read the paired frequencies in slabs to
    avoid a second full conjugate grid. Projection is direction-only.
    """
    n = len(out)
    freq = np.rint(np.fft.fftfreq(n) * n).astype(int)
    neg = (-freq) % n
    out.fill(0)
    if tangent:
        out[tuple(tangent[0].T)] = tangent[3]
    # The packed nonlinear step used a zero-mean velocity. Restore the
    # advection by the spatial mean in the original inertial frame.
    mean = v[radius == 0].sum(axis=0).real
    out[tuple(k.T)] += (nu * radius**2 + 1j * (wave @ mean))[:, None] * v
    occupied = np.zeros(out.shape[:-1], dtype=bool)
    occupied[tuple(k.T)] = np.any(v != 0, axis=1)
    shells = np.zeros(3 * (n // 2) ** 2 + 1)
    peak, peak_mode = 0.0, None
    inside = outside = 0.0
    freq_row = freq[:, None]
    freq_col = freq[None, :]
    freq_yz2 = freq_row * freq_row + freq_col * freq_col
    for i, x in enumerate(freq):
        x_int = int(x)
        shell = x_int * x_int + freq_yz2
        # Fourier series synthesis is sqrt(n³) QFT, analysis QFT†/sqrt(n³).
        # Unpack the real Lamb field, without the imaginary dual channel.
        raw = 0.5 * (spectrum[i] + spectrum[neg[i], neg[:, None], neg].conj())
        dot = x_int * raw[..., 0] + freq_row * raw[..., 1] + freq_col * raw[..., 2]
        scaled_dot = dot / np.maximum(shell, 1)
        slab = out[i]
        slab[..., 0] -= raw[..., 0] - x_int * scaled_dot
        slab[..., 1] -= raw[..., 1] - freq_row * scaled_dot
        slab[..., 2] -= raw[..., 2] - freq_col * scaled_dot
        sr = slab.real
        si = slab.imag
        power = (
            sr[..., 0] * sr[..., 0]
            + si[..., 0] * si[..., 0]
            + sr[..., 1] * sr[..., 1]
            + si[..., 1] * si[..., 1]
            + sr[..., 2] * sr[..., 2]
            + si[..., 2] * si[..., 2]
        )
        occ_i = occupied[i]
        total_p = float(power.sum())
        in_p = float(power[occ_i].sum())
        inside += in_p
        outside += total_p - in_p
        shells += np.bincount(
            shell.ravel(), weights=power.ravel(), minlength=len(shells)
        )
        j, m = np.unravel_index(int(power.argmax()), power.shape)
        if power[j, m] > peak:
            peak = float(power[j, m])
            peak_mode = (x_int, int(freq[j]), int(freq[m]))
    return {
        "coefficients": out,
        "rms": float(np.sqrt(inside + outside)),
        "occupied_rms": float(np.sqrt(inside)),
        "unoccupied_rms": float(np.sqrt(outside)),
        "shell_power": shells,
        "peak_mode": peak_mode,
    }


def _transfer_projection(
    k, wave, radius, v, omega, packed, curl_field, nu, tangent, simulate_qft
):
    """Leray projection followed by the energy/helicity Gram residual.

    For mean-free velocity u, L = u × curl u, F = Λ^(-1/2) P L and
    Y = Λ^(3/2) u, the critical transfer <L,Λu> is <F,Y>.  F is
    orthogonal to both Λ^(1/2)u and Λ^(1/2)curl u.  Project Y away
    from their real span before Cauchy-Schwarz. Only occupied velocity
    modes can pair with Y or these two vectors. Their complement is
    discarded for the paired bounds, but retained for the momentum
    residual. All bounds are floating-point diagnostics.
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
    velocity = _series(packed, synthesis=True, simulate_qft=simulate_qft)
    lamb = np.empty_like(velocity)
    lamb[..., 0] = (
        velocity[..., 1] * curl_field[..., 2] - velocity[..., 2] * curl_field[..., 1]
    )
    lamb[..., 1] = (
        velocity[..., 2] * curl_field[..., 0] - velocity[..., 0] * curl_field[..., 2]
    )
    lamb[..., 2] = (
        velocity[..., 0] * curl_field[..., 1] - velocity[..., 1] * curl_field[..., 0]
    )
    del velocity
    spectrum = _series(lamb, synthesis=False, simulate_qft=simulate_qft)
    combined = spectrum[idx]
    dual = -float(np.vdot(r * u, combined).imag)
    raw = (combined + spectrum[tuple(-k[keep].T)].conj()) / 2
    del lamb
    momentum = (
        None
        if tangent is None
        else _momentum(spectrum, packed, k, wave, radius, v, nu, tangent)
    )
    del spectrum
    unit = wave[keep] / r
    projected = raw - unit * (unit * raw).sum(axis=1, keepdims=True)
    root = np.sqrt(r)
    force = projected / root
    target = r * root * u

    # Work in a real Hilbert space. Normalize columns to make rank tests
    # insensitive to the units of vorticity. Never invert a Gram determinant.
    def vector(z):
        return np.concatenate((z.real.ravel(), z.imag.ravel()))

    def constraints(weight):
        matrix = np.column_stack((vector(weight * u), vector(weight * w)))
        norms = np.linalg.norm(matrix, axis=0)
        matrix /= np.where(norms > 0, norms, 1)
        return matrix, norms

    basis, lengths = constraints(root)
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

    # Undo the critical half-derivative weights to measure the L²
    # curl-span residual D₂. Project in the mean-free Galilean frame.
    physical, _ = constraints(1)
    target_l2 = vector(r**2 * u)
    fit = np.linalg.lstsq(physical, target_l2, rcond=None)[0]
    fitted = physical @ fit
    remainder = target_l2 - fitted
    d2 = np.linalg.norm(remainder) ** 2
    # Keep the measured cancellation error, even near rank loss.
    correction = abs(vector(projected) @ fitted)
    bound_l2 = np.sqrt(d2) * np.linalg.norm(projected) + correction
    modal = remainder.reshape(2, -1, 3)
    local_work = np.einsum("ij,ij->i", modal[0], projected.real)
    local_work += np.einsum("ij,ij->i", modal[1], projected.imag)
    modal_bound = np.abs(local_work).sum() + correction

    # Only mixed helicity triples survive. The signs below label the
    # single (odd multiplicity) helicity, not the repeated one.
    return {
        "enstrophy": B,
        "palinstrophy": Y,
        "stretch": stretch,
        "stretch_projected": float(f @ stretch_residual),
        "stretch_bound": float(norm_f * stretch_norm),
        "curl_span_residual_sq": float(d2),
        "stretch_bound_l2": float(bound_l2),
        "stretch_bound_modal": float(modal_bound),
        "stretch_bound_min": float(min(modal_bound, bound_l2, norm_f * stretch_norm)),
        **({"momentum": momentum} if momentum is not None else {}),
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


def curvature(
    modes,
    nu,
    *,
    period=2 * pi,
    max_side=128,
    transfer=False,
    derivative=None,
    simulate_qft=False,
):
    """Return signed F∧F coefficients and diagnostics for the specified field.

    The companion is the sum of |wavevector|^3 weighted modal energies, with
    opposite helicities counted positively. It detects cancellation in the
    spatial average, including cancellation inside one shell.
    Supply derivative as a mode dictionary to include projection.momentum
    for the unforced equation. Its Fourier coefficients include all new
    frequencies. RMS uses the spatial mean, not the volume integral.
    simulate_qft=True uses a classical unitary circuit simulation on each axis.
    derivative={} tests stationarity. Default None omits this calculation.
    """
    if not modes or not np.isfinite([nu, period]).all() or nu <= 0 or period <= 0:
        raise ValueError("expected modes, positive viscosity and period")
    k, wave, radius, v = _validated_modes(modes, period)
    band = max(abs(int(i)) for i in k.flat)
    # A supplied derivative is a Fourier series, not a finite difference.
    # Empty means identically zero. Never assume a missing derivative is zero.
    tangent = None
    width = 4 * band
    if derivative is not None:
        if not hasattr(derivative, "items"):
            raise ValueError("expected a time derivative mode dictionary")
        tangent = _validated_modes(derivative, period) if len(derivative) else ()
        if tangent:
            width = max(width, 2 * max(abs(int(i)) for i in tangent[0].flat))
    n = 1 << width.bit_length()
    if n > max_side:
        raise ValueError(f"full quadratic spectrum requires side {n}")
    omega = 1j * np.cross(wave, v)
    current = 1j * np.cross(wave, omega)
    # Both inverse images are real. Pack each pair into one complex transform.
    packed = np.zeros((n, n, n, 3), complex)
    # Balance the two derivative orders by a characteristic wavenumber.
    scale = max(radius) if band else 1.0
    packed[tuple(k.T)] = omega + 1j * (current / scale)
    field = _series(packed, synthesis=True, simulate_qft=simulate_qft)
    fr = field.real
    fi = field.imag
    density = (
        -2
        * nu
        * scale
        * (
            fr[..., 0] * fi[..., 0]
            + fr[..., 1] * fi[..., 1]
            + fr[..., 2] * fi[..., 2]
        )
    )
    coeff = _series(density, synthesis=False, simulate_qft=simulate_qft)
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
    if transfer or tangent is not None:
        diagnostics["projection"] = _transfer_projection(
            k, wave, radius, v, omega, packed, field.real, nu, tangent, simulate_qft
        )
        info = diagnostics["projection"]
        info["enstrophy_rate"] = 2 * (info["stretch"] - nu * info["palinstrophy"])
        info.update(
            _shell_geometry(
                plus, minus, period, channels=(info["odd_plus"], info["odd_minus"])
            )
        )
    return coeff, diagnostics


def segment_residual(start, end, dt, nu, *, slopes=None, period=2 * pi, max_side=128):
    """Space-time RMS on a linear or cubic Hermite velocity segment.

    Supply slopes=(start_derivative, end_derivative) in Fourier series
    units for the cubic. Missing modes mean zero. The residual of a
    degree-d velocity has degree at most 2d, so 2d+1 Gauss nodes
    integrate its squared norm exactly up to rounding. This measures
    the interpolant, not the unknown trajectory between samples.
    """
    if not np.isfinite(dt) or dt <= 0 or not start or not end:
        raise ValueError("expected nonempty endpoints and a positive time step")
    if slopes is not None and len(slopes) != 2:
        raise ValueError("expected two endpoint derivatives")
    fields = (start, end) if slopes is None else (start, end, *slopes)
    keys = list(dict.fromkeys(k for field in fields for k in field))
    data = []
    for field in fields:
        if field:
            _validated_modes(field, period)
        data.append(np.asarray([field.get(k, (0, 0, 0)) for k in keys], dtype=complex))
    u, v = data[:2]
    secant = (v - u) / dt
    # Express the cubic as a linear segment plus endpoint slope corrections.
    if slopes is not None:
        a, b = data[2] - secant, data[3] - secant
    nodes, weights = np.polynomial.legendre.leggauss(3 if slopes is None else 7)
    power = 0.0
    for t, weight in zip((nodes + 1) / 2, weights / 2):
        state, rate = (1 - t) * u + t * v, secant
        if slopes is not None:
            state += dt * t * (1 - t) * ((1 - t) * a - t * b)
            rate = secant + (1 - t) * (1 - 3 * t) * a + t * (3 * t - 2) * b
        _, info = curvature(
            dict(zip(keys, state)),
            nu,
            period=period,
            max_side=max_side,
            derivative=dict(zip(keys, rate)),
        )
        power += weight * info["projection"]["momentum"]["rms"] ** 2
        del info
    return {"rms": float(np.sqrt(power)), "integrated_squared": float(dt * power)}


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


def check_momentum(modes, derivative, nu, period, result):
    """Tiny-grid oracle from (u·∇)u, independent of the packed Lamb product."""
    ref = np.zeros_like(result["coefficients"])
    for k, value in derivative.items():
        ref[k] = value
    for p, up in modes.items():
        wave = (2 * pi / period) * np.array(p)
        ref[p] += nu * (wave @ wave) * up
        for q, uq in modes.items():
            k = np.add(p, q)
            term = 1j * (2 * pi / period) * np.dot(up, q) * uq
            if np.any(k):
                term -= k * (k @ term) / (k @ k)
            ref[tuple(k)] += term
    np.testing.assert_allclose(result["coefficients"], ref, atol=2e-11)
    np.testing.assert_allclose(result["rms"], np.linalg.norm(ref), atol=2e-11)
    np.testing.assert_allclose(
        result["shell_power"].sum(), np.linalg.norm(ref) ** 2, atol=2e-11
    )
    for k, v in modes.items():
        if np.any(v):
            ref[k] = 0
    np.testing.assert_allclose(
        result["unoccupied_rms"], np.linalg.norm(ref), atol=2e-11
    )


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
        c, d = curvature(modes, 1, derivative={})
        info = d["projection"]
        check_momentum(modes, {}, 1, 2 * pi, info["momentum"])
        qc, qd = curvature(modes, 1, derivative={}, simulate_qft=True)
        np.testing.assert_allclose(qc, c, atol=1e-11)
        qi = qd["projection"]
        np.testing.assert_allclose(
            qi["momentum"]["coefficients"], info["momentum"]["coefficients"], atol=1e-11
        )
        np.testing.assert_allclose(
            [qi["stretch"], qi["transfer_J"]],
            [info["stretch"], info["transfer_J"]],
            atol=1e-11,
        )
        if abs(info["stretch"]) > info["stretch_bound_min"] + 1e-11:
            raise ArithmeticError("modal stretching bound failed")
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
            print("transfer", {k: v for k, v in info.items() if k != "momentum"})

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
        if name == "triad":
            # Independent 5-point Gauss quadrature for the squared residual.
            end = {k: 0.7 * v for k, v in modes.items() if abs(k[2]) > 0}
            segment = segment_residual(modes, end, 0.5, 1)
            nodes, weights = np.polynomial.legendre.leggauss(5)
            slope = {k: 2 * (end.get(k, 0) - v) for k, v in modes.items()}
            power = 0.0
            for node, weight in zip(nodes, weights):
                state = {k: v + (node + 1) * slope[k] / 4 for k, v in modes.items()}
                _, test = curvature(state, 1, derivative=slope)
                record = test["projection"]["momentum"]
                check_momentum(state, slope, 1, 2 * pi, record)
                power += weight * record["rms"] ** 2 / 4
            np.testing.assert_allclose(segment["integrated_squared"], power, rtol=1e-12)
            cubic = segment_residual(modes, end, 0.5, 1, slopes=(slope, slope))
            np.testing.assert_allclose(cubic["integrated_squared"], power, rtol=1e-12)
            # Exact tangent on occupied modes only leaves the newly created modes.
            residual = info["momentum"]["coefficients"]
            tangent = {k: -residual[k] for k in modes}
            _, test = curvature(modes, 1, derivative=tangent)
            result = test["projection"]["momentum"]
            check_momentum(modes, tangent, 1, 2 * pi, result)
            if result["occupied_rms"] > 1e-11 or result["unoccupied_rms"] < 1e-3:
                raise ArithmeticError("lost out-of-support forcing")
            with np.testing.assert_raises(ValueError):
                curvature(modes, 1, derivative={(1, 0, 0): np.ones(3)})
        if name == "shear":
            # Pure shear (1-t³)u with ν|k|²=1 has residual (1-3t²-t³)u.
            zero = {k: np.zeros(3) for k in modes}
            final = {k: -3 * v for k, v in modes.items()}
            cubic = segment_residual(modes, zero, 1, 1 / 16, slopes=({}, final))
            poly = np.polynomial.Polynomial([1, 0, -3, -1])
            np.testing.assert_allclose(
                cubic["integrated_squared"], (poly**2).integ()(1) / 2, rtol=1e-12
            )
            # Uniform background translation adds a phase derivative.
            mean = np.array([0.0, 0.0, 3.0])
            moving = {**modes, (0, 0, 0): mean}
            tangent = {
                k: -(0.25 * 8**2 + 2j * (mean @ k)) * v for k, v in modes.items()
            }
            _, test = curvature(moving, 0.25, period=pi, derivative=tangent)
            result = test["projection"]["momentum"]
            check_momentum(moving, tangent, 0.25, pi, result)
            np.testing.assert_allclose(result["rms"], 0, atol=1e-12)
            np.testing.assert_allclose([d["rms"], pos, neg], [0, 16, 16], atol=1e-12)
        print(name, d["side"], d["mean"], d["rms"], pos, neg, np.max(abs(c - ref)))


def support_controls():
    """Test the optimal derivative restricted to the initial velocity support."""
    n = 18
    x, y, z = np.meshgrid(*([2 * pi * np.arange(n) / n] * 3), indexing="ij")
    a, b = np.sin(x), np.sin(y)
    for name, field, expected in [
        (
            "Taylor-Green",
            [a * np.cos(y) * np.cos(z), -np.cos(x) * b * np.cos(z), 0 * z],
            {8: 1 / 64},
        ),
        (
            "Madelung",
            [b, a, 4 + np.cos(x) * np.cos(y) + a * b * (np.cos(x) + np.cos(y))],
            {4: 1 / 4, 8: 1 / 4, 10: 1 / 32},
        ),
    ]:
        half = np.fft.rfftn(np.array(field), axes=(1, 2, 3))
        modes = {
            k: v for k, v in solver_modes(half, 2).items() if np.linalg.norm(v) > 1e-12
        }
        projection = curvature(modes, 0.1, derivative={}, simulate_qft=True)[1][
            "projection"
        ]
        stationary = projection["momentum"]
        check_momentum(modes, {}, 0.1, 2 * pi, stationary)
        residual = stationary["coefficients"]
        side = len(residual)
        freq = np.rint(np.fft.fftfreq(side) * side).astype(int)
        full = {
            tuple(freq[list(index)]): -residual[index]
            for index in zip(*np.where(np.linalg.norm(residual, axis=-1) > 1e-12))
        }
        restricted = {k: v for k, v in full.items() if k in modes}
        for rate, target in [(restricted, expected), (full, {})]:
            result = curvature(modes, 0.1, derivative=rate)[1]["projection"]["momentum"]
            check_momentum(modes, rate, 0.1, 2 * pi, result)
            powers = np.zeros_like(result["shell_power"])
            for shell, power in target.items():
                powers[shell] = power
            np.testing.assert_allclose(
                result["shell_power"], powers, rtol=0, atol=1e-12
            )
            np.testing.assert_allclose(
                result["rms"],
                stationary["unoccupied_rms"] if target else 0,
                atol=1e-11,
                rtol=0,
            )
        print(
            name,
            "restricted RMS",
            stationary["unoccupied_rms"],
            "stretch",
            projection["stretch"],
            "bound",
            projection["stretch_bound_min"],
        )


def solver_checks(ns):
    """Compare Reality's dealiased Taylor-Green evolution with the full equation."""
    nu = 0.1

    def initial(n):
        sp = ns.spectral(n)
        return sp, ns.leray(ns.forward(ns.taylor_green_field(n)), sp) * sp.dealias

    def rate(u, sp, cutoff):
        return solver_modes(-ns.nonlinear_hat(u, sp, True) - nu * sp.k2 * u, cutoff)

    print("N cutoff inside outside stretch previous new qft_max_abs_error")
    previous = np.inf
    for n in (12, 18, 24, 36, 48):
        sp, start = initial(n)
        u = ns.evolve(start, sp, nu, 0.005, 100, True)
        cutoff = (n - 1) // 3
        modes = solver_modes(u, cutoff)
        derivative = rate(u, sp, cutoff)
        p, q = (
            curvature(modes, nu, derivative=derivative, simulate_qft=flag)[1][
                "projection"
            ]
            for flag in (False, True)
        )
        r = p["momentum"]["coefficients"]
        error = np.max(abs(q["momentum"]["coefficients"] - r))
        np.testing.assert_allclose([error, q["stretch"] - p["stretch"]], 0, atol=1e-11)
        # Test the declared solver band independently of floating-point support.
        j = np.minimum(np.arange(len(r)), len(r) - np.arange(len(r))) <= cutoff
        mask = j[:, None, None] & j[None, :, None] & j[None, None, :]
        inside, outside = np.linalg.norm(r[mask]), np.linalg.norm(r[~mask])
        if not (inside < 1e-11 and outside < previous):
            raise ArithmeticError(f"unexpected residual at N={n}: {inside}, {outside}")
        previous = outside
        print(
            n,
            cutoff,
            inside,
            outside,
            p["stretch"],
            p["stretch_bound"],
            p["stretch_bound_min"],
            error,
            flush=True,
        )

    n = 24
    cutoff = (n - 1) // 3
    sp, start = initial(n)
    dt = 0.0005
    print("time width linear_RMS cubic_RMS")
    state = start
    last = 0
    samples = {}
    widths = (40, 20, 10, 5, 2, 1)
    for tick in sorted(1000 + sign * w for w in widths for sign in (-1, 1)):
        state = ns.evolve(state, sp, nu, dt, tick - last, True)
        samples[tick] = solver_modes(state, cutoff), rate(state, sp, cutoff)
        last = tick
    for w in widths:
        a, da = samples[1000 - w]
        b, db = samples[1000 + w]
        width = 2 * dt * w
        linear = segment_residual(a, b, width, nu)["rms"]
        cubic = segment_residual(a, b, width, nu, slopes=(da, db))["rms"]
        if not (0 < cubic < linear < np.inf):
            raise ArithmeticError(f"unexpected reconstruction at width {width}")
        print(0.5, width, linear, cubic, flush=True)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--reality",
        action="store_true",
        help="run solver sweeps with Reality's solvers/navier on PYTHONPATH",
    )
    args = parser.parse_args()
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
    support_controls()
    if args.reality:
        import navier_spectral_core

        solver_checks(navier_spectral_core)
