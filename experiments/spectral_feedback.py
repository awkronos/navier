"""Validation fixture: dealiased Galerkin 2D Navier–Stokes on [0, 2π)^2.

This fixture lifts to a z-independent 3D solution, not a generic 3D solver.
The target is a forced steady Taylor–Green vortex. Fourier gains act on
velocity errors and are equivalently applied to scalar vorticity errors.
"""
from typing import Any

import numpy as np

try:
    import scipy.fft as _scipy_fft
except ImportError:
    _scipy_fft = None


def check_killing_obstruction(n=24):
    """Exact trigonometric witness; the grid check integrates its polynomial."""
    x = 2 * np.pi * np.arange(n) / n
    y, z = x[:, None], x[None, :]
    v_x = np.cos(y) * np.cos(z)
    # [u,v] = u⋅∇v − v⋅∇u = (-v_x,0,0).
    pairing = np.mean(-v_x * v_x)
    assert np.isclose(pairing, -0.25)
    print(f"normalized L² pairing of [u,v] with v: {pairing:.8f}")


def _rfft2_fast(arr: np.ndarray, *, overwrite: bool = True) -> np.ndarray:
    if _scipy_fft is not None:
        fn: Any = _scipy_fft.rfft2
        return np.asarray(fn(arr, overwrite_x=overwrite))
    return np.fft.rfft2(arr)


def _irfft2_fast(arr: np.ndarray, s: tuple[int, int]) -> np.ndarray:
    if _scipy_fft is not None:
        fn: Any = _scipy_fft.irfft2
        return np.asarray(fn(arr, s=s, overwrite_x=True))
    return np.fft.irfft2(arr, s=s)


def run(n=36, dt=0.005, final_time=3.0):
    nu, target_rate, strain = 0.15, 1.3, 1.0
    x = 2 * np.pi * np.arange(n) / n
    x, y = x[:, None], x[None, :]
    k = np.fft.fftfreq(n, 1 / n)
    kr = np.fft.rfftfreq(n, 1 / n)
    nh = kr.shape[0]
    kx, ky = np.broadcast_arrays(k[:, None], kr[None, :])
    lap = np.rint(kx * kx + ky * ky)
    keep = (np.abs(kx) < n / 3) & (np.abs(ky) < n / 3) & (lap > 0)
    keep_f = keep.astype(np.float64)
    invlap = np.divide(1.0, lap, out=np.zeros_like(lap), where=keep)

    # Hermitian multiplicity for summing full-spectrum norms over rfft2 half-plane.
    rfft_mult = np.full(nh, 2.0, dtype=np.float64)
    rfft_mult[0] = 1.0
    if n % 2 == 0:
        rfft_mult[-1] = 1.0
    weight_2d = np.broadcast_to(rfft_mult[None, :], (n, nh))
    norm_weight = np.ascontiguousarray(weight_2d * invlap)

    ref = np.ascontiguousarray(2.0 * _rfft2_fast(np.sin(x) * np.sin(y), overwrite=False) * keep_f)
    psi0 = 0.5 * np.cos(2 * x + y) + 0.35 * np.sin(x + 3 * y) + 0.4 * np.cos(y)
    start = np.ascontiguousarray(ref + lap * _rfft2_fast(psi0, overwrite=False) * keep_f)
    gains = np.maximum(0.0, target_rate - nu * lap) * keep_f
    proof_floor = float(np.min((nu * lap + gains)[keep]))
    assert np.isclose(proof_floor, target_rate)
    assert float(np.min((nu * lap)[keep & (gains == 0)])) >= target_rate

    coeffs = np.ascontiguousarray(
        np.stack([1j * ky * invlap, -1j * kx * invlap, 1j * kx, 1j * ky])
    )
    spec_buf = np.empty((4, n, nh), dtype=np.complex128)
    phys_prod = np.empty((n, n), dtype=np.float64)
    phys_tmp = np.empty((n, n), dtype=np.float64)
    w_tmp = np.empty((n, nh), dtype=np.complex128)
    err_buf = np.empty((n, nh), dtype=np.complex128)
    inv_n2 = 1.0 / (n * n)
    inv_n4 = inv_n2 * inv_n2
    shape_2d = (n, n)

    def velocity(w):
        return coeffs[0] * w, coeffs[1] * w

    def advective(w):
        np.multiply(coeffs, w, out=spec_buf)
        phys = _irfft2_fast(spec_buf, shape_2d)
        np.multiply(phys[0], phys[2], out=phys_prod)
        np.multiply(phys[1], phys[3], out=phys_tmp)
        np.add(phys_prod, phys_tmp, out=phys_prod)
        out = _rfft2_fast(phys_prod)
        out *= keep_f
        return out

    def norm(w):
        re = w.real
        im = w.imag
        return float(np.sqrt(np.sum(norm_weight * (re * re + im * im)))) * inv_n2

    def relative_power(w, gain):
        np.subtract(w, ref, out=err_buf)
        re = err_buf.real
        im = err_buf.imag
        return float(np.sum(gain * norm_weight * (re * re + im * im))) * inv_n4

    assert float(np.max(np.abs(advective(ref)))) * inv_n2 < 1e-12
    assert float(np.max(np.abs(advective(start)))) * inv_n2 > 1e-2
    u, v = velocity(start)
    assert float(np.max(np.abs(kx * u + ky * v))) * inv_n2 < 1e-13
    initial = norm(start - ref)
    forced_modes = int(np.sum(weight_2d[gains > 0]))
    print(f'n={n} dt={dt}: gain shells={np.unique(lap[gains > 0]).astype(int)}; '
          f'forced signed modes={forced_modes}; floor={proof_floor:.6f}')

    steps = round(final_time / dt)
    dt = final_time / steps
    half_dt = 0.5 * dt
    sixth_dt = dt / 6.0
    envelopes = initial * np.exp(-(target_rate - strain) * dt * np.arange(1, steps + 1))

    for label, gain in [('off', 0.0), ('threshold', gains),
                        ('uniform low', (target_rate - nu) * (gains > 0))]:
        damp = np.ascontiguousarray((nu * lap + gain) * keep_f)
        trace_gain = float(np.sum(np.broadcast_to(gain, (n, nh)) * weight_2d))

        def rhs(w):
            np.multiply(coeffs, w, out=spec_buf)
            phys = _irfft2_fast(spec_buf, shape_2d)
            np.multiply(phys[0], phys[2], out=phys_prod)
            np.multiply(phys[1], phys[3], out=phys_tmp)
            np.add(phys_prod, phys_tmp, out=phys_prod)
            adv = _rfft2_fast(phys_prod)
            adv *= -keep_f
            np.subtract(w, ref, out=err_buf)
            np.multiply(err_buf, damp, out=err_buf)
            adv -= err_buf
            return adv

        w = start.copy()
        worst_ratio = 0.0
        for j in range(steps):
            a = rhs(w)
            np.multiply(a, half_dt, out=w_tmp)
            w_tmp += w
            b = rhs(w_tmp)
            np.multiply(b, half_dt, out=w_tmp)
            w_tmp += w
            c = rhs(w_tmp)
            np.multiply(c, dt, out=w_tmp)
            w_tmp += w
            d = rhs(w_tmp)
            b += c
            b *= 2.0
            a += b
            a += d
            a *= sixth_dt
            w += a
            np.subtract(w, ref, out=err_buf)
            re = err_buf.real
            im = err_buf.imag
            err_norm = float(np.sqrt(np.sum(norm_weight * (re * re + im * im)))) * inv_n2
            ratio = err_norm / float(envelopes[j])
            if ratio > worst_ratio:
                worst_ratio = ratio
        envelope = float(envelopes[-1])
        if label != 'off':
            assert worst_ratio <= 1.000001
        print(f'  {label:11} e0={initial:.8f} e3={norm(w - ref):.8f} '
              f'bound_at_3={envelope:.8f} max_ratio={worst_ratio:.8f} '
              f'trace_gain={trace_gain:.4f} '
              f'initial_power_removed={relative_power(start, gain):.8f}')


if __name__ == "__main__":
    check_killing_obstruction()
    run()
    run(48, 0.0025)
