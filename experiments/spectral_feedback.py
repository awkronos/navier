"""Validation fixture: dealiased Galerkin 2D Navier–Stokes on [0, 2π)^2.

This fixture lifts to a z-independent 3D solution, not a generic 3D solver.
The target is a forced steady Taylor–Green vortex. Fourier gains act on
velocity errors and are equivalently applied to scalar vorticity errors.
"""
import numpy as np


def check_killing_obstruction(n=24):
    """Exact trigonometric witness; the grid check integrates its polynomial."""
    x = 2*np.pi*np.arange(n)/n
    y, z = x[:, None], x[None, :]
    v_x = np.cos(y)*np.cos(z)
    # [u,v] = u⋅∇v − v⋅∇u = (-v_x,0,0).
    pairing = np.mean(-v_x*v_x)
    assert np.isclose(pairing, -0.25)
    print(f"normalized L² pairing of [u,v] with v: {pairing:.8f}")


def run(n=36, dt=0.005, final_time=3.0):
    nu, target_rate, strain = 0.15, 1.3, 1.0
    x = 2*np.pi*np.arange(n)/n
    x, y = x[:, None], x[None, :]
    k = np.fft.fftfreq(n, 1/n)
    kx, ky = k[:, None], k[None, :]
    lap = np.rint(kx*kx + ky*ky)
    keep = (abs(kx) < n/3) & (abs(ky) < n/3) & (lap > 0)
    invlap = np.divide(1, lap, out=np.zeros_like(lap), where=keep)
    ref = 2*np.fft.fft2(np.sin(x)*np.sin(y))*keep
    psi0 = 0.5*np.cos(2*x + y) + 0.35*np.sin(x+3*y) + 0.4*np.cos(y)
    start = ref + lap*np.fft.fft2(psi0)*keep
    gains = np.maximum(0, target_rate - nu*lap)*keep
    proof_floor = np.min((nu*lap+gains)[keep])
    assert np.isclose(proof_floor, target_rate)
    assert np.min((nu*lap)[keep & (gains == 0)]) >= target_rate

    def velocity(w):
        return 1j*ky*invlap*w, -1j*kx*invlap*w

    def advective(w):
        u, v = velocity(w)
        return np.fft.fft2(
            np.fft.ifft2(u).real * np.fft.ifft2(1j*kx*w).real +
            np.fft.ifft2(v).real * np.fft.ifft2(1j*ky*w).real
        )*keep

    def norm(w):
        return np.sqrt(np.sum(invlap*np.abs(w)**2))/n**2

    def relative_power(w, gain):
        return np.sum(gain*invlap*np.abs(w-ref)**2)/n**4

    assert np.max(np.abs(advective(ref)))/n**2 < 1e-12
    assert np.max(np.abs(advective(start)))/n**2 > 1e-2
    u, v = velocity(start)
    assert np.max(np.abs(kx*u+ky*v))/n**2 < 1e-13
    initial = norm(start-ref)
    print(f'n={n} dt={dt}: gain shells={np.unique(lap[gains>0]).astype(int)}; '
          f'forced signed modes={np.count_nonzero(gains)}; floor={proof_floor:.6f}')
    for label, gain in [('off', 0), ('threshold', gains),
                        ('uniform low', (target_rate-nu)*(gains>0))]:
        def rhs(w):
            return -advective(w) - nu*lap*(w-ref) - gain*(w-ref)
        w = start.copy()
        worst_ratio = 0.0
        dt = final_time/round(final_time/dt)
        for j in range(round(final_time/dt)):
            a = rhs(w)
            b = rhs(w+dt*a/2)
            c = rhs(w+dt*b/2)
            d = rhs(w+dt*c)
            w += (dt/6)*(a+2*b+2*c+d)
            envelope = initial*np.exp(-(target_rate-strain)*(j+1)*dt)
            worst_ratio = max(worst_ratio, norm(w-ref)/envelope)
        if label != 'off':
            assert worst_ratio <= 1.000001
        print(f'  {label:11} e0={initial:.8f} e3={norm(w-ref):.8f} '
              f'bound_at_3={envelope:.8f} max_ratio={worst_ratio:.8f} '
              f'trace_gain={np.broadcast_to(gain, lap.shape).sum():.4f} '
              f'initial_power_removed={relative_power(start, gain):.8f}')


if __name__ == "__main__":
    check_killing_obstruction()
    run()
    run(48, 0.0025)
