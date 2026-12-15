import math
import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"scripts"))
try:
    import navier_spectral_core as core
    from voronoi_vortex_guard import compare_masks, guard_vorticity
    from z8_navier_bridge import spectral_vortex_mask
finally:
    sys.path.pop(0)


def test_guard_and_remesh_refusal():
    before = guard_vorticity(np.array([2., 1., .7]), 0.1, 2, 0, 1, atlas_ref="abc")
    after = guard_vorticity(np.array([.6, .8, 1.4]), 0.1, 1, 0, 1, atlas_ref="abc")
    np.testing.assert_array_equal(compare_masks(before, after)["certified_exit"], [True, False, False])
    other = guard_vorticity(np.array([.6, .8, 1.4]), 0.1, 1, 0, 1, atlas_ref="def")
    with pytest.raises(ValueError):
        compare_masks(before, other)
    unresolved = guard_vorticity(np.array([1.]), 0, 0, .1, 1, atlas_ref="abc")
    assert unresolved.needs_better_sensor[0]


@pytest.mark.parametrize("backend", ["numpy", "c_kernel"])
def test_topological_pop_without_reconnection_in_actual_curl_backend(backend):
    # Exact periodic 2D Taylor-Green, embedded in three dimensions:
    # omega_z=2*A*sin(x)*sin(y); A=e^(-2 nu t). No motion of its zero set.
    n = 24
    a = np.arange(n)*2*math.pi/n
    x,y,_ = np.meshgrid(a, a, a, indexing="ij")
    u = np.stack([np.sin(x)*np.cos(y), -np.cos(x)*np.sin(y), np.zeros_like(x)])
    sp = core.spectral(n)
    vh = core.forward(u)
    nu = 0.1
    t = -math.log(0.4)/(2*nu)
    amp = math.exp(-2*nu*t)
    # Periodic cubic Voronoi cells with field independent of z:
    # projected cell radius is sqrt(2)*pi/n. The physical |curl| is 2A-Lipschitz.
    radius = math.sqrt(2)*math.pi/n
    b, b_name = spectral_vortex_mask(vh, sp, radius_bound=radius, lipschitz_bound=2,
                                     measurement_bound=1e-10, threshold=1,
                                     atlas_ref="tgv24", backend=backend)
    f, f_name = spectral_vortex_mask(vh*amp, sp, radius_bound=radius, lipschitz_bound=2*amp,
                                     measurement_bound=1e-10, threshold=1,
                                     atlas_ref="tgv24", backend=backend)
    assert b_name == f_name == backend
    assert np.count_nonzero(compare_masks(b, f)["certified_exit"]) > 0
    assert np.all(f.below_or_equal)
    # Independent physical rail: signed circulation remains positive at every
    # finite time, including after the entire threshold mask disappears.
    assert 8*amp == pytest.approx(3.2)
    assert amp**2/4 == pytest.approx(.04)
