"""Admit or refine a Voronoi observation; never infer a vortex singularity."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

import numpy as np


@dataclass(frozen=True, slots=True)
class VortexMask:
    threshold: float
    atlas_ref: str
    lo: np.ndarray
    hi: np.ndarray
    above: np.ndarray
    below_or_equal: np.ndarray
    uncertain: np.ndarray
    needs_better_sensor: np.ndarray


def guard_vorticity(
    observed: np.ndarray,
    radius_bound: np.ndarray | float,
    lipschitz_bound: np.ndarray | float,
    measurement_bound: np.ndarray | float,
    threshold: float,
    *, atlas_ref: str,
) -> VortexMask:
    """Run the Lean-supported interval test, using outward-rounded arithmetic.

    Inputs are admitted numerical bounds, not inferred from the sampled field.
    A 3D producer may pass norm-vorticity; a 2D producer may pass signed omega.
    """
    if not atlas_ref:
        raise ValueError("require an atlas/ordering revision")
    v, r, lip, e = np.broadcast_arrays(
        *[np.asarray(a, dtype=np.float64) for a in
          (observed, radius_bound, lipschitz_bound, measurement_bound)]
    )
    if not np.isfinite(threshold) or any(not np.all(np.isfinite(a)) for a in (v,r,lip,e)):
        raise ValueError("require finite observations and bounds")
    if np.any(r < 0) or np.any(lip < 0) or np.any(e < 0):
        raise ValueError("radius, Lipschitz and measurement caps must be nonnegative")
    with np.errstate(over="ignore", under="ignore"):
        p = np.where((r == 0) | (lip == 0), 0, np.nextafter(r*lip, np.inf))
        total = np.where(p == 0, e, np.where(e == 0, p, np.nextafter(p+e, np.inf)))
        lo = np.where(total == 0, v, np.nextafter(v-total, -np.inf))
        hi = np.where(total == 0, v, np.nextafter(v+total, np.inf))
        # The nextafter is downward, so a flagged equality/overlap is conservative.
        distance_lower = np.maximum(0, np.nextafter(np.abs(v-threshold), -np.inf))
    above = lo > threshold
    below = hi <= threshold
    uncertain = ~(above | below)
    return VortexMask(threshold, atlas_ref, lo, hi, above, below, uncertain,
                      uncertain & (distance_lower <= e))


def compare_masks(before: VortexMask, after: VortexMask) -> dict[str, np.ndarray]:
    """Classify crossings of the selected threshold; not connected components."""
    if (before.above.shape != after.above.shape or
            before.atlas_ref != after.atlas_ref or before.threshold != after.threshold):
        raise ValueError("require identical cells and persistent IDs before comparing")
    return {
        "certified_exit": before.above & after.below_or_equal,
        "possible_exit": ~before.below_or_equal & ~after.above,
        "certified_entry": before.below_or_equal & after.above,
        "possible_entry": ~before.above & ~after.below_or_equal,
    }


def remap_pair(
    total: Fraction,
    a: tuple[Fraction, Fraction],
    b: tuple[Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction]:
    """Conservative minimax two-cell remap; the new measured limits are required.

    Returns the two midpoint estimates and the common worst-case error radius.
    It does not reconstruct a new diagonal from old total circulation.
    """
    if a[0] > a[1] or b[0] > b[1]:
        raise ValueError("invalid local enclosure")
    lo = max(a[0], total-b[1])
    hi = min(a[1], total-b[0])
    if lo > hi:
        raise ValueError("new-cell enclosures disagree with the known total")
    x = (lo+hi)/2
    return x, total-x, (hi-lo)/2
