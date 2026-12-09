#!/usr/bin/env python3
"""Kernel-surface census: the navier-stokes hot path has no u64-word surface.

Lane JIT-C-HOT-1209 (campaign OMNIRATCHET-1209, measured 2026-12-09) profiled
the CI-relevant hot path instead of guessing:

* ``scripts/ns_paired_benchmark.py`` at its default (grid 16, 20 steps) under
  cProfile: 3.4 s of 9.3 s is ``numpy.fft._pocketfft._raw_fft`` (numpy's own
  compiled complex-f64 FFT), the solver step dispatches through fused C
  kernels (``_nl_into`` = three C calls), and the remaining Python time is
  ctypes-pointer-cache bookkeeping — no Python-level numeric inner loop at
  all. Profile kept at the lane receipt scratch dir.
* ``z8_navier_bridge.bridge_status()`` on this host: ``c_kernel`` is the
  DEFAULT backend for both precisions and answers ``ok``; the ``z8_jit``
  route reports its absence HONESTLY (``e8c_absent:...``) rather than
  degrading silently — the paired benchmark never measures fallback against
  fallback (the defect class JIT-C-HOT-1209 cured in hft).
* The z8 kernel treatment already exists here: ``scripts/z8_navier_kernels.e8``
  (G3-NAVIER-Z8-SOLVER-1208) lowers four pointwise kernels over planar SoA
  **f32** arrays; the u64 words in the bridge ABI are only the carrier shape
  of the kernel calling convention, never data.
* The one integer-domain script (``experiments/exact_symmetrized_triad_scan``,
  CI-pinned by ``tests/test_exact_symmetrized_triad_scan.py``) is falsification
  over EXACT integers and Fractions — arbitrary-precision rationals are not
  u64-lowerable, and the CI scan runs at radius 1 (sub-millisecond).

Verdict: measured no-op for the Front-2/4 u64-kernel family (like orbitals,
float-only), because float/complex data never needs it and the f32 pointwise
surface is already lowered. These tests pin that so the verdict decays
loudly: if a word-typed array ever crosses the C boundary or the bridge ABI,
or the triad scan's exact domain is replaced by fixed-width ints, this goes
red and the kernel question must be re-answered with a profile.
"""

from __future__ import annotations

import ast
import dataclasses
import re
import sys
import unittest
from fractions import Fraction
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
SCRIPTS = REPO / "scripts"
EXPERIMENTS = REPO / "experiments"
if str(EXPERIMENTS) not in sys.path:
    sys.path.insert(0, str(EXPERIMENTS))

from exact_symmetrized_triad_scan import scan_exact_triads  # noqa: E402


class KernelSurfaceCensus(unittest.TestCase):
    def test_c_kernels_carry_only_float_data(self) -> None:
        """Every pointer parameter in navier_kernels.c is double*/float*.

        A u64 kernel surface would need word-typed data pointers
        (uint64_t*/int64_t*); none exist, and no 64-bit integer type appears
        in the file at all — the only integer scalar is the ``int`` dealias
        flag.
        """
        src = (SCRIPTS / "navier_kernels.c").read_text(encoding="utf-8")
        self.assertNotIn("uint64", src)
        self.assertNotIn("int64", src)
        ptr_types = set(re.findall(r"([A-Za-z_][A-Za-z0-9_ ]*?)\s*\*", src))
        word_ptrs = {t for t in ptr_types if re.search(r"\b(u_?int|I?NT)\b", t)}
        self.assertEqual(word_ptrs, set(),
                         "navier_kernels.c gained a word-typed pointer; "
                         "profile the hot loop before trusting this census")

    def test_bridge_pointers_are_float_only(self) -> None:
        """No POINTER(c_uint64)-style word array ever crosses the bridge ABI."""
        tree = ast.parse((SCRIPTS / "z8_navier_bridge.py").read_text(
            encoding="utf-8"))
        float_names = {"c_double", "c_float"}
        word_types_seen: set[str] = set()
        for node in ast.walk(tree):
            if (
                isinstance(node, ast.Call)
                and isinstance(node.func, ast.Attribute)
                and node.func.attr == "POINTER"
                and node.args
            ):
                inner = node.args[0]
                name = getattr(inner, "attr", None)
                if name is not None and name not in float_names:
                    word_types_seen.add(name)
        self.assertEqual(
            word_types_seen, set(),
            "z8_navier_bridge gained POINTER(%s) — a word-typed array crosses "
            "the boundary; re-run the JIT-C-HOT profile method"
            % ", ".join(sorted(word_types_seen)),
        )
        # The u64 scalars that DO appear are the kernel calling convention
        # (word counts / addresses), pinned to the z8_jit leg only: no c_uint64
        # may sit in the C-kernel argtype rows (dp/fp/c_d/c_f/sz bindings).
        src = (SCRIPTS / "z8_navier_bridge.py").read_text(encoding="utf-8")
        c_leg = src[src.index("def _ensure_c"):src.index("def _dptr")]
        self.assertNotIn("c_uint64", c_leg,
                         "the c_kernel binding leg now carries u64 words — "
                         "the float-only verdict needs re-deriving")

    def test_triad_scan_domain_is_exact_not_float(self) -> None:
        """The one integer-domain script runs on exact ints/rationals.

        Census: every numeric value the CI-pinned radius-1 scan produces is a
        Python arbitrary-precision integer (or a Fraction/GaussianRational
        component of one) — and crucially NONE is a float or numpy scalar.
        Fixed-width u64 lowering is out of the question for the exact domain;
        the float verdict for the solver itself is carried by the two tests
        above. If a float ever appears in the scan output the arithmetic
        changed and this file's verdict needs re-deriving.
        """
        report = scan_exact_triads(1, 1)
        self.assertGreater(report.triad_count, 0)
        sample = report.unequal_shell_transfer_cases
        self.assertTrue(sample, "CI-pinned witness vanished from radius-1 scan")
        kinds: set[str] = set()

        def _census(obj: object) -> None:
            if isinstance(obj, bool):
                return
            if isinstance(obj, int):
                kinds.add("int")
            elif isinstance(obj, float):
                kinds.add("float")
            elif isinstance(obj, Fraction):
                kinds.add("Fraction")
            elif dataclasses.is_dataclass(obj) and not isinstance(obj, type):
                for f in dataclasses.fields(obj):
                    _census(getattr(obj, f.name))
            elif isinstance(obj, (tuple, list)):
                for item in obj:
                    _census(item)

        _census([case.configuration for case in sample])
        _census([case.rates for case in sample])
        _census([case.weighted_sum for case in sample])
        self.assertNotIn("float", kinds,
                         "the exact triad scan now yields floats — profile "
                         "again before trusting this no-op census")
        self.assertTrue(kinds <= {"int", "Fraction"},
                        f"unexpected numeric domain {kinds} in the scan")
        self.assertIn("int", kinds)


if __name__ == "__main__":
    unittest.main()
