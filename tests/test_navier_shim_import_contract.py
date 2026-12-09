"""Regression test for the reality-unification shims in scripts/.

When the sibling ~/reality/solvers/navier checkout is absent (as on hosted
ubuntu-latest CI runners), importing scripts/navier_spectral_core.py or
scripts/navier_accel.py must raise ModuleNotFoundError (an ImportError
subclass) rather than raw FileNotFoundError so tests that guard optional
solver availability with `except ImportError` skip cleanly.
"""
from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = ROOT / "scripts"


class NavierShimImportContractTests(unittest.TestCase):
    def _import_in_isolated_home(self, module_name: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as empty_home:
            env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
            env["HOME"] = empty_home
            code = (
                f"import sys; sys.path.insert(0, {str(SCRIPTS_DIR)!r}); "
                f"import {module_name}"
            )
            return subprocess.run(
                [sys.executable, "-I", "-c", code],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )

    def test_navier_spectral_core_raises_module_not_found_when_reality_absent(self) -> None:
        proc = self._import_in_isolated_home("navier_spectral_core")
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("ModuleNotFoundError:", proc.stderr)
        self.assertIn("reality solver checkout absent", proc.stderr)
        self.assertNotIn("FileNotFoundError:", proc.stderr)

    def test_navier_accel_raises_module_not_found_when_reality_absent(self) -> None:
        proc = self._import_in_isolated_home("navier_accel")
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("ModuleNotFoundError:", proc.stderr)
        self.assertIn("reality solver checkout absent", proc.stderr)
        self.assertNotIn("FileNotFoundError:", proc.stderr)


if __name__ == "__main__":
    unittest.main()
