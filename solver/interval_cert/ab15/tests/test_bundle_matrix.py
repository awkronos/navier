"""Witness-loop closure test: directory intake of candidate bundles.

Lane NUMCLOSE-1213 (2026-12-13). Consumes the batch classifier added to
cell_system (`--bundle DIR --matrix ... --clauses ...` from
solver/interval_cert) and pins the RERUN LAW: re-minting the three
CELLATTACK-1213 sigma-modulated Beltrami candidates (m=1,2,3) and running
them through the directory harness must reproduce the FAIL rows of the
recorded sweep (`/tmp/cell-beltrami-sweep.json`, lane CELLATTACK-1213,
2026-12-13) BIT-IDENTICALLY — every interval ball string, field status and
bundle verdict.

SYNTHETIC note: the minted certificates are the same test-surface Beltrami
candidate data as the recorded sweep (grid data minted to exercise the
verifier and the class wall; NOT PDE solutions, NOT external-claim
evidence). This test certifies the classifier's determinism, not any PDE
claim.

Scheduled root: solver/interval_cert/ab15/tests (repo `make test` battery).
Manual:  python3 -m unittest discover -s solver/interval_cert/ab15/tests -t solver/interval_cert -p 'test_bundle_matrix.py' -v
"""
from __future__ import annotations

import csv
import json
import sys
import tempfile
import unittest
from pathlib import Path

_INTERVAL_CERT = "certificate"

# Golden, measured 2026-12-13 by lane CELLATTACK-1213
# (/tmp/cell-beltrami-sweep.json "mints" block, verbatim ball strings).
# Bit-identity of these strings across a re-mint + re-verify is the law.
GOLDEN = {
    "m1.json": {
        "verdict": "FAIL",
        "certificate": "FAIL",
        "clauses": {
            "small_second": ("[0.0106570272769 +/- 2.32e-15]",
                             "[0.00961971603358 +/- 4.28e-15]"),
            "small_third": ("[0.0106567744946 +/- 3.83e-15]",
                            "[0.00961971603358 +/- 4.28e-15]"),
            "defect_l2": ("[0.650136996957 +/- 4.78e-13]",
                          "[0.00260100000000 +/- 3e-19]"),
            "stiff_inclusion": ("[0.276533501089 +/- 1.89e-13]",
                                "[0.00100000000000 +/- 3e-19]"),
        },
    },
    "m2.json": {
        "verdict": "FAIL",
        "certificate": "FAIL",
        "clauses": {
            "small_second": ("[0.0105913168402 +/- 4.44e-14]",
                             "[0.00961971603358 +/- 4.28e-15]"),
            "small_third": ("[0.0105910640579 +/- 4.59e-14]",
                            "[0.00961971603358 +/- 4.28e-15]"),
            "defect_l2": ("[1.27345843306 +/- 4.18e-12]",
                          "[0.00260100000000 +/- 3e-19]"),
            "stiff_inclusion": ("[0.276533501089 +/- 1.89e-13]",
                                "[0.00100000000000 +/- 3e-19]"),
        },
    },
    "m3.json": {
        "verdict": "FAIL",
        "certificate": "FAIL",
        "clauses": {
            "small_second": ("[0.0105694133614 +/- 4.18e-14]",
                             "[0.00961971603358 +/- 4.28e-15]"),
            "small_third": ("[0.0105691605791 +/- 4.02e-14]",
                            "[0.00961971603358 +/- 4.28e-15]"),
            "defect_l2": ("[1.90563708231 +/- 2.13e-12]",
                          "[0.00260100000000 +/- 3e-19]"),
            "stiff_inclusion": ("[0.276533501089 +/- 1.89e-13]",
                                "[0.00100000000000 +/- 3e-19]"),
        },
    },
}


def _mint_dir(tmp: Path) -> Path:
    from cell_system.attack_beltrami import mint_candidate
    d = tmp / "candidates"
    d.mkdir(parents=True, exist_ok=True)
    for m in (1, 2, 3):
        cert, _meas = mint_candidate(m=m)
        (d / f"m{m}.json").write_text(json.dumps(cert, sort_keys=True))
    return d


class BundleMatrixTests(unittest.TestCase):
    def test_directory_mode_reproduces_recorded_sweep_bit_identically(self):
        from cell_system.__main__ import main as cli_main
        from cell_system.matrix import (CLAUSE_HEADER, MATRIX_HEADER,
                                        candidate_paths)
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            d = _mint_dir(tmp)
            self.assertEqual([p.name for p in candidate_paths(d)],
                             ["m1.json", "m2.json", "m3.json"])
            matrix = tmp / "matrix.csv"
            clauses = tmp / "clauses.csv"
            rc = cli_main(["--bundle", str(d), "--matrix", str(matrix),
                           "--clauses", str(clauses), "--quiet"])
            self.assertEqual(rc, 0)

            with open(matrix) as fh:
                mrows = list(csv.DictReader(fh))
                self.assertEqual(list(mrows[0].keys()), MATRIX_HEADER)
            with open(clauses) as fh:
                crows = list(csv.DictReader(fh))
                self.assertEqual(list(crows[0].keys()), CLAUSE_HEADER)

            # matrix: 3 bundles x 15 fields, sorted path order
            self.assertEqual(len(mrows), 45)
            for name, gold in GOLDEN.items():
                brows = [r for r in mrows if r["bundle"] == name]
                self.assertEqual(len(brows), 15, name)
                cert_row = next(r for r in brows if r["field"] == _INTERVAL_CERT)
                self.assertEqual(cert_row["verdict"], gold["verdict"], name)
                self.assertEqual(cert_row["status"], gold["certificate"], name)
                # the sweep recorded field 7 (certificate) as the ONLY
                # adverse field for every mint
                adverse = {r["field"]: r["status"] for r in brows
                           if r["status"] in ("FAIL", "WIDE", "ERROR")}
                self.assertEqual(adverse, {_INTERVAL_CERT: "FAIL"}, name)

            # clause detail: every recorded failing clause reproduces its
            # exact ball strings, both sides
            for name, gold in GOLDEN.items():
                for clause, (lhs, rhs) in gold["clauses"].items():
                    hit = [r for r in crows
                           if r["bundle"] == name
                           and r["field"] == _INTERVAL_CERT
                           and r["clause"] == clause]
                    self.assertEqual(len(hit), 1, f"{name}/{clause}")
                    self.assertEqual(hit[0]["status"], "FAIL", f"{name}/{clause}")
                    self.assertEqual(hit[0]["lhs"], lhs, f"{name}/{clause} lhs")
                    self.assertEqual(hit[0]["rhs"], rhs, f"{name}/{clause} rhs")

    def test_refusals_are_typed_rows_not_drops(self):
        from cell_system.matrix import classify_dir
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            d = tmp / "mixed"
            d.mkdir()
            from cell_system.fixtures import build
            (d / "good.json").write_text(json.dumps(build(), sort_keys=True))
            (d / "broken.json").write_text('{"schema": "nope"}')
            (d / "junk.json").write_text("not json at all {{{")
            batch = classify_dir(d)
            self.assertEqual(len(batch["results"]), 3)
            by = {r["bundle"]: r for r in batch["results"]}
            self.assertIn(by["good.json"]["matrix_rows"][0]["status"],
                          ("PASS", "NOT_PROVIDED", "WIDE", "FAIL"))
            self.assertEqual(by["broken.json"]["matrix_rows"][0]["status"],
                             "REFUSED")
            self.assertTrue(by["broken.json"]["matrix_rows"][0]["slot_needs"])
            self.assertEqual(by["junk.json"]["matrix_rows"][0]["status"],
                             "REFUSED")
            # every bundle keeps its sha256 over the raw bytes
            for r in batch["results"]:
                self.assertEqual(len(r["sha256"]), 64, r["bundle"])

    def test_empty_and_nonexistent_dirs_refuse_with_codes(self):
        from cell_system.__main__ import main as cli_main
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            empty = tmp / "empty"
            empty.mkdir()
            rc = cli_main(["--bundle", str(empty), "--quiet"])
            self.assertEqual(rc, 3)
            rc = cli_main(["--bundle", str(tmp / "ghost"), "--quiet"])
            self.assertEqual(rc, 3)
            rc = cli_main(["--bundle", "--quiet"])
            self.assertEqual(rc, 4)


if __name__ == "__main__":
    unittest.main(verbosity=2)
