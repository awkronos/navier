#!/usr/bin/env python3
"""CITATION.cff / CITATIONS.md / manifest coverage sync — files only.

Runs with stock Python 3 (stdlib, no lake, no network, no git):

    python3 -m unittest discover -s tests -p 'test_cff_references_sync.py' -v

What it pins. The three carriers a reader cites from must name the same
manifest sources:

  * ``references/manifest.json`` is the register (``sources[].id``);
  * ``CITATION.cff`` names each source in its ``notes:`` line
    (``references/manifest.json id <ID>``), from commit ``8da8ac50``;
  * ``docs/CITATIONS.md`` carries one ``- id: navier.manifest.<lower>``
    carrier entry per source, from commit ``66dfe880``.

The recurrence this test closes: ``51164cc`` grew the register 17 -> 23 and
``66dfe880`` updated ``docs/CITATIONS.md``, but the CFF sat stale at 17 until
a lane hand-synced it. The durable instrument is the checker itself
(``scripts/cff_references.py --check``), enrolled here so ``make test`` -- the
one battery CI calls -- runs it on every commit. This test drives that
checked script in-process (no subprocess, no second implementation of the
rule) and additionally runs it as the CLI a downstream reader would.

  1. the landed tree is in sync (``check`` returns no findings);
  2. the CLI agrees: ``main(["--check"])`` returns 0;
  3. a deliberately stale CFF -- the last manifest entry's block removed --
     fails ``check`` naming that id, and the CLI returns nonzero (the
     negative control the three-carrier gate needs: a checker that accepts
     nothing is not a checker);
  4. removing a carrier entry from ``docs/CITATIONS.md`` fails naming its id;
  5. the manifest register is neither empty nor silently shrunk (a >= 23
     floor, so a truncation of the register is itself a failure).

The checker intentionally does NOT pin venue text, author lists, or line
wrapping: those are hand-written measured prose (five of the six newest
venues are truncated at ``;`` while ``BARKER_PRANGE2021`` keeps its full
venue, and the notes wrap ranges from 93 to 107 columns). Coverage and
identity are the mechanical part; freezing the prose would refuse the next
legitimate citation edit. The ``et al.`` author lead-in, which the CFF
drops, is one of those prose facts, not a coverage fact.

Nothing here proves or rebuilds a theorem: ids are read from the carriers,
not re-elaborated.
"""

from __future__ import annotations

import importlib.util
import re
import sys
import unittest
from importlib import abc as _importlib_abc
from pathlib import Path
from typing import cast

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CHECKER = ROOT / "scripts" / "cff_references.py"
CFF = ROOT / "CITATION.cff"
CITATIONS = ROOT / "docs" / "CITATIONS.md"
MANIFEST = ROOT / "references" / "manifest.json"

# Floor the register must not fall below: the 23 sources landed at 51164cc /
# 66dfe880 / 8da8ac50. A lane that removes a source from the manifest must
# update this floor as part of that lane; the floor exists so a truncation is
# a failure rather than a new smaller truth.
MANIFEST_FLOOR = 23


def load_checker():
    """Import the repo checker script by path (it is not a package module)."""
    spec = importlib.util.spec_from_file_location("cff_references", CHECKER)
    assert spec and spec.loader
    loader = cast(_importlib_abc.ExecutionLoader, spec.loader)
    module = importlib.util.module_from_spec(spec)
    sys.path.insert(0, str(CHECKER.parent))
    try:
        loader.exec_module(module)
    finally:
        sys.path.pop(0)
    return module


CHECKER_MODULE = load_checker()


class CffReferencesSync(unittest.TestCase):
    def test_landed_tree_is_in_sync(self):
        findings = CHECKER_MODULE.check(
            CFF.read_text(encoding="utf-8"),
            CITATIONS.read_text(encoding="utf-8"),
            MANIFEST,
        )
        self.assertEqual(
            findings,
            [],
            f"the three citation carriers disagree: {findings}\n"
            "run `python3 scripts/cff_references.py --check` for the CLI view; "
            "sync the missing carrier entry (this test does not rewrite carriers)",
        )

    def test_checker_cli_accepts_the_landed_tree(self):
        self.assertEqual(CHECKER_MODULE.main(["--check"]), 0)

    def test_checker_rejects_a_deliberately_stale_cff(self):
        """Negative control: drop the last manifest entry's CFF block."""
        cff_text = CFF.read_text(encoding="utf-8")
        manifest_ids = CHECKER_MODULE.manifest_ids(MANIFEST)
        self.assertGreaterEqual(len(manifest_ids), MANIFEST_FLOOR)
        stale_id = manifest_ids[-1]
        lines = cff_text.splitlines()
        # Every manifest entry block starts at "- type: article" and runs to
        # the next "- type:" line or EOF; the last block runs to EOF.
        starts = [i for i, line in enumerate(lines) if line == "- type: article"]
        cut = starts[-1]
        stale_text = "\n".join(lines[:cut]) + "\n"
        self.assertNotIn(f"id {stale_id}", stale_text)
        findings = CHECKER_MODULE.check(
            stale_text,
            CITATIONS.read_text(encoding="utf-8"),
            MANIFEST,
        )
        self.assertTrue(findings, "a stale CFF was accepted; the checker is vacuous")
        joined = " ".join(findings)
        self.assertIn(stale_id, joined)
        # And the CLI rejects the same stale copy.
        import tempfile

        with tempfile.TemporaryDirectory() as tmp:
            stale_path = Path(tmp) / "CITATION.cff"
            stale_path.write_text(stale_text, encoding="utf-8")
            rc = CHECKER_MODULE.main(
                ["--check", "--cff", str(stale_path), "--citations", str(CITATIONS), "--manifest", str(MANIFEST)]
            )
        self.assertNotEqual(rc, 0, "the checker CLI accepted a deliberately stale CFF")

    def test_checker_rejects_a_missing_citations_carrier(self):
        """Negative control: remove one navier.manifest.* carrier entry."""
        citations_text = CITATIONS.read_text(encoding="utf-8")
        match = next(
            re.finditer(r"^- id: navier\.manifest\.([a-z0-9_]+)", citations_text, re.M)
        )
        removed_id = match.group(1).upper()
        # The carrier block runs from this entry's "- id:" line to the next.
        following = list(
            re.finditer(r"^- id: ", citations_text[match.end() :], re.M)
        )
        block_end = match.end() + following[0].start() if following else None
        stale_text = citations_text[: match.start()] + (
            citations_text[block_end:] if block_end is not None else ""
        )
        findings = CHECKER_MODULE.check(
            CFF.read_text(encoding="utf-8"),
            stale_text,
            MANIFEST,
        )
        self.assertTrue(
            any(removed_id in finding and "docs/CITATIONS.md" in finding for finding in findings),
            f"a missing CITATIONS.md carrier was not named: {findings}",
        )

    def test_manifest_register_floor(self):
        ids = CHECKER_MODULE.manifest_ids(MANIFEST)
        self.assertGreaterEqual(
            len(ids),
            MANIFEST_FLOOR,
            f"references/manifest.json shrank to {len(ids)} sources; "
            "removing a source is a lane of its own and must move this floor",
        )
        self.assertEqual(
            len(ids),
            len(set(ids)),
            f"references/manifest.json carries duplicate source ids: {sorted(i for i in ids if ids.count(i) > 1)}",
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
