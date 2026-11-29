#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Checker: CITATION.cff, docs/CITATIONS.md and references/manifest.json agree
on manifest-source coverage.

Why this exists
---------------
Commit ``51164cc`` grew ``references/manifest.json`` from 17 to 23 sources and
``66dfe880`` added the six new ``navier.manifest.*`` carrier entries to
``docs/CITATIONS.md``, but the generated ``CITATION.cff`` references list sat
stale at 17 manifest ids until ``8da8ac50`` hand-synced it. The hand edit is
exactly the shape a checker replaces: the drift the CFF lane existed to fix is
the failure mode, and the next manifest addition would silently repeat it.

Why a checker and not a generator
----------------------------------
The brief offered either; the measured file picks the checker. The ``notes:``
venue in the landed CFF is *not* a mechanical function of the manifest venue:
five of the six ``51164cc`` venues are truncated at the first ``;``
(``arXiv preprint (v1 2025-09-29, v3 2026-11-20); computer-assisted proof...``
appears as ``venue: arXiv preprint (v1 2025-09-29, v3 2026-11-20)``) while
``BARKER_PRANGE2021`` keeps its full venue re-joined with `` ; ``
(``Communications in Mathematical Physics 385, 717-792 ; arXiv:2003.06717``);
the ``et al.`` author lead-in is dropped rather than printed; and the notes
line-wrapping is inconsistent (first lines of 93--107 columns, a 127-column
unwrapped title beside a 93+13-column wrapped one). A generator that
reproduced ``8da8ac50`` byte-for-byte would need a per-source venue override
table and per-entry wrap memory -- i.e. the manual edit shape rebuilt as code,
worse than the disease. So this script does the one thing that is mechanical
and the thing that catches the recurrence: it checks *coverage and identity*.

What is checked (three carriers, one manifest set)
--------------------------------------------------
1. ``references/manifest.json`` -- the register: every ``sources[].id``.
2. ``CITATION.cff`` -- every manifest-derived entry carries
   ``notes: 'references/manifest.json id <ID> | ...'``; the checker requires
   the set of those ids to equal the manifest set, in either direction
   (missing names the absent ids; extra names the unknown ids), and requires
   the two pinned upstream/toolchain entries (``NavierStokesAndEuler``,
   ``mathlib4``) to be present. It checks no venue text, no wrapping, and no
   author list: those are measured prose a lane must still write by hand, and
   a coverage gate that also froze them would refuse the next legitimate
   edit.
3. ``docs/CITATIONS.md`` -- every ``- id: navier.manifest.<lower>`` carrier
   entry; the same set equality against the manifest register, case-folded
   (the citations carrier lowercases ids; the manifest and the CFF carry
   them upper).

A stale CFF (commit ``66dfe880``, 17 < 23) fails leg 2 naming the six missing
ids. The same failure mode in ``docs/CITATIONS.md`` fails leg 3. Both legs
run in the scheduled battery (``tests/test_cff_references_sync.py``, discovered
under ``tests`` by ``make test``), and this script is the consumer check a
downstream reader runs directly on the landed tree.

Usage::

    python3 scripts/cff_references.py --check              # rc 0 iff all three agree
    python3 scripts/cff_references.py --check --cff X --citations Y --manifest Z

``--cff``/``--citations``/``--manifest`` exist so the battery can run the
check against a deliberately stale copy in a temp directory (the negative
control) without touching the tree. Stdlib only; no network, no git.
"""

from __future__ import annotations

import json
import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parents[1]
MANIFEST = REPO / "references" / "manifest.json"
CFF = REPO / "CITATION.cff"
CITATIONS = REPO / "docs" / "CITATIONS.md"

# The two pinned upstream/toolchain entries are byte-stable provenance, not
# manifest sources: the checker asserts they are present so a deleted pinned
# entry fails loudly rather than being mistaken for an empty diff.
PINNED_TITLES = ("NavierStokesAndEuler", "mathlib4")


def manifest_ids(manifest_path: pathlib.Path = MANIFEST) -> list[str]:
    """Every manifest source id, in register order."""
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    return [source["id"] for source in manifest["sources"]]


def cff_manifest_ids(cff_text: str) -> list[str]:
    """Manifest ids the CFF's ``notes:`` lines name, in order."""
    return re.findall(r"manifest\.json id ([A-Z0-9_]+)", cff_text)


def citations_carrier_ids(citations_text: str) -> list[str]:
    """Manifest-derived carrier ids in CITATIONS.md, uppercased to match.

    Only carrier entries (``- id: navier.manifest.<id>``) count. ``cites:``
    edges mention the same ids but are dependency claims, not coverage; a
    cited-but-undefined carrier must not satisfy this leg.
    """
    return [m.upper() for m in re.findall(r"^- id: navier\.manifest\.([a-z0-9_]+)", citations_text, re.M)]


def _set_findings(label: str, want: list[str], got: list[str]) -> list[str]:
    """Missing/extra findings for one carrier against the register set."""
    findings: list[str] = []
    missing = [i for i in want if i not in got]
    extra = [i for i in got if i not in want]
    if missing:
        findings.append(f"{label} is missing {len(missing)} manifest source(s): {missing}")
    if extra:
        findings.append(f"{label} names {len(extra)} id(s) absent from references/manifest.json: {extra}")
    return findings


def check(
    cff_text: str,
    citations_text: str,
    manifest_path: pathlib.Path = MANIFEST,
) -> list[str]:
    """All drift findings across the three carriers; empty means in sync."""
    findings: list[str] = []
    want = manifest_ids(manifest_path)
    findings.extend(_set_findings("CITATION.cff", want, cff_manifest_ids(cff_text)))
    findings.extend(
        _set_findings("docs/CITATIONS.md", want, citations_carrier_ids(citations_text))
    )
    for title in PINNED_TITLES:
        if f"  title: {title}" not in cff_text:
            findings.append(f"CITATION.cff lost its pinned upstream/toolchain entry: {title}")
    return findings


def main(argv: list[str] | None = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    manifest_path, cff_path, citations_path = MANIFEST, CFF, CITATIONS
    if "--manifest" in argv:
        manifest_path = pathlib.Path(argv[argv.index("--manifest") + 1])
    if "--cff" in argv:
        cff_path = pathlib.Path(argv[argv.index("--cff") + 1])
    if "--citations" in argv:
        citations_path = pathlib.Path(argv[argv.index("--citations") + 1])
    if "--check" not in argv:
        print("usage: cff_references.py --check [--cff X] [--citations Y] [--manifest Z]")
        return 2
    findings = check(
        cff_path.read_text(encoding="utf-8"),
        citations_path.read_text(encoding="utf-8"),
        manifest_path,
    )
    if findings:
        for finding in findings:
            print(f"CFF-DRIFT: {finding}")
        return 1
    count = len(manifest_ids(manifest_path))
    print(f"CFF-SYNC: {cff_path.name}, {citations_path.name} and {manifest_path.name} "
          f"agree on all {count} manifest sources")
    return 0


if __name__ == "__main__":
    sys.exit(main())
