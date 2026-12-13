"""Witness-loop closure: batch intake of candidate certificate bundles.

Lane NUMCLOSE-1213 (2026-12-13). Turns the single-certificate verifier into
a one-command classifier: point it at a DIRECTORY of candidate bundle JSON
files (a future external release, our own mints, or a sweep of generated
candidates) and it emits

  * a per-field matrix CSV  — one row per (bundle x field), the fifteen
    fields x N bundles, with the clause-status census, the failing clause
    names and the still-missing slot per row; and
  * a per-clause detail CSV (optional) — one row per (bundle x field x
    clause) with the verbatim ball strings (lhs/rhs), which is what the
    rerun law needs to check bit-identity against a previous sweep.

The column vocabulary follows the AB lane's 45-slot appendix
(`ab15/RUN-2026-12-13.md` section 5): every not-yet-decidable leaf names
the certificate slot it needs ("missing certificate slot 'X'" / "no
enclosure supplied (...)"), so a release that fills slots re-enters the
matrix at the same addresses. A schema refusal is a typed row (REFUSED +
reason), never a dropped bundle; an unreadable file is an UNREADABLE row.

Determinism law: bundles are processed in sorted-path order; each bundle
is verified exactly once and both CSV views are projections of that one
receipt, so a rerun of the same bytes reproduces every interval string
bit-identically (asserted in ab15/tests/test_bundle_matrix.py against the
CELLATTACK-1213 m=1..3 sweep values).

Run (from solver/interval_cert):
    python3 -m cell_system --bundle DIR --matrix matrix.csv [--clauses clauses.csv] [--details DETDIR]
"""
from __future__ import annotations

import csv
import hashlib
import json
from pathlib import Path

from .schema import SchemaError
from .verify import verify_certificate

MATRIX_HEADER = [
    "bundle", "sha256", "verdict", "field_index", "field", "status",
    "n_clauses", "n_pass", "n_fail", "n_wide", "n_not_provided", "n_error",
    "failing_clauses", "slot_needs",
]

CLAUSE_HEADER = [
    "bundle", "field_index", "field", "clause", "status", "lhs", "rhs",
    "width", "detail",
]

STATUS_KEYS = ("PASS", "FAIL", "WIDE", "NOT_PROVIDED", "ERROR")


def candidate_paths(directory: str | Path) -> list[Path]:
    d = Path(directory)
    if not d.is_dir():
        raise NotADirectoryError(f"not a directory: {d}")
    return sorted(d.glob("*.json"))


def classify_one(path: str | Path) -> dict:
    """One verification pass over one candidate file. Returns
    {"bundle", "sha256", "matrix_rows", "clause_rows", "receipt"|None}.
    Typed refusals (unreadable, bad JSON, schema) produce a single matrix
    row naming the failure — a bundle never silently disappears."""
    p = Path(path)
    name = p.name
    try:
        raw = p.read_bytes()
    except OSError as e:
        row = {"bundle": name, "sha256": "", "verdict": "UNREADABLE",
               "field_index": 0, "field": "__bundle__", "status": "UNREADABLE",
               "n_clauses": 0, "n_pass": 0, "n_fail": 0, "n_wide": 0,
               "n_not_provided": 0, "n_error": 0, "failing_clauses": "",
               "slot_needs": str(e)[:200]}
        return {"bundle": name, "sha256": "", "matrix_rows": [row],
                "clause_rows": [], "receipt": None}
    sha = hashlib.sha256(raw).hexdigest()
    try:
        try:
            receipt = verify_certificate(raw)
        except json.JSONDecodeError as e:
            raise SchemaError("not_json", str(e)[:180]) from e
    except SchemaError as e:
        row = {"bundle": name, "sha256": sha, "verdict": "REFUSED",
               "field_index": 0, "field": "__bundle__", "status": "REFUSED",
               "n_clauses": 0, "n_pass": 0, "n_fail": 0, "n_wide": 0,
               "n_not_provided": 0, "n_error": 0, "failing_clauses": "",
               "slot_needs": f"{e.reason}:{str(e.detail)[:180]}"}
        return {"bundle": name, "sha256": sha, "matrix_rows": [row],
                "clause_rows": [], "receipt": None}
    except Exception as e:
        row = {"bundle": name, "sha256": sha, "verdict": "ERROR",
               "field_index": 0, "field": "__bundle__", "status": "ERROR",
               "n_clauses": 0, "n_pass": 0, "n_fail": 0, "n_wide": 0,
               "n_not_provided": 0, "n_error": 0, "failing_clauses": "",
               "slot_needs": f"{type(e).__name__}:{str(e)[:180]}"}
        return {"bundle": name, "sha256": sha, "matrix_rows": [row],
                "clause_rows": [], "receipt": None}
    verdict = receipt.get("verdict", "ERROR")
    bundle_sha = receipt.get("certificate_sha256", sha)
    mrows, crows = [], []
    for f in receipt["fields"]:
        counts = {k: 0 for k in STATUS_KEYS}
        failing, needs = [], []
        for c in f["clauses"]:
            st = c.get("status", "ERROR")
            if st in counts:
                counts[st] += 1
            if st in ("FAIL", "ERROR"):
                failing.append(c.get("name", "?"))
            if st == "NOT_PROVIDED" and c.get("detail"):
                needs.append(str(c["detail"]))
            crows.append({"bundle": name, "field_index": f["index"],
                          "field": f["field"],
                          "clause": c.get("name", "?"), "status": st,
                          "lhs": c.get("lhs", ""), "rhs": c.get("rhs", ""),
                          "width": c.get("width", ""),
                          "detail": c.get("detail", "")})
        for ob in f.get("obligations", []):
            needs.append(str(ob))
        mrows.append({
            "bundle": name, "sha256": bundle_sha, "verdict": verdict,
            "field_index": f["index"], "field": f["field"],
            "status": f["status"], "n_clauses": len(f["clauses"]),
            "n_pass": counts["PASS"], "n_fail": counts["FAIL"],
            "n_wide": counts["WIDE"],
            "n_not_provided": counts["NOT_PROVIDED"],
            "n_error": counts["ERROR"],
            "failing_clauses": ";".join(failing),
            "slot_needs": ";".join(dict.fromkeys(needs)),
        })
    return {"bundle": name, "sha256": bundle_sha, "matrix_rows": mrows,
            "clause_rows": crows, "receipt": receipt}


def classify_dir(directory: str | Path) -> dict:
    """Batch intake: {"results": [classify_one dicts in sorted order],
    "matrix_rows": ..., "clause_rows": ...}. Raises NotADirectoryError /
    FileNotFoundError before touching any bundle."""
    paths = candidate_paths(directory)
    if not paths:
        raise FileNotFoundError(f"no *.json candidate bundles under {directory}")
    results = [classify_one(p) for p in paths]
    return {"results": results,
            "matrix_rows": [r for res in results for r in res["matrix_rows"]],
            "clause_rows": [r for res in results for r in res["clause_rows"]]}


def write_matrix_csv(rows: list[dict], out: str | Path) -> None:
    with open(out, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=MATRIX_HEADER)
        w.writeheader()
        for r in rows:
            w.writerow({k: r.get(k, "") for k in MATRIX_HEADER})


def write_clauses_csv(rows: list[dict], out: str | Path) -> None:
    with open(out, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=CLAUSE_HEADER)
        w.writeheader()
        for r in rows:
            w.writerow({k: r.get(k, "") for k in CLAUSE_HEADER})
