"""One-command fifteen-field cell-system verifier.

    from cell_system import verify_certificate, verify_file

The receipt is machine-readable JSON: per-field status (PASS/FAIL/WIDE/
NOT_PROVIDED), per-clause enclosure widths and the precision rung that
resolved each comparison, the sha256 of the canonical certificate bytes
(the pin a promotion leg needs), and an explicit list of what is NOT
covered (F-012 scope law: an interval PASS encloses the arithmetic of the
supplied data; it is not a continuum bound and not Lean evidence).
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

from .ball import PRECISION_LADDER
from .fields import CHECKERS, FAIL, NOT_PROVIDED, PASS, WIDE
from .schema import RESULT_SCHEMA, SCHEMA_NAME, load_certificate

__all__ = ["verify_certificate", "verify_file", "RESULT_SCHEMA", "SCHEMA_NAME"]

SCOPE = (
    "Interval statement about the arithmetic and declared grid envelopes of "
    "the certificate bytes in hand. NOT a continuum residual bound, NOT "
    "proof evidence; Lean-side consumption of a passing certificate remains "
    "a separate obligation (navier F-012 discipline)."
)


def verify_certificate(obj: dict | str | bytes) -> dict:
    cert = load_certificate(obj)
    # the binding hash is taken over the certificate WITHOUT the binding
    # block, so `binding.published_hash` can name the exact bytes it binds
    # without a self-reference paradox
    from .schema import canonical_bytes
    body = obj if isinstance(obj, dict) else json.loads(obj)
    body_no_bind = {k: v for k, v in body.items() if k != "binding"}
    sha = hashlib.sha256(canonical_bytes(body_no_bind)).hexdigest()
    cert.raw_sha256 = sha
    fields = []
    for i in range(1, 16):
        try:
            rep = CHECKERS[i](cert)
        except Exception as e:  # ill-formed data for one field cannot poison the rest
            fields.append({"field": rep_name(i), "index": i,
                           "status": "ERROR",
                           "clauses": [{"name": "__loader__",
                                        "status": "ERROR",
                                        "detail": f"{type(e).__name__}: "
                                                  f"{e}"[:300]}],
                           "obligations": []})
            continue
        fields.append(rep.to_json())
    counts = {}
    for f in fields:
        counts[f["status"]] = counts.get(f["status"], 0) + 1
    overall = (FAIL if any(f["status"] == FAIL for f in fields)
               else WIDE if any(f["status"] == WIDE for f in fields)
               else NOT_PROVIDED if any(f["status"] in (NOT_PROVIDED, "ERROR")
                                        for f in fields)
               else PASS)
    binding = cert.binding or {}
    published = str(binding.get("published_hash", ""))
    hash_match = bool(published) and published.split(":", 1)[-1] == cert.raw_sha256
    return {
        "schema": RESULT_SCHEMA,
        "verdict": overall,
        "counts": counts,
        "certificate_sha256": cert.raw_sha256,
        "binding": {"published_hash": published or None,
                    "hash_matches": hash_match,
                    "claim": binding.get("claim")},
        "fields": fields,
        "disclosure": {
            "scope": SCOPE,
            "precision_ladder": list(PRECISION_LADDER),
            "arb": "python-flint (ARB), 128-bit default, exact-rational "
                   "inputs, outward-rounded balls",
            "license_note": "schema re-derived from the published structure "
                            "at ad53419; zero upstream proof code reproduced "
                            "(repo has no license)",
        },
    }


def rep_name(i: int) -> str:
    from .fields import FIELD_NAMES
    return FIELD_NAMES[i - 1]


def verify_file(path: str | Path) -> dict:
    return verify_certificate(Path(path).read_bytes())
