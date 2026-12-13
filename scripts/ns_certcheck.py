#!/usr/bin/env python3
"""Z8FLUID-1212: interval certificate check as a stdio JSON contract.

Named consumers: the sciplane reactor node kind `fluid/ns-certcheck`
(src/sciplane/engines/fluid.py, same repo campaign) and the Alpöge–Buckmaster
promotion lane's certificate-at-scale runs. One JSON object in, one JSON
object out — no partial streams, no silent fallback.

SEMANTICS (F-012 discipline, unchanged): a PASS verdict is an interval
statement about the declared energy-balance defect expressions evaluated at
the reported float64 operands — the rounding envelope of the score's
algebra. It is NOT a continuum-residual bound and NOT proof evidence. The
record carries the scope statement verbatim.

Input schema "navier.ns-certcheck/v1":
{
  "schema": "navier.ns-certcheck/v1",
  "cells": [
    {"id": "<str>", "n": <int>,
     "energies_b64": "<base64 of n little-endian float64>",
     "dissipations_b64": "<base64 of n little-endian float64>",
     "initial_energy": <float>, "radius": <float, default 0.0>}
  ],
  "target": {"kind": "max_defect_abs", "ceiling": <float>,
             "published_hash": "<optional sha256:... of the claim/input>"},
  "backend": "auto" | "z8" | "python"     # default auto
}
Output: {"schema": "navier.ns-certcheck-result/v1", "verdict":
 "pass|fail|refused", "reason": <typed on refuse>, "aggregate": {...},
 "cells": [...], "disclosure": {"backend", "route_reason", "kernel_sha256",
 "canary", "host_tag", "scope", "input_sha256", "published_hash"}}

Every float64 array length must satisfy len == n exactly (typed refusal
`payload_length_mismatch` with numbers). Canonical input digest is the
sha256 of the canonical JSON (sorted keys, separators) of the REQUEST, so a
published-hash target can bind to the exact parameter bytes.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import math
import os
import platform
import sys
from pathlib import Path

_REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(_REPO / "solver" / "interval_cert"))

SCHEMA = "navier.ns-certcheck/v1"
RESULT_SCHEMA = "navier.ns-certcheck-result/v1"
MAX_CELLS = 64
MAX_ROWS_PER_CELL = 4096


def _refuse(reason: str, *, detail: str = "") -> dict:
    out = {"schema": RESULT_SCHEMA, "verdict": "refused", "reason": reason}
    if detail:
        out["detail"] = detail[:400]
    return out


def _check_request(req: object) -> str:
    if not isinstance(req, dict):
        return "request_not_object"
    if req.get("schema") != SCHEMA:
        return f"schema_mismatch:{req.get('schema')!r}"
    cells = req.get("cells")
    if not isinstance(cells, list) or not cells:
        return "cells_missing_or_empty"
    if len(cells) > MAX_CELLS:
        return f"cells_over_cap:{len(cells)}>{MAX_CELLS}"
    backend = req.get("backend", "auto")
    if backend not in ("auto", "z8", "python"):
        return f"backend_invalid:{backend!r}"
    target = req.get("target")
    if target is not None:
        if not isinstance(target, dict) or target.get("kind") != "max_defect_abs":
            return "target_kind_unsupported"
        c = target.get("ceiling")
        if not isinstance(c, (int, float)) or not math.isfinite(c) or c <= 0:
            return "target_ceiling_not_positive_finite"
        ph = target.get("published_hash")
        if ph is not None and (not isinstance(ph, str) or len(ph) < 12
                               or ":" not in ph):
            return "target_published_hash_malformed"
    for i, cell in enumerate(cells):
        if not isinstance(cell, dict):
            return f"cell_not_object:{i}"
        n = cell.get("n")
        if not isinstance(n, int) or n <= 0 or n > MAX_ROWS_PER_CELL:
            return f"cell_rows_invalid:{i}:{n!r}"
        r = cell.get("radius", 0.0)
        if not isinstance(r, (int, float)) or not math.isfinite(r) or r < 0:
            return f"cell_radius_invalid:{i}:{r!r}"
        for key in ("energies_b64", "dissipations_b64"):
            v = cell.get(key)
            if not isinstance(v, str):
                return f"cell_field_missing:{i}:{key}"
            try:
                raw = base64.b64decode(v, validate=True)
            except Exception:  # noqa: BLE001
                return f"cell_b64_malformed:{i}:{key}"
            if len(raw) != 8 * n:
                return f"payload_length_mismatch:{i}:{key}:{len(raw)}!={8 * n}"
    return ""


def _decode(cell: dict, key: str):
    raw = base64.b64decode(cell[key], validate=True)
    import array as _array

    a = _array.array("d")
    a.frombytes(raw)
    if sys.byteorder != "little":  # pragma: no cover
        a.byteswap()
    return a


def run(req: dict) -> dict:
    bad = _check_request(req)
    if bad:
        return _refuse(bad)
    input_sha = hashlib.sha256(
        json.dumps(req, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()

    import ns_cert_backend as nb

    backend = req.get("backend", "auto")
    cells_out = []
    worst = 0.0
    total_width = 0.0
    all_inside = True
    routes = set()
    for i, cell in enumerate(req["cells"]):
        e = _decode(cell, "energies_b64")
        d = _decode(cell, "dissipations_b64")
        try:
            res = nb.energy_balance_series(
                e, d, float(cell["initial_energy"]),
                input_radius=float(cell.get("radius", 0.0)),
                backend=backend,
            )
        except ValueError as exc:
            return _refuse(f"kernel_row_refusal:{i}", detail=str(exc))
        except RuntimeError as exc:
            return _refuse(f"backend_unavailable:{i}", detail=str(exc))
        routes.add(res["backend"])
        iv_digest = hashlib.sha256(
            b"".join(
                float(x).hex().encode() + b"," + float(y).hex().encode()
                for x, y in ((r[2].lo, r[2].hi) for r in res["rows"])
            )
        ).hexdigest()
        rec = {
            "id": str(cell.get("id", i)),
            "n_rows": res["n_rows"],
            "max_defect_abs_bound": res["max_defect_abs_bound"],
            "total_envelope_width": res["total_envelope_width"],
            "all_point_values_inside": res["all_point_values_inside"],
            "endpoints_sha256": iv_digest,
            "backend": res["backend"],
        }
        cells_out.append(rec)
        worst = max(worst, res["max_defect_abs_bound"])
        total_width += res["total_envelope_width"]
        all_inside = all_inside and res["all_point_values_inside"]

    st = nb.status()
    disclosure = {
        "backend_serving": sorted(routes),
        "canary": st.get("state"),
        "canary_reason": st.get("reason"),
        "kernel_sha256": st.get("kernel_sha256"),
        "env_gate": os.environ.get("NAVIER_NS_Z8", "unset"),
        "host_tag": platform.node(),
        "input_sha256": input_sha,
        "scope": ("interval enclosure of the declared defect expression at the "
                  "reported float64 operands (F-012: observation surface, not "
                  "proof; no continuum-residual claim)"),
    }
    target = req.get("target")
    if target:
        disclosure["published_hash"] = target.get("published_hash")

    verdict = "refused"
    reason = ""
    if not all_inside:
        verdict, reason = "fail", "point_value_outside_envelope"
    elif target:
        verdict = "pass" if worst <= float(target["ceiling"]) else "fail"
        if verdict == "fail":
            reason = f"max_defect_abs_bound_{worst:.6e}_over_ceiling"
    else:
        verdict = "pass"
    out = {
        "schema": RESULT_SCHEMA,
        "verdict": verdict,
        "aggregate": {
            "max_defect_abs_bound": worst,
            "total_envelope_width": total_width,
            "all_point_values_inside": all_inside,
            "cells": len(cells_out),
            "rows": sum(c["n_rows"] for c in cells_out),
        },
        "cells": cells_out,
        "disclosure": disclosure,
    }
    if reason:
        out["reason"] = reason
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", action="store_true",
                    help="read one JSON request on stdin")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    if args.selftest:
        # deterministic tiny round trip (oracle backend only)
        n = 64
        e = [1.0 * math.exp(-0.01 * i) for i in range(n)]
        d = [1.0 - v for v in e]
        req = {
            "schema": SCHEMA,
            "cells": [{
                "id": "selftest", "n": n,
                "energies_b64": base64.b64encode(
                    __import__("array").array("d", e).tobytes()).decode(),
                "dissipations_b64": base64.b64encode(
                    __import__("array").array("d", d).tobytes()).decode(),
                "initial_energy": e[0], "radius": 0.0,
            }],
            "target": {"kind": "max_defect_abs", "ceiling": 1e-9},
            "backend": "python",
        }
        res = run(req)
        print(json.dumps(res, indent=2))
        return 0 if res["verdict"] == "pass" else 1
    if not args.json:
        print(json.dumps(_refuse("use --json or --selftest")))
        return 2
    try:
        req = json.load(sys.stdin)
    except json.JSONDecodeError as exc:
        print(json.dumps(_refuse("request_json_malformed", detail=str(exc))))
        return 2
    res = run(req)
    print(json.dumps(res))
    return 0 if res["verdict"] in ("pass", "fail") else 2


if __name__ == "__main__":
    raise SystemExit(main())
