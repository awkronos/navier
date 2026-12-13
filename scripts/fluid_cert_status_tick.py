#!/usr/bin/env python3
"""Z8FLUID-1212: fluid-cert status sidecar emitter.

Writes /tmp/kagami-fluid-cert-status.json (override KAGAMI_FLUID_CERT_SIDECAR)
— the row the estate-cognition merged view (`kagami.estate-code-understanding
.v1`) gains as its `fluid` surface. Producer of the surface CONTENT; the
merged-view row itself is the NEXUS-Z8JOINTS-1212 script's DEFAULT_PATHS leg
(3-line patch prepared at docs/fluid-row-patch-1212.diff).

Facts gathered read-time, fail-closed: every absent leg is named, no default
numbers. The cert pipeline's own state comes from ns_cert_backend (canary
state, kernel sha); the sciplane node-kind state from the served catalogue
when reachable; never a prose verdict.
"""
from __future__ import annotations

import json
import os
import socket
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

HOME = Path.home()
OUT = Path(os.environ.get("KAGAMI_FLUID_CERT_SIDECAR",
                          "/tmp/kagami-fluid-cert-status.json"))
SCHEMA = "kagami.fluid-cert-status.v1"


def _cert_leg() -> dict:
    sys.path.insert(0, str(HOME / "navier" / "solver" / "interval_cert"))
    try:
        import ns_cert_backend as ncb

        st = ncb.ensure_loaded()
        return {
            "backend": st.get("backend"),
            "admission": st.get("state"),
            "loader": st.get("loader"),
            "canary_reason": st.get("reason"),
            "kernel_sha256": st.get("kernel_sha256"),
        }
    except Exception as exc:  # noqa: BLE001
        return {"backend": "python", "admission": f"error:{type(exc).__name__}",
                "loader": None, "canary_reason": str(exc)[:160],
                "kernel_sha256": None}


def _node_leg() -> dict:
    ep = Path("/tmp/kagami-sciplane-endpoint.json")
    if not ep.is_file():
        return {"node_kind": "fluid/ns-certcheck", "served": "endpoint_absent"}
    try:
        base = json.loads(ep.read_text()).get("url", "").rstrip("/")
        with urllib.request.urlopen(base + "/sci/health", timeout=4) as r:
            json.loads(r.read())
        # node_kinds live on the kernels surface; ask for the narrow row
        req = urllib.request.Request(
            base + "/rpc",
            data=json.dumps({"jsonrpc": "2.0", "id": 1,
                             "method": "sci/kernels",
                             "params": {"kernel": "fluid/ns-certcheck"}}).encode(),
            headers={"Content-Type": "application/json"},
        )
        with urllib.request.urlopen(req, timeout=6) as r:
            body = json.loads(r.read())
        kinds = (body.get("result") or {}).get("node_kinds", {})
        row = kinds.get("fluid/ns-certcheck")
        if row is None:
            return {"node_kind": "fluid/ns-certcheck",
                    "served": "not_in_generation",
                    "generation": (body.get("result") or {}).get("generation")}
        return {"node_kind": "fluid/ns-certcheck", "served": "live",
                "available": bool(row.get("available")),
                "admission_class": row.get("admission_class"),
                "budgets": row.get("budgets"),
                "generation": (body.get("result") or {}).get("generation")}
    except urllib.error.HTTPError as exc:
        # a 404/501 on the narrow row means this served generation has no
        # such node kind yet (pre-fold state) — typed, not a probe failure
        return {"node_kind": "fluid/ns-certcheck",
                "served": f"http_{exc.code}_in_generation"}
    except (OSError, ValueError) as exc:
        return {"node_kind": "fluid/ns-certcheck",
                "served": f"probe_failed:{type(exc).__name__}"}


def main() -> int:
    doc = {
        "schema": SCHEMA,
        "written_at": time.time(),
        "writer": "navier/scripts/fluid_cert_status_tick.py",
        "lane": "Z8FLUID-1212",
        "cert": _cert_leg(),
        "node": _node_leg(),
        "scope": ("observation surface (F-012): cert pipeline health, not a "
                  "proof claim; interval bounds certify round-off envelopes of "
                  "declared f64 expressions only"),
    }
    tmp = OUT.with_name(OUT.name + f".tmp{os.getpid()}")
    tmp.write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n")
    os.replace(tmp, OUT)
    print(json.dumps(doc, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
