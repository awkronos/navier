#!/usr/bin/env python3
"""Z8FLUID-1212: fluid-cert status sidecar emitter.

Writes /tmp/kagami-fluid-cert-status.json (override KAGAMI_FLUID_CERT_SIDECAR)
— the row the estate-cognition merged view (`kagami.estate-code-understanding
.v1`) gains as its `fluid` surface. Producer of the surface CONTENT; the
merged-view row itself is the NEXUS-Z8JOINTS-1212 script's DEFAULT_PATHS leg
(3-line patch prepared at docs/fluid-row-patch-1212.diff).

Facts gathered read-time, fail-closed: every absent leg is named, no default
numbers. The cert pipeline's own state comes from ns_cert_backend (canary
state, kernel sha); the sciplane node-kind state from the served catalogue,
read over the hookd z8-rpc event (scripts/z8_resolver.py); never a prose verdict.
"""
from __future__ import annotations

import json
import os
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import z8_resolver  # noqa: E402

HOME = Path.home()
OUT = Path(os.environ.get("KAGAMI_FLUID_CERT_SIDECAR",
                          "/tmp/kagami-fluid-cert-status.json"))
SCHEMA = "kagami.fluid-cert-status.v1"
NODE_KIND = "fluid/ns-certcheck"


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
    """Node-kind row from the served catalogue, read through scripts/z8_resolver.py."""
    try:
        result = z8_resolver.z8_rpc("sci/kernels", {"kernel": NODE_KIND})
    except z8_resolver.Z8Error as exc:
        # typed: the plane gave no catalogue (kind says why); no default row
        return {"node_kind": NODE_KIND, "served": f"z8_{exc.kind}",
                "detail": exc.detail[:160]}
    row = (result.get("node_kinds") or {}).get(NODE_KIND)
    if row is None:
        return {"node_kind": NODE_KIND, "served": "not_in_generation",
                "generation": result.get("generation")}
    return {"node_kind": NODE_KIND, "served": "live",
            "available": bool(row.get("available")),
            "admission_class": row.get("admission_class"),
            "budgets": row.get("budgets"),
            "generation": result.get("generation")}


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
