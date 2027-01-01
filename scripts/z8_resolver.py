"""The one Z8 entry point for this repository's scripts.

Every script that needs a Z8/SciPlane computation calls ``z8_rpc`` here. The
call travels over the estate's hookd ``z8-rpc`` event
(``~/.claude/hooks/bus/hookd_stream.py``; socket ``$KAGAMI_HOOKD_SOCK``,
default ``~/.kagami/run/hookd.sock``). There is no local re-implementation,
no HTTP route and no fallback: when the call produces no usable result,
``Z8Error`` is raised with a ``kind`` the caller can branch on.
"""
from __future__ import annotations

import json
import os
import sys
from typing import Any

HOOKD_BUS_DIR = os.path.join(os.path.expanduser("~"), ".claude", "hooks", "bus")

UNAVAILABLE = "unavailable"
DECLINED = "declined"
REFUSED = "refused"
RPC_ERROR = "rpc_error"
MALFORMED = "malformed"


class Z8Error(RuntimeError):
    """A Z8 call that produced no usable result.

    ``kind`` is ``unavailable`` (the hookd client is not installed on this
    host, or the dispatcher cannot be reached), ``declined`` (hookd answered
    with a delegate frame), ``refused`` (the ``z8-rpc`` event refused the
    request; ``detail`` starts with its class, such as ``plane_unreachable``),
    ``rpc_error`` (the plane returned a JSON-RPC error object) or ``malformed``
    (the reply was not a JSON-RPC result object).
    """

    def __init__(self, kind: str, method: str, detail: str) -> None:
        super().__init__(f"z8 {kind}: {method}: {detail}")
        self.kind = kind
        self.method = method
        self.detail = detail

    def to_dict(self) -> dict[str, str]:
        return {"error_kind": self.kind, "method": self.method, "detail": self.detail}


def _hookd_stream(method: str) -> Any:
    """Import the estate hookd client, or raise the typed ``unavailable`` error."""
    if HOOKD_BUS_DIR not in sys.path:
        sys.path.insert(0, HOOKD_BUS_DIR)
    try:
        import hookd_stream  # type: ignore[import-not-found]
    except ImportError as exc:
        raise Z8Error(UNAVAILABLE, method, f"hookd client not importable from {HOOKD_BUS_DIR}: {exc}") from exc
    return hookd_stream


def z8_rpc(method: str, params: dict[str, Any], *, sock: str | None = None) -> dict[str, Any]:
    """Send one JSON-RPC call through hookd and return its ``result`` object.

    ``sock`` names a hookd socket for this call only (its own connection);
    by default the process-wide warm stream of ``hookd_stream`` is used.
    """
    hs = _hookd_stream(method)
    request = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
    stream = None
    try:
        if sock is not None:
            stream = hs.HookdStream(sock=sock)
        body = hs.z8_rpc(request, stream=stream)
    except hs.HookdDown as exc:
        raise Z8Error(UNAVAILABLE, method, str(exc)) from exc
    except hs.HookdDelegate as exc:
        raise Z8Error(DECLINED, method, str(exc)) from exc
    except hs.Z8Refused as exc:
        raise Z8Error(REFUSED, method, f"{exc.cls}:{exc.detail}") from exc
    except (ValueError, UnicodeDecodeError) as exc:
        raise Z8Error(MALFORMED, method, f"{type(exc).__name__}: {exc}") from exc
    finally:
        if stream is not None:
            stream.close()
    if not isinstance(body, dict):
        raise Z8Error(MALFORMED, method, "reply is not a JSON object")
    if body.get("error") is not None:
        raise Z8Error(RPC_ERROR, method, json.dumps(body["error"], sort_keys=True))
    result = body.get("result")
    if not isinstance(result, dict):
        raise Z8Error(MALFORMED, method, "reply carries no result object")
    return result
