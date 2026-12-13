"""CLI: verify one certificate JSON, print the machine receipt.

    python3 -m cell_system path/to/cert.json [--out receipt.json] [--quiet]

Exit codes: 0 PASS, 1 FAIL, 2 WIDE, 3 NOT_PROVIDED/ERROR, 4 schema
refusal. One command for an external certificate once bytes exist.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

from .schema import SchemaError
from .verify import verify_certificate

CODES = {"PASS": 0, "FAIL": 1, "WIDE": 2, "NOT_PROVIDED": 3, "ERROR": 3}


def main(argv: list[str]) -> int:
    quiet = "--quiet" in argv
    args = [a for a in argv if not a.startswith("--")]
    out = None
    if "--out" in argv:
        i = argv.index("--out")
        if i + 1 >= len(argv):
            print(json.dumps({"verdict": "ERROR",
                              "reason": "out_flag_without_value"}))
            return 3
        out = argv[i + 1]
        args = [a for a in args if a != out]
    if len(args) != 1:
        print(__doc__)
        return 4
    try:
        receipt = verify_certificate(Path(args[0]).read_bytes())
    except SchemaError as e:
        print(json.dumps({"schema": "awkronos.cell-verify-result/v1",
                          "verdict": "refused", "reason": e.reason,
                          "detail": e.detail[:400]}))
        return 4
    blob = json.dumps(receipt, indent=None if quiet else 2, sort_keys=True)
    if out:
        Path(out).write_text(blob)
    if not quiet:
        print(blob)
    return CODES.get(receipt["verdict"], 3)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
