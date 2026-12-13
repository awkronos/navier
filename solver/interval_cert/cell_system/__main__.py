"""CLI: verify one certificate JSON, or classify a DIRECTORY of candidate
bundles, and print the machine receipt.

    python3 -m cell_system path/to/cert.json [--out receipt.json] [--quiet]
    python3 -m cell_system --bundle DIR [--matrix matrix.csv]
                           [--clauses clauses.csv] [--details DETDIR] [--quiet]

Single-file exit codes: 0 PASS, 1 FAIL, 2 WIDE, 3 NOT_PROVIDED/ERROR,
4 schema refusal. Directory mode: 0 = every *.json under DIR classified
(a FAIL row is a RESULT, not a crash — the matrix is the classifier's
product); 3 = DIR absent, empty of candidates or a flag is malformed;
4 = bad invocation. One command from "bytes exist" to "full classification".
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

from .schema import SchemaError
from .verify import verify_certificate

CODES = {"PASS": 0, "FAIL": 1, "WIDE": 2, "NOT_PROVIDED": 3, "ERROR": 3}


def _flag(argv: list[str], name: str) -> tuple[str | None, list[str]]:
    """Pop --NAME VALUE from argv; (None, argv) absent; ("", rest) if the
    value is missing (malformed)."""
    if name not in argv:
        return None, argv
    i = argv.index(name)
    if i + 1 >= len(argv) or argv[i + 1].startswith("--"):
        return "", argv[:i] + argv[i + 1:]
    return argv[i + 1], argv[:i] + argv[i + 2:]


def _run_bundle_dir(argv: list[str]) -> int:
    from .matrix import (classify_dir, candidate_paths, write_clauses_csv,
                         write_matrix_csv)
    quiet = "--quiet" in argv
    argv = [a for a in argv if a != "--quiet"]
    dir_, argv = _flag(argv, "--bundle")
    matrix, argv = _flag(argv, "--matrix")
    clauses, argv = _flag(argv, "--clauses")
    details, argv = _flag(argv, "--details")
    leftovers = [a for a in argv if not a.startswith("--")]
    if dir_ in (None, ""):
        print(__doc__)
        return 4
    if leftovers:
        print(json.dumps({"schema": "awkronos.cell-verify-result/v1",
                          "verdict": "refused",
                          "reason": "bundle_dir_mode_extra_args",
                          "detail": leftovers[:4]}))
        return 4
    if not Path(dir_).is_dir():
        print(json.dumps({"schema": "awkronos.cell-verify-result/v1",
                          "verdict": "refused", "reason": "not_a_directory",
                          "detail": dir_}))
        return 3
    if not candidate_paths(dir_):
        print(json.dumps({"schema": "awkronos.cell-verify-result/v1",
                          "verdict": "refused", "reason": "no_candidate_json",
                          "detail": dir_}))
        return 3
    try:
        batch = classify_dir(dir_)
    except Exception as e:
        print(json.dumps({"schema": "awkronos.cell-verify-result/v1",
                          "verdict": "ERROR",
                          "reason": f"{type(e).__name__}:{str(e)[:200]}"}))
        return 3
    if matrix:
        write_matrix_csv(batch["matrix_rows"], matrix)
    if clauses:
        write_clauses_csv(batch["clause_rows"], clauses)
    if details:
        d = Path(details)
        d.mkdir(parents=True, exist_ok=True)
        for res in batch["results"]:
            if res["receipt"] is not None:
                (d / (res["bundle"] + ".receipt.json")).write_text(
                    json.dumps(res["receipt"], indent=2, sort_keys=True))
    if not quiet:
        per_bundle = {}
        for res in batch["results"]:
            rows = res["matrix_rows"]
            verdict = rows[0]["verdict"]
            per_bundle[res["bundle"]] = {
                "verdict": verdict,
                "fields": {r["field"]: r["status"] for r in rows},
            }
        print(json.dumps({"schema": "awkronos.cell-matrix/v1",
                          "n_bundles": len(batch["results"]),
                          "n_matrix_rows": len(batch["matrix_rows"]),
                          "n_clause_rows": len(batch["clause_rows"]),
                          "bundles": per_bundle}, indent=2, sort_keys=True))
    return 0


def main(argv: list[str]) -> int:
    if "--bundle" in argv:
        return _run_bundle_dir(argv)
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
