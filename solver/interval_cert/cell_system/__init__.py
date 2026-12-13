"""CELLATTACK-1213: estate-side verifier for the fifteen-field
cell-system condition of the Alpoege-Buckmaster unforced route.

Re-derived schema (upstream repo has no license; zero proof code copied),
128-bit Arb intervals via python-flint, three-valued PASS/FAIL/WIDE
verdicts with a precision ladder and named structural residues.

Entry point: `verify_file(path)` / CLI `python3 -m cell_system cert.json`.
"""
from .verify import RESULT_SCHEMA, SCHEMA_NAME, verify_certificate, verify_file

__all__ = ["verify_certificate", "verify_file", "SCHEMA_NAME", "RESULT_SCHEMA"]
