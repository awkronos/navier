"""ab15: standalone 15-field verifier for the Alpoge-Buckmaster
CellSystemCondition (Navier-Stokes blow-up certificate format), 128-bit Arb.

verdict vocabulary (per field): PASS / FAIL / UNDECIDED / STRUCT.
See README.md for provenance and one-command usage."""
from . import arbcore, chain, profile, spec  # noqa: F401
