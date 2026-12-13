"""Certificate schema for the fifteen-field cell-system condition.

Origin: the Alpoege-Buckmaster unforced route publishes the STRUCTURE of
`CellSystemCondition` (15 fields over 7 data families, their
CellLayerChallenge.lean:7027 at ad53419) but not the certificate bytes and
not a verifier. Their repo carries no license, so ZERO of their code is
copied: this schema is re-derived from the published mathematics and
implemented estate-side. Names below describe the mathematics (scalars,
enclosures, links) in our own format.

Our wire format `awkronos.cell-certificate/v1` (JSON):

{
  "schema": "awkronos.cell-certificate/v1",
  "binding": {"claim": "<str>", "published_hash": "sha256:<64hex>"?},
  "k": <int>,                                   # modes dimension
  "constants": {                                # exact decimal/rational STRINGS
     "coercivity": "3/50", "pinWeight": "1000", "weight": "39/50",
     "weightFn": "39/50", "rowWeightMax": "400.00000152587890625",
     "azimuthOrder": <int>, "twist": <int>
  },
  "adjoint_set": [ <int> ... ],
  "scalars": { "<name>": "<exact str>", ... },  # scalar block of the cert
  "per_adjoint": { "<j>": {"radius": .., "scale": .., "adjointL2": ..,
                 "adjointDefect": .., "adjointQuad": .., "adjointOffset": ..,
                 "coordBound": .., "potentialNumbers":
                    {"theta":..,"phiGrad":..,"flux":..,"remainder":..}} },
  "per_param": [ {"q": [<exact str> x k], "label": "<str>",
                  "period": .., "defectBound": .., "defectRowBound": ..,
                  "targetGapNorm": .., "multiplier": [<exact str> x k]} ],
  "param_sup": {                                 # UNIFORM envelopes over the
     "defectBound": .., "defectRowBound": .., "targetGapNorm": ..,
     "period": .., "param_sup_envelope": "<exact str>"    # whole-set claim
  },
  "coercive": {"epsSup": .., "epsGradSup": .., "ratio": ..,
              "globalError": .., "cMu0": ..},
  "shift":  {"centreSup": .., "centreGrad": .., "boxSup": .., "boxGrad": ..},
  "frozen": {"strainLower": .., "gradCubic": ..},
  "adjoint_quad": {"<j>": {"cubic": <bool>, "sizeNum": ..}},
  "kappa": {"costs": [<exact str>...], "pair_surrogate": [<exact str>...]},
  "multiplier_affine": {"A": [[<exact str> x k] x k], "b": [<exact str> x k]},
  "frame": {"matrix": [[<exact str> x k] x k], "inverse": same or "adjugate"},
  "symmetries": {"labels": ["<str>"...], "half_turn_present": <bool>},
  "grids": { "<name>": GridBlock },
  "links": [ {"kind": "bytes_eq", "a": "<gridname>", "b": "<gridname>"} ]
}

GridBlock (the function bytes of the certificate):
  values are IEEE-754 doubles — EXACT binary rationals once decoded; the
  declared envelopes carry every approximation error (representation,
  interpolation between grid points, quadrature).
{
  "kind": "scalar"|"vector"|"matrix",   # comps 1 / 3 / 9 (row-major)
  "period": "<exact str>",              # sigma period
  "shape": [n_sigma, n1, n2, n3],
  "cell": ["<exact str>", "<exact str>", "<exact str>"],  # torus side lengths
  "pointwise": "<exact str>",           # E: stored bytes enclose f at EVERY
                                        # point of the domain within E/comp
  "quadrature": "<exact str>",          # Q: |integral - grid sum| <= Q
  "data_b64": "<base64 little-endian float64>"
}

Integrity: the verifier reports the sha256 of the canonical certificate
JSON EXCLUDING the binding block, so `binding.published_hash` can pin the
exact certificate bytes it binds (the promotion law from
docs/RESULT_MAP.md).
"""
from __future__ import annotations

import base64
import hashlib
import json
import struct
from dataclasses import dataclass, field as dc_field
from fractions import Fraction
from typing import Any


SCHEMA_NAME = "awkronos.cell-certificate/v1"
RESULT_SCHEMA = "awkronos.cell-verify-result/v1"

REQUIRED_SCALARS = (
    "multiplierWeight", "gapSize", "formShift", "rowBound", "weightMax",
    "coerciveL2", "coercivePin", "coerciveTotal", "decay", "periodMax",
    "actuatorBound", "modelFormBound", "formBound", "defectMax", "sizeBound",
    "supBound", "stiffRadius", "stiffNorm", "stiffOffset",
)


class SchemaError(ValueError):
    def __init__(self, reason: str, detail: str = ""):
        super().__init__(f"{reason}: {detail}" if detail else reason)
        self.reason = reason
        self.detail = detail


@dataclass
class GridBlock:
    name: str
    kind: str
    period: Fraction
    shape: tuple[int, int, int, int]
    cell: tuple[Fraction, Fraction, Fraction]
    pointwise: Fraction
    quadrature: Fraction
    values: list[list[Fraction]]  # [point][component], exact binary rationals
    n_points: int
    weight: Fraction               # sigma_cell * y_cell volume weight
    raw: bytes = b""               # decoded little-endian float64 payload

    def point_weights(self) -> list[Fraction]:
        # uniform periodic rectangle rule: every point carries the same
        # cell volume; the declared quadrature envelope owns the error.
        return [self.weight] * self.n_points


@dataclass
class CellCertificate:
    raw_sha256: str
    k: int
    constants: dict
    adjoint_set: frozenset[int]
    scalars: dict[str, Fraction]
    per_adjoint: dict[int, dict]
    per_param: list[dict]
    param_sup: dict
    coercive: dict[str, Fraction]
    shift: dict[str, Fraction]
    frozen: dict[str, Fraction]
    adjoint_quad: dict[int, dict]
    kappa: dict
    multiplier_affine: dict | None
    frame: dict | None
    symmetries: dict
    grids: dict[str, GridBlock]
    links: list[dict]
    binding: dict = dc_field(default_factory=dict)


def _frac(x: Any, where: str) -> Fraction:
    """Exact parse. Floats REFUSED (declare decimals as strings); JSON
    numbers refused for scalars for the same reason — a float in a bound
    field is a hidden 53-bit claim."""
    if isinstance(x, str):
        try:
            return Fraction(x)
        except ValueError as e:
            raise SchemaError("bad_exact_string", f"{where}: {x!r}") from e
    if isinstance(x, bool):
        raise SchemaError("bad_exact_type", where)
    if isinstance(x, int):
        return Fraction(x)
    raise SchemaError("exact_string_required", where)


def _load_grid(name: str, g: dict) -> GridBlock:
    for key in ("kind", "period", "shape", "cell", "pointwise",
                "quadrature", "data_b64"):
        if key not in g:
            raise SchemaError("grid_missing_key", f"{name}.{key}")
    kind = g["kind"]
    comps = {"scalar": 1, "vector": 3, "matrix": 9}.get(kind)
    if comps is None:
        raise SchemaError("grid_kind_unknown", f"{name}:{kind}")
    shape = tuple(int(v) for v in g["shape"])
    if len(shape) != 4 or any(v <= 0 for v in shape):
        raise SchemaError("grid_shape_bad", f"{name}:{g['shape']}")
    n = shape[0] * shape[1] * shape[2] * shape[3]
    raw = base64.b64decode(g["data_b64"])
    if len(raw) != n * comps * 8:
        raise SchemaError("grid_length_mismatch",
                          f"{name}: {len(raw)} bytes vs {n}x{comps} f64")
    words = struct.unpack(f"<{n * comps}d", raw)
    if any(w != w or abs(w) == float("inf") for w in words):
        raise SchemaError("grid_nonfinite", name)
    vals = [[Fraction(words[i * comps + c]) for c in range(comps)]
            for i in range(n)]
    period = _frac(g["period"], f"{name}.period")
    cell = tuple(_frac(c, f"{name}.cell") for c in g["cell"])
    if period <= 0 or any(c <= 0 for c in cell):
        raise SchemaError("grid_domain_nonpositive", name)
    weight = (period / shape[0]) * (cell[0] / shape[1]) * \
             (cell[1] / shape[2]) * (cell[2] / shape[3])
    pw = _frac(g["pointwise"], f"{name}.pointwise")
    q = _frac(g["quadrature"], f"{name}.quadrature")
    if pw < 0 or q < 0:
        raise SchemaError("grid_envelope_negative", name)
    return GridBlock(
        name=name, kind=kind, period=period, shape=shape, cell=cell,
        pointwise=pw, quadrature=q,
        values=vals, n_points=n, weight=weight, raw=raw)


def canonical_bytes(obj: dict) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def load_certificate(raw: str | bytes | dict) -> CellCertificate:
    obj = json.loads(raw) if isinstance(raw, (str, bytes)) else raw
    if not isinstance(obj, dict):
        raise SchemaError("request_not_object")
    if obj.get("schema") != SCHEMA_NAME:
        raise SchemaError("schema_mismatch", repr(obj.get("schema")))
    sha = hashlib.sha256(canonical_bytes(obj)).hexdigest()
    k = int(obj.get("k", -1))
    if k <= 0 or k > 64:
        raise SchemaError("k_out_of_range", str(obj.get("k")))

    constants = obj.get("constants", {})
    cstd = {
        "coercivity": _frac(constants["coercivity"], "coercivity"),
        "pinWeight": _frac(constants["pinWeight"], "pinWeight"),
        "weight": _frac(constants["weight"], "weight"),
        "weightFn": _frac(constants.get("weightFn", "0"), "weightFn"),
        "rowWeightMax": _frac(constants.get("rowWeightMax", "0"),
                              "rowWeightMax"),
        "azimuthOrder": int(constants.get("azimuthOrder", 0)),
        "twist": int(constants.get("twist", 0)),
    }

    adjoint_set = frozenset(int(j) for j in obj.get("adjoint_set", []))
    if not adjoint_set or any(j < 0 or j >= k for j in adjoint_set):
        raise SchemaError("adjoint_set_bad", str(obj.get("adjoint_set")))

    scal_raw = obj.get("scalars", {})
    for name in REQUIRED_SCALARS:
        if name not in scal_raw:
            raise SchemaError("scalar_missing", name)
    scalars = {n: _frac(v, f"scalars.{n}") for n, v in scal_raw.items()}

    pa_raw = obj.get("per_adjoint", {})
    per_adjoint: dict[int, dict] = {}
    for j in adjoint_set:
        if str(j) not in pa_raw:
            raise SchemaError("per_adjoint_missing", str(j))
        b = pa_raw[str(j)]
        pn = b.get("potentialNumbers", {})
        per_adjoint[j] = {
            "radius": _frac(b["radius"], f"per_adjoint.{j}.radius"),
            "scale": _frac(b["scale"], f"per_adjoint.{j}.scale"),
            "adjointL2": _frac(b["adjointL2"], f"per_adjoint.{j}.adjointL2"),
            "adjointDefect": _frac(b["adjointDefect"], f"ja.{j}.defect"),
            "adjointQuad": _frac(b["adjointQuad"], f"ja.{j}.quad"),
            "adjointOffset": _frac(b["adjointOffset"], f"ja.{j}.offset"),
            "coordBound": _frac(b["coordBound"], f"ja.{j}.coordBound"),
            "potentialNumbers": {
                key: _frac(pn[key], f"ja.{j}.pn.{key}")
                for key in ("theta", "phiGrad", "flux", "remainder")},
            # raw numeric sub-dict; field 15 parses exact strings itself
            "defect": b.get("defect", {}),
        }
    # scales for ALL j (0..k-1), not only adjoint set
    for j in range(k):
        if str(j) in pa_raw and "scale" in pa_raw[str(j)]:
            if j not in per_adjoint:
                per_adjoint[j] = {}
            for key in ("scale", "radius"):
                if key in pa_raw[str(j)]:
                    per_adjoint[j][key] = _frac(
                        pa_raw[str(j)][key], f"ja.{j}.{key}")

    pp_raw = obj.get("per_param", [])
    per_param = []
    for i, b in enumerate(pp_raw):
        q = [_frac(v, f"per_param.{i}.q") for v in b["q"]]
        if len(q) != k:
            raise SchemaError("per_param_q_len", str(i))
        entry = {"label": str(b.get("label", f"q{i}")), "q": q}
        for key in ("period", "defectBound", "defectRowBound",
                    "targetGapNorm", "multiplier"):
            if key in b:
                if key == "multiplier":
                    mv = [_frac(v, f"per_param.{i}.multiplier")
                          for v in b[key]]
                    if len(mv) != k:
                        raise SchemaError("per_param_multiplier_len", str(i))
                    entry[key] = mv
                else:
                    entry[key] = _frac(b[key], f"per_param.{i}.{key}")
        per_param.append(entry)

    ps_raw = obj.get("param_sup", {})
    param_sup = {key: _frac(v, f"param_sup.{key}") for key, v in
                 ps_raw.items() if key != "param_sup_envelope"}
    if "param_sup_envelope" in ps_raw:
        param_sup["envelope"] = _frac(ps_raw["param_sup_envelope"],
                                      "param_sup_envelope")

    def _group(name):
        g = obj.get(name, {})
        return {key: _frac(v, f"{name}.{key}") for key, v in g.items()}

    grids = {n: _load_grid(n, g) for n, g in obj.get("grids", {}).items()}

    frame = None
    if "frame" in obj:
        f_raw = obj["frame"]
        mat = [[_frac(v, "frame") for v in row] for row in f_raw["matrix"]]
        inv = ([[_frac(v, "frame.inv") for v in row] for row in
                f_raw.get("inverse", [])] or None)
        frame = {"matrix": mat, "inverse": inv}

    ma = None
    if "multiplier_affine" in obj:
        m_raw = obj["multiplier_affine"]
        ma = {"A": [[_frac(v, "ma") for v in row] for row in m_raw["A"]],
              "b": [_frac(v, "ma.b") for v in m_raw["b"]]}
        if len(ma["A"]) != k or any(len(r) != k for r in ma["A"]) \
                or len(ma["b"]) != k:
            raise SchemaError("multiplier_affine_shape")

    return CellCertificate(
        raw_sha256=sha, k=k, constants=cstd, adjoint_set=adjoint_set,
        scalars=scalars, per_adjoint=per_adjoint, per_param=per_param,
        param_sup=param_sup, coercive=_group("coercive"),
        shift=_group("shift"), frozen=_group("frozen"),
        adjoint_quad={int(j): {"cubic": bool(b["cubic"]),
                               "sizeNum": _frac(b["sizeNum"], f"aq.{j}")}
                      for j, b in obj.get("adjoint_quad", {}).items()},
        kappa={"costs": [_frac(v, "kappa.cost")
                         for v in obj.get("kappa", {}).get("costs", [])],
               "pair_surrogate": [_frac(v, "kappa.pair")
                                  for v in obj.get("kappa", {}).get(
                                      "pair_surrogate", [])]},
        multiplier_affine=ma, frame=frame,
        symmetries=obj.get("symmetries", {"labels": [],
                                          "half_turn_present": False}),
        grids=grids, links=obj.get("links", []),
        binding=obj.get("binding", {}))
