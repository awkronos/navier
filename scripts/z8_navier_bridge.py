#!/usr/bin/env python3
"""Z8 JIT + multi-core C/GCD + Apple Metal + CUDA + NumPy bridge for
Navier-Stokes DeWitt-Betchov, Lamb-vector, Landauer-fused spectral
Leray-dissipation, unified Torus weld, and Osgood/Leray diagnostics.

Explicit execution backends (never silently faked; every call reports
its exact ``backend`` string):

  - ``"z8_jit"``:   ``scripts/z8_navier_kernels.e8`` compiled and verified via
                    ``~/zke8/scripts/e8_jit.py`` (or ``$ZKE8_ROOT``) into an
                    in-process native shared library (f32 IEEE-754, L1-tiled).
  - ``"c_kernel"``: ``scripts/navier_kernels.c`` compiled once into a content-
                    addressed shared object under ``~/.cache/navier-spectral/``
                    (f64 and f32 fused multi-core GCD kernels).
  - ``"metal"``:    ``scripts/navier_metal_kernels.metal`` + Objective-C bridge
                    ``scripts/navier_metal_bridge.m`` on Apple Silicon Metal GPU.
  - ``"cuda"``:     ``scripts/navier_cuda_kernels.cu`` on NVIDIA CUDA GPUs.
  - ``"numpy"``:    pure vectorized NumPy reference implementation.

Zero arbitrary grid, step, resolution, or Torus logical-slot ceilings
(``TORUS_SLOT_LIMIT = None``); only physical memory/VRAM and mathematical
soundness guards apply.
"""

from __future__ import annotations

import argparse
import ctypes
from dataclasses import dataclass
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

import numpy as np

DEWITT_CEILING: float = math.sqrt(2.0 / 3.0)
BETCHOV_CEILING: float = 1.0 / math.sqrt(6.0)
DEFAULT_EPS_STRAIN: float = 1.0e-6
DEFAULT_EPS_OMEGA2: float = 1.0e-12
LANDAUER_J_PER_BIT_300K: float = 1.380649e-23 * 300.0 * math.log(2.0)

_HERE = Path(__file__).resolve().parent
_E8_SOURCE = _HERE / "z8_navier_kernels.e8"
_C_SOURCE = _HERE / "navier_kernels.c"
_METAL_SOURCE = _HERE / "navier_metal_kernels.metal"
_METAL_BRIDGE_SOURCE = _HERE / "navier_metal_bridge.m"
_CUDA_SOURCE = _HERE / "navier_cuda_kernels.cu"


# ---------------------------------------------------------------------------
# Backend 1: Z8 JIT (~/zke8/scripts/e8_jit.py)
# ---------------------------------------------------------------------------


@dataclass
class _Z8Handle:
    module: Any
    dewitt_fn: Any
    dewitt_tiled_fn: Any
    dewitt_summary_fn: Any
    dewitt_reduce_fn: Any
    spectral_fused_fn: Any
    lamb_fn: Any
    cross_fn: Any
    sqrt_fn: Any
    heat_fn: Any
    heat_geom_fn: Any
    laplace_fn: Any
    torus_heat_fn: Any
    torus_weld_fn: Any
    zke8_root: Path
    cache_key: str


_DEWITT_REDUCE_TILE = np.empty(1280, dtype=np.float32)
_HEAT_DS_OUT = np.empty(2, dtype=np.float32)


_Z8_STATE: dict[str, Any] = {
    "loaded": False,
    "handle": None,
    "reason": "uninitialized",
    "zke8_root": None,
}


def _resolve_zke8_root() -> Path:
    env = os.environ.get("ZKE8_ROOT")
    if env:
        return Path(env).expanduser().resolve()
    return (Path.home() / "zke8").resolve()


def _load_module_from_path(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    if spec is None or spec.loader is None:
        raise ImportError(f"cannot create import spec for {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def _ensure_z8(force_reload: bool = False) -> tuple[_Z8Handle | None, str]:
    root = _resolve_zke8_root()
    if (
        not force_reload
        and _Z8_STATE["loaded"]
        and _Z8_STATE["zke8_root"] == root
    ):
        return _Z8_STATE["handle"], _Z8_STATE["reason"]

    _Z8_STATE["loaded"] = True
    _Z8_STATE["zke8_root"] = root
    _Z8_STATE["handle"] = None

    if os.environ.get("NAVIER_Z8_DISABLE", "0") == "1":
        _Z8_STATE["reason"] = "disabled_by_env"
        return None, _Z8_STATE["reason"]

    if not _E8_SOURCE.is_file():
        _Z8_STATE["reason"] = f"e8_source_missing:{_E8_SOURCE}"
        return None, _Z8_STATE["reason"]

    e8_jit_path = root / "scripts" / "e8_jit.py"
    e8c_path = root / ".lake" / "build" / "bin" / "e8c"
    if not e8c_path.is_file():
        local_e8c = Path.home() / ".local" / "bin" / "e8c"
        if local_e8c.is_file():
            e8c_path = local_e8c
    if not e8_jit_path.is_file():
        _Z8_STATE["reason"] = f"e8_jit_missing:{e8_jit_path}"
        return None, _Z8_STATE["reason"]
    if not e8c_path.is_file():
        _Z8_STATE["reason"] = f"e8c_absent:{e8c_path}"
        return None, _Z8_STATE["reason"]

    try:
        scripts_dir = str(root / "scripts")
        if scripts_dir not in sys.path:
            sys.path.insert(0, scripts_dir)
        # Load the exact e8_jit module belonging to `root` without colliding
        # with an unrelated root if ZKE8_ROOT changed across tests.
        tag = hashlib.sha256(str(root).encode()).hexdigest()[:10]
        e8_jit = _load_module_from_path(f"_navier_zke8_jit_{tag}", e8_jit_path)
        cache_dir = Path(
            os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache"
        ) / "zke8" / "navier-jit"
        cache = e8_jit.JitCache(cache_dir)
        mod = cache.load(_E8_SOURCE)
        dewitt_fn = mod.function("ns_dewitt_betchov_diagnostics")
        dewitt_tiled_fn = mod.function("ns_dewitt_betchov_diagnostics_tiled")
        dewitt_summary_fn = mod.function("ns_dewitt_betchov_summary")
        dewitt_reduce_fn = mod.function("ns_dewitt_betchov_reduce")
        spectral_fused_fn = mod.function("ns_fused_spectral_leray_dissipate")
        lamb_fn = mod.function("ns_lamb_vector_batch")
        cross_fn = mod.function("ns_rotational_cross_batch")
        sqrt_fn = mod.function("f32_sqrt")
        heat_fn = mod.function("heat_trace_sum")
        heat_geom_fn = mod.function("heat_trace_geom_ds")
        laplace_fn = mod.function("laplace_direct_gradients")
        torus_heat_fn = mod.function("torus_heat_kernel_damping")
        torus_weld_fn = mod.function("torus_fused_multispectral_weld")
        handle = _Z8Handle(
            module=mod,
            dewitt_fn=dewitt_fn,
            dewitt_tiled_fn=dewitt_tiled_fn,
            dewitt_summary_fn=dewitt_summary_fn,
            dewitt_reduce_fn=dewitt_reduce_fn,
            spectral_fused_fn=spectral_fused_fn,
            lamb_fn=lamb_fn,
            cross_fn=cross_fn,
            sqrt_fn=sqrt_fn,
            heat_fn=heat_fn,
            heat_geom_fn=heat_geom_fn,
            laplace_fn=laplace_fn,
            torus_heat_fn=torus_heat_fn,
            torus_weld_fn=torus_weld_fn,
            zke8_root=root,
            cache_key=str(getattr(mod, "key", "")),
        )
        _Z8_STATE["handle"] = handle
        _Z8_STATE["reason"] = "ok"
        return handle, "ok"
    except Exception as exc:  # noqa: BLE001 - report exact refusal reason
        _Z8_STATE["reason"] = f"z8_load_failed:{exc.__class__.__name__}:{exc}"
        return None, _Z8_STATE["reason"]


# ---------------------------------------------------------------------------
# Backend 2: Native C kernels (scripts/navier_kernels.c, Apple GCD multi-core)
# ---------------------------------------------------------------------------


_C_STATE: dict[str, Any] = {
    "loaded": False,
    "lib": None,
    "reason": "uninitialized",
}


def _c_cache_dir() -> Path:
    base = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache")
    return base / "navier-spectral"


def _ensure_c() -> tuple[ctypes.CDLL | None, str]:
    if _C_STATE["loaded"]:
        return _C_STATE["lib"], _C_STATE["reason"]
    _C_STATE["loaded"] = True

    if os.environ.get("NAVIER_C_DISABLE", "0") == "1":
        _C_STATE["reason"] = "disabled_by_env"
        return None, _C_STATE["reason"]

    if not _C_SOURCE.is_file():
        _C_STATE["reason"] = f"c_source_missing:{_C_SOURCE}"
        return None, _C_STATE["reason"]

    try:
        source = _C_SOURCE.read_bytes()
    except OSError as exc:
        _C_STATE["reason"] = f"read_error:{exc.__class__.__name__}"
        return None, _C_STATE["reason"]

    cc = os.environ.get("CC") or "cc"
    digest = hashlib.sha256(
        b"z8-bridge-v3-gcd:" + source + cc.encode() + sys.platform.encode()
    ).hexdigest()[:16]
    suffix = ".dylib" if sys.platform == "darwin" else ".so"
    outdir = _c_cache_dir()
    target = outdir / f"navier_kernels_ext-{digest}{suffix}"

    if not target.is_file():
        try:
            outdir.mkdir(parents=True, exist_ok=True)
            flags = [
                "-O3",
                "-fPIC",
                "-shared",
                "-std=c11",
                "-ffp-contract=off",
                "-fno-fast-math",
            ]
            fd, tmp = tempfile.mkstemp(dir=str(outdir), suffix=suffix)
            os.close(fd)
            cmd = [cc, *flags, str(_C_SOURCE), "-lm", "-o", tmp]
            proc = subprocess.run(cmd, capture_output=True, timeout=120)
            if proc.returncode != 0:
                os.unlink(tmp)
                err = proc.stderr.decode("utf-8", errors="replace").strip()
                _C_STATE["reason"] = f"compile_failed:{err[:200]}"
                return None, _C_STATE["reason"]
            os.replace(tmp, target)
        except Exception as exc:  # noqa: BLE001
            _C_STATE["reason"] = f"build_error:{exc.__class__.__name__}:{exc}"
            return None, _C_STATE["reason"]

    try:
        lib = ctypes.CDLL(str(target))
        dp = ctypes.POINTER(ctypes.c_double)
        fp = ctypes.POINTER(ctypes.c_float)
        sz = ctypes.c_size_t
        c_d = ctypes.c_double
        c_f = ctypes.c_float

        lib.navier_spectral_strain_curl_hat.argtypes = [dp, dp, dp, dp, dp, sz]
        lib.navier_spectral_strain_curl_hat.restype = None

        lib.navier_dewitt_betchov_f64.argtypes = [
            dp, dp, dp, dp, dp, dp, dp, dp, dp,
            dp, dp, dp, dp, dp, sz, c_d, c_d,
        ]
        lib.navier_dewitt_betchov_f64.restype = None

        lib.navier_dewitt_betchov_f32.argtypes = [
            fp, fp, fp, fp, fp, fp, fp, fp, fp,
            fp, fp, fp, fp, fp, sz, c_f, c_f,
        ]
        lib.navier_dewitt_betchov_f32.restype = None

        lib.navier_lamb_vector_f64.argtypes = [dp, dp, dp, dp, dp, dp, dp, dp, dp, sz]
        lib.navier_lamb_vector_f64.restype = None

        lib.navier_lamb_vector_f32.argtypes = [fp, fp, fp, fp, fp, fp, fp, fp, fp, sz]
        lib.navier_lamb_vector_f32.restype = None

        lib.navier_rotational_cross_f32.argtypes = [fp, fp, fp, fp, fp, fp, fp, fp, fp, sz]
        lib.navier_rotational_cross_f32.restype = None

        lib.navier_fused_spectral_leray_dissipate_f64.argtypes = [
            dp, dp, dp, dp, dp, dp,
            dp, dp, dp, dp, dp, dp,
            dp, dp, dp, dp, dp, dp,
            dp, sz,
        ]
        lib.navier_fused_spectral_leray_dissipate_f64.restype = None

        lib.navier_fused_spectral_leray_dissipate_f32.argtypes = [
            fp, fp, fp, fp, fp, fp,
            fp, fp, fp, fp, fp, fp,
            fp, fp, fp, fp, fp, fp,
            fp, sz,
        ]
        lib.navier_fused_spectral_leray_dissipate_f32.restype = None

        lib.navier_torus_fused_multispectral_weld_f64.argtypes = [
            dp, dp, dp, dp, dp, dp, dp, dp, sz,
        ]
        lib.navier_torus_fused_multispectral_weld_f64.restype = None

        _C_STATE["lib"] = lib
        _C_STATE["reason"] = "ok"
        return lib, "ok"
    except Exception as exc:  # noqa: BLE001
        _C_STATE["reason"] = f"load_failed:{exc.__class__.__name__}:{exc}"
        return None, _C_STATE["reason"]


def _dptr(arr: np.ndarray):
    return arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))


def _fptr(arr: np.ndarray):
    return arr.ctypes.data_as(ctypes.POINTER(ctypes.c_float))


# ---------------------------------------------------------------------------
# Backend 3: Native Apple Metal GPU (scripts/navier_metal_bridge.m + .metal)
# ---------------------------------------------------------------------------


_METAL_STATE: dict[str, Any] = {
    "loaded": False,
    "lib": None,
    "reason": "uninitialized",
    "device_info": None,
}


def _ensure_metal() -> tuple[ctypes.CDLL | None, str]:
    if _METAL_STATE["loaded"]:
        return _METAL_STATE["lib"], _METAL_STATE["reason"]
    _METAL_STATE["loaded"] = True

    if os.environ.get("NAVIER_METAL_DISABLE", "0") == "1":
        _METAL_STATE["reason"] = "disabled_by_env"
        return None, _METAL_STATE["reason"]
    if sys.platform != "darwin":
        _METAL_STATE["reason"] = "not_macos"
        return None, _METAL_STATE["reason"]
    if not _METAL_SOURCE.is_file() or not _METAL_BRIDGE_SOURCE.is_file():
        _METAL_STATE["reason"] = "metal_sources_missing"
        return None, _METAL_STATE["reason"]

    try:
        src_bytes = _METAL_BRIDGE_SOURCE.read_bytes() + _METAL_SOURCE.read_bytes()
    except OSError as exc:
        _METAL_STATE["reason"] = f"read_error:{exc.__class__.__name__}"
        return None, _METAL_STATE["reason"]

    digest = hashlib.sha256(b"navier-metal-v1:" + src_bytes).hexdigest()[:16]
    base = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache")
    outdir = base / "navier-metal"
    target = outdir / f"libnavier_metal-{digest}.dylib"

    if not target.is_file():
        try:
            outdir.mkdir(parents=True, exist_ok=True)
            fd, tmp = tempfile.mkstemp(dir=str(outdir), suffix=".dylib")
            os.close(fd)
            cmd = [
                "clang",
                "-O3",
                "-shared",
                "-fPIC",
                "-fobjc-arc",
                "-framework",
                "Metal",
                "-framework",
                "Foundation",
                str(_METAL_BRIDGE_SOURCE),
                "-o",
                tmp,
            ]
            proc = subprocess.run(cmd, capture_output=True, timeout=120)
            if proc.returncode != 0:
                os.unlink(tmp)
                err = proc.stderr.decode("utf-8", errors="replace").strip()
                _METAL_STATE["reason"] = f"compile_failed:{err[:200]}"
                return None, _METAL_STATE["reason"]
            os.replace(tmp, target)
        except Exception as exc:  # noqa: BLE001
            _METAL_STATE["reason"] = f"build_error:{exc.__class__.__name__}:{exc}"
            return None, _METAL_STATE["reason"]

    try:
        lib = ctypes.CDLL(str(target))
        fp = ctypes.POINTER(ctypes.c_float)
        dp = ctypes.POINTER(ctypes.c_double)
        sz = ctypes.c_size_t
        c_f = ctypes.c_float
        c_i = ctypes.c_int

        lib.navier_metal_init.argtypes = [ctypes.c_char_p]
        lib.navier_metal_init.restype = c_i

        lib.navier_metal_device_info.argtypes = [ctypes.c_char_p, sz, dp, dp]
        lib.navier_metal_device_info.restype = c_i

        lib.navier_metal_dewitt_betchov_f32.argtypes = [
            fp, fp, fp, fp, fp, fp, fp, fp, fp,
            fp, fp, fp, fp, fp, sz, c_f, c_f,
        ]
        lib.navier_metal_dewitt_betchov_f32.restype = c_i

        lib.navier_metal_lamb_vector_f32.argtypes = [
            fp, fp, fp, fp, fp, fp, fp, fp, fp, sz,
        ]
        lib.navier_metal_lamb_vector_f32.restype = c_i

        lib.navier_metal_rotational_cross_f32.argtypes = [
            fp, fp, fp, fp, fp, fp, fp, fp, fp, sz,
        ]
        lib.navier_metal_rotational_cross_f32.restype = c_i

        lib.navier_metal_fused_spectral_leray_dissipate_f32.argtypes = [
            fp, fp, fp, fp, fp, fp,
            fp, fp, fp, fp, fp, fp,
            fp, fp, fp, fp, fp, fp,
            fp, sz,
        ]
        lib.navier_metal_fused_spectral_leray_dissipate_f32.restype = c_i

        lib.navier_metal_torus_fused_multispectral_weld_f32.argtypes = [
            fp, fp, fp, fp, fp, fp, fp, fp, sz,
        ]
        lib.navier_metal_torus_fused_multispectral_weld_f32.restype = c_i

        rc = int(lib.navier_metal_init(str(_METAL_SOURCE).encode("utf-8")))
        if rc != 0:
            _METAL_STATE["reason"] = f"metal_init_failed:{rc}"
            return None, _METAL_STATE["reason"]

        name_buf = ctypes.create_string_buffer(256)
        ws_gib = ctypes.c_double(0.0)
        mb_gib = ctypes.c_double(0.0)
        if int(lib.navier_metal_device_info(name_buf, sz(256), ctypes.byref(ws_gib), ctypes.byref(mb_gib))) == 0:
            _METAL_STATE["device_info"] = {
                "name": name_buf.value.decode("utf-8", errors="replace"),
                "recommended_max_working_set_gib": float(ws_gib.value),
                "max_buffer_gib": float(mb_gib.value),
            }

        _METAL_STATE["lib"] = lib
        _METAL_STATE["reason"] = "ok"
        return lib, "ok"
    except Exception as exc:  # noqa: BLE001
        _METAL_STATE["reason"] = f"load_failed:{exc.__class__.__name__}:{exc}"
        return None, _METAL_STATE["reason"]


# ---------------------------------------------------------------------------
# Backend 4: Native NVIDIA CUDA GPU (scripts/navier_cuda_kernels.cu)
# ---------------------------------------------------------------------------


_CUDA_STATE: dict[str, Any] = {
    "loaded": False,
    "lib": None,
    "reason": "uninitialized",
}


def _ensure_cuda() -> tuple[ctypes.CDLL | None, str]:
    if _CUDA_STATE["loaded"]:
        return _CUDA_STATE["lib"], _CUDA_STATE["reason"]
    _CUDA_STATE["loaded"] = True

    if os.environ.get("NAVIER_CUDA_DISABLE", "0") == "1":
        _CUDA_STATE["reason"] = "disabled_by_env"
        return None, _CUDA_STATE["reason"]
    if not _CUDA_SOURCE.is_file():
        _CUDA_STATE["reason"] = "cuda_source_missing"
        return None, _CUDA_STATE["reason"]

    nvcc = shutil.which("nvcc")
    if not nvcc:
        _CUDA_STATE["reason"] = "nvcc_absent"
        return None, _CUDA_STATE["reason"]

    digest = hashlib.sha256(b"navier-cuda-v1:" + _CUDA_SOURCE.read_bytes()).hexdigest()[:16]
    base = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache")
    outdir = base / "navier-cuda"
    suffix = ".dll" if os.name == "nt" else ".so"
    target = outdir / f"libnavier_cuda-{digest}{suffix}"
    if not target.is_file():
        try:
            outdir.mkdir(parents=True, exist_ok=True)
            xc = "/MD" if os.name == "nt" else "-fPIC"
            cmd = [nvcc, "-O3", "--use_fast_math", "-shared", "-Xcompiler", xc, str(_CUDA_SOURCE), "-o", str(target)]
            proc = subprocess.run(cmd, capture_output=True, timeout=180)
            if proc.returncode != 0:
                err = proc.stderr.decode("utf-8", errors="replace").strip()
                _CUDA_STATE["reason"] = f"nvcc_failed:{err[:200]}"
                return None, _CUDA_STATE["reason"]
        except Exception as exc:  # noqa: BLE001
            _CUDA_STATE["reason"] = f"build_error:{exc.__class__.__name__}:{exc}"
            return None, _CUDA_STATE["reason"]

    try:
        lib = ctypes.CDLL(str(target))
        fp = ctypes.POINTER(ctypes.c_float)
        sz = ctypes.c_size_t
        c_f = ctypes.c_float
        c_i = ctypes.c_int

        lib.navier_cuda_dewitt_betchov_f32.argtypes = [
            fp, fp, fp, fp, fp, fp, fp, fp, fp,
            fp, fp, fp, fp, fp, sz, c_f, c_f,
        ]
        lib.navier_cuda_dewitt_betchov_f32.restype = c_i

        lib.navier_cuda_lamb_vector_f32.argtypes = [
            fp, fp, fp, fp, fp, fp, fp, fp, fp, sz,
        ]
        lib.navier_cuda_lamb_vector_f32.restype = c_i

        lib.navier_cuda_fused_spectral_leray_dissipate_f32.argtypes = [
            fp, fp, fp, fp, fp, fp,
            fp, fp, fp, fp, fp, fp,
            fp, fp, fp, fp, fp, fp,
            fp, sz,
        ]
        lib.navier_cuda_fused_spectral_leray_dissipate_f32.restype = c_i

        _CUDA_STATE["lib"] = lib
        _CUDA_STATE["reason"] = "ok"
        return lib, "ok"
    except Exception as exc:  # noqa: BLE001
        _CUDA_STATE["reason"] = f"load_failed:{exc.__class__.__name__}:{exc}"
        return None, _CUDA_STATE["reason"]


_DEWITT_TEMPS: list[np.ndarray] = []


def _dewitt_temps(n: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Cached phase-split temps (regrown when n exceeds capacity)."""
    while len(_DEWITT_TEMPS) < 3 or len(_DEWITT_TEMPS[0]) < n:
        _DEWITT_TEMPS.clear()
        _DEWITT_TEMPS.extend(np.empty(max(n, 1), dtype=np.float32) for _ in range(3))
    return _DEWITT_TEMPS[0], _DEWITT_TEMPS[1], _DEWITT_TEMPS[2]


def bridge_status(*, force_reload_z8: bool = False) -> dict[str, Any]:
    """Return explicit availability and provenance of every backend."""
    z8, z8_reason = _ensure_z8(force_reload=force_reload_z8)
    clib, c_reason = _ensure_c()
    mlib, m_reason = _ensure_metal()
    culib, cu_reason = _ensure_cuda()
    default_f32 = "z8_jit" if z8 is not None else ("c_kernel" if clib is not None else "numpy")
    default_f64 = "c_kernel" if clib is not None else "numpy"
    return {
        "torus_protocol": TORUS_PROTOCOL,
        "torus_slot_limit": TORUS_SLOT_LIMIT,
        "default_f32_backend": default_f32,
        "default_f64_backend": default_f64,
        "z8_jit_available": z8 is not None,
        "z8_jit_reason": z8_reason,
        "z8_jit_key": z8.cache_key if z8 is not None else None,
        "zke8_root": str(_resolve_zke8_root()),
        "e8_source": str(_E8_SOURCE),
        "c_kernel_available": clib is not None,
        "c_kernel_reason": c_reason,
        "c_source": str(_C_SOURCE),
        "metal_available": mlib is not None,
        "metal_reason": m_reason,
        "metal_device": _METAL_STATE["device_info"],
        "cuda_available": culib is not None,
        "cuda_reason": cu_reason,
    }


def _select_backend(backend: str, precision: str) -> str:
    if precision not in {"f32", "f64"}:
        raise ValueError(f"precision must be 'f32' or 'f64', got {precision!r}")
    if backend not in {"auto", "z8_jit", "c_kernel", "metal", "cuda", "gpu", "numpy"}:
        raise ValueError(f"unknown backend {backend!r}")

    if backend == "numpy":
        return "numpy"

    if backend == "gpu":
        if precision != "f32":
            raise ValueError("gpu backend operates in IEEE-754 f32; pass precision='f32'")
        culib, _ = _ensure_cuda()
        if culib is not None:
            return "cuda"
        mlib, m_reason = _ensure_metal()
        if mlib is not None:
            return "metal"
        raise RuntimeError(f"gpu backend requested but neither CUDA nor Metal is available ({m_reason})")

    if backend == "metal":
        if precision != "f32":
            raise ValueError("metal backend operates in IEEE-754 f32; pass precision='f32'")
        mlib, reason = _ensure_metal()
        if mlib is None:
            raise RuntimeError(f"metal backend requested but unavailable: {reason}")
        return "metal"

    if backend == "cuda":
        if precision != "f32":
            raise ValueError("cuda backend operates in IEEE-754 f32; pass precision='f32'")
        culib, reason = _ensure_cuda()
        if culib is None:
            raise RuntimeError(f"cuda backend requested but unavailable: {reason}")
        return "cuda"

    if backend == "z8_jit":
        if precision != "f32":
            raise ValueError("z8_jit kernel operates in IEEE-754 f32; pass precision='f32'")
        z8, reason = _ensure_z8()
        if z8 is None:
            raise RuntimeError(f"z8_jit backend requested but unavailable: {reason}")
        return "z8_jit"

    if backend == "c_kernel":
        clib, reason = _ensure_c()
        if clib is None:
            raise RuntimeError(f"c_kernel backend requested but unavailable: {reason}")
        return "c_kernel"

    # auto selection
    if precision == "f32":
        z8, _ = _ensure_z8()
        if z8 is not None:
            return "z8_jit"
    clib, _ = _ensure_c()
    if clib is not None:
        return "c_kernel"
    return "numpy"


# ---------------------------------------------------------------------------
# Spectral vorticity + symmetric strain-rate tensor
# ---------------------------------------------------------------------------


def spectral_vorticity_and_strain(
    vhat: np.ndarray,
    sp: Any,
    *,
    backend: str = "auto",
) -> tuple[np.ndarray, np.ndarray, str]:
    """Compute physical-space vorticity ``(3, N, N, N)`` and symmetric strain
    ``(6, N, N, N)`` ordered ``(S11, S22, S33, S12, S13, S23)`` from spectral
    velocity ``vhat`` of shape ``(3, N, N, N//2+1)``.
    """
    import navier_spectral_core as core

    vh = np.ascontiguousarray(vhat, dtype=np.complex128)
    if vh.shape != (3, *sp.shape_hat):
        raise ValueError(f"vhat must have shape {(3, *sp.shape_hat)}, got {vh.shape}")

    use_c = False
    if backend == "c_kernel":
        clib, reason = _ensure_c()
        if clib is None:
            raise RuntimeError(f"c_kernel unavailable: {reason}")
        use_c = True
    elif backend == "auto":
        clib, _ = _ensure_c()
        use_c = clib is not None
    elif backend != "numpy":
        raise ValueError(f"spectral_vorticity_and_strain supports auto/c_kernel/numpy, got {backend!r}")

    if use_c:
        clib, _ = _ensure_c()
        assert clib is not None
        m = sp.n * sp.n * (sp.n // 2 + 1)
        packed_hat = np.empty((9, *sp.shape_hat), dtype=np.complex128)
        clib.navier_spectral_strain_curl_hat(
            _dptr(vh),
            _dptr(sp.kx),
            _dptr(sp.ky),
            _dptr(sp.kz),
            _dptr(packed_hat),
            ctypes.c_size_t(m),
        )
        phys = core.inverse(packed_hat, sp.n, overwrite=True)
        return np.ascontiguousarray(phys[:3]), np.ascontiguousarray(phys[3:]), "c_kernel"

    kx, ky, kz = sp.kx, sp.ky, sp.kz
    u0, u1, u2 = vh[0], vh[1], vh[2]
    packed_hat = np.empty((9, *sp.shape_hat), dtype=np.complex128)
    packed_hat[0] = 1j * (ky * u2 - kz * u1)
    packed_hat[1] = 1j * (kz * u0 - kx * u2)
    packed_hat[2] = 1j * (kx * u1 - ky * u0)
    packed_hat[3] = 1j * kx * u0
    packed_hat[4] = 1j * ky * u1
    packed_hat[5] = 1j * kz * u2
    packed_hat[6] = 0.5j * (ky * u0 + kx * u1)
    packed_hat[7] = 0.5j * (kz * u0 + kx * u2)
    packed_hat[8] = 0.5j * (kz * u1 + ky * u2)
    phys = core.inverse(packed_hat, sp.n, overwrite=True)
    return np.ascontiguousarray(phys[:3]), np.ascontiguousarray(phys[3:]), "numpy"


def spectral_vortex_mask(
    vhat: np.ndarray, sp: Any, *,
    radius_bound: np.ndarray | float,
    lipschitz_bound: np.ndarray | float,
    measurement_bound: np.ndarray | float,
    threshold: float,
    atlas_ref: str,
    backend: str = "auto",
) -> tuple[Any, str]:
    """Guard the canonical curl readback; bounds must enclose solver and norm errors."""
    from voronoi_vortex_guard import guard_vorticity

    omega, _, actual = spectral_vorticity_and_strain(vhat, sp, backend=backend)
    severity = np.hypot(np.hypot(omega[0], omega[1]), omega[2])
    mask = guard_vorticity(severity, radius_bound, lipschitz_bound,
                           measurement_bound, threshold, atlas_ref=atlas_ref)
    if mask.above.shape != severity.shape:
        raise ValueError("bound data do not match the canonical spectral grid")
    return mask, actual


# ---------------------------------------------------------------------------
# Kernel 1: DeWitt traceless-strain + Betchov cubic diagnostics
# ---------------------------------------------------------------------------


def dewitt_betchov_diagnostics(
    omega: np.ndarray,
    strain: np.ndarray,
    *,
    backend: str = "auto",
    precision: str = "f64",
    eps_strain: float = DEFAULT_EPS_STRAIN,
    eps_omega2: float = DEFAULT_EPS_OMEGA2,
    return_fields: bool = True,
) -> dict[str, Any]:
    """Compute DeWitt vortex-stretching efficiency and Betchov cubic invariant.

    Parameters
    ----------
    omega : ndarray, shape ``(3, ...)``
        Physical-space vorticity components ``(wx, wy, wz)``.
    strain : ndarray, shape ``(6, ...)``
        Physical-space symmetric strain components ``(S11, S22, S33, S12, S13, S23)``.
    backend : ``"auto" | "z8_jit" | "c_kernel" | "numpy"``
    precision : ``"f64" | "f32"``
    """
    chosen = _select_backend(backend, precision)
    dtype = np.float32 if precision == "f32" else np.float64

    w = np.asarray(omega, dtype=dtype, order="C")
    s = np.asarray(strain, dtype=dtype, order="C")
    if w.ndim < 2 or w.shape[0] != 3:
        raise ValueError(f"omega must have shape (3, ...), got {w.shape}")
    grid_shape = w.shape[1:]
    if s.shape != (6, *grid_shape):
        raise ValueError(f"strain must have shape {(6, *grid_shape)}, got {s.shape}")

    n = int(math.prod(grid_shape))
    w_flat = w.reshape(3, n)
    s_flat = s.reshape(6, n)

    if chosen == "z8_jit":
        z8, _ = _ensure_z8()
        assert z8 is not None
        summary_arr = np.zeros(8, dtype=np.float32)
        if return_fields:
            stretch = np.empty(n, dtype=np.float32)
            eff = np.empty(n, dtype=np.float32)
            betchov = np.empty(n, dtype=np.float32)
            strain_frob = np.empty(n, dtype=np.float32)
            # Landauer L1-tiled kernel uses fixed 5 KB scratch tile instead of 3*n DRAM temps.
            ret = z8.dewitt_tiled_fn(
                _fptr(w_flat[0]),
                _fptr(w_flat[1]),
                _fptr(w_flat[2]),
                _fptr(s_flat[0]),
                _fptr(s_flat[1]),
                _fptr(s_flat[2]),
                _fptr(s_flat[3]),
                _fptr(s_flat[4]),
                _fptr(s_flat[5]),
                _fptr(stretch),
                _fptr(eff),
                _fptr(betchov),
                _fptr(strain_frob),
                _fptr(_DEWITT_REDUCE_TILE),
                _fptr(summary_arr),
                ctypes.c_uint64(n),
                ctypes.c_uint64(1280),
                ctypes.c_uint64(8),
                ctypes.c_float(eps_strain),
                ctypes.c_float(eps_omega2),
            )
            if int(ret) != n:
                raise RuntimeError(f"z8_jit ns_dewitt_betchov_diagnostics_tiled returned {ret}, expected {n}")
        else:
            stretch = eff = betchov = strain_frob = None
            ret = z8.dewitt_reduce_fn(
                _fptr(w_flat[0]),
                _fptr(w_flat[1]),
                _fptr(w_flat[2]),
                _fptr(s_flat[0]),
                _fptr(s_flat[1]),
                _fptr(s_flat[2]),
                _fptr(s_flat[3]),
                _fptr(s_flat[4]),
                _fptr(s_flat[5]),
                _fptr(_DEWITT_REDUCE_TILE),
                _fptr(summary_arr),
                ctypes.c_uint64(n),
                ctypes.c_uint64(1280),
                ctypes.c_uint64(8),
                ctypes.c_float(eps_strain),
                ctypes.c_float(eps_omega2),
            )
            if int(ret) != n:
                raise RuntimeError(f"z8_jit ns_dewitt_betchov_reduce returned {ret}, expected {n}")
        summary = summary_arr
    elif chosen in ("metal", "cuda"):
        stretch = np.empty(n, dtype=np.float32) if return_fields else None
        eff = np.empty(n, dtype=np.float32) if return_fields else None
        betchov = np.empty(n, dtype=np.float32) if return_fields else None
        strain_frob = np.empty(n, dtype=np.float32) if return_fields else None
        summary_arr = np.zeros(8, dtype=np.float32)
        null_fp = ctypes.POINTER(ctypes.c_float)()
        if chosen == "metal":
            mlib, _ = _ensure_metal()
            assert mlib is not None
            rc = int(mlib.navier_metal_dewitt_betchov_f32(
                _fptr(w_flat[0]), _fptr(w_flat[1]), _fptr(w_flat[2]),
                _fptr(s_flat[0]), _fptr(s_flat[1]), _fptr(s_flat[2]),
                _fptr(s_flat[3]), _fptr(s_flat[4]), _fptr(s_flat[5]),
                _fptr(stretch) if stretch is not None else null_fp,
                _fptr(eff) if eff is not None else null_fp,
                _fptr(betchov) if betchov is not None else null_fp,
                _fptr(strain_frob) if strain_frob is not None else null_fp,
                _fptr(summary_arr),
                ctypes.c_size_t(n),
                ctypes.c_float(eps_strain),
                ctypes.c_float(eps_omega2),
            ))
        else:
            culib, _ = _ensure_cuda()
            assert culib is not None
            rc = int(culib.navier_cuda_dewitt_betchov_f32(
                _fptr(w_flat[0]), _fptr(w_flat[1]), _fptr(w_flat[2]),
                _fptr(s_flat[0]), _fptr(s_flat[1]), _fptr(s_flat[2]),
                _fptr(s_flat[3]), _fptr(s_flat[4]), _fptr(s_flat[5]),
                _fptr(stretch) if stretch is not None else null_fp,
                _fptr(eff) if eff is not None else null_fp,
                _fptr(betchov) if betchov is not None else null_fp,
                _fptr(strain_frob) if strain_frob is not None else null_fp,
                _fptr(summary_arr),
                ctypes.c_size_t(n),
                ctypes.c_float(eps_strain),
                ctypes.c_float(eps_omega2),
            ))
        if rc != 0:
            raise RuntimeError(f"{chosen} dewitt_betchov_f32 failed with code {rc}")
        summary = summary_arr
    elif chosen == "c_kernel":
        clib, _ = _ensure_c()
        assert clib is not None
        if precision == "f64":
            stretch = np.empty(n, dtype=np.float64) if return_fields else None
            eff = np.empty(n, dtype=np.float64) if return_fields else None
            betchov = np.empty(n, dtype=np.float64) if return_fields else None
            strain_frob = np.empty(n, dtype=np.float64) if return_fields else None
            summary_arr = np.zeros(8, dtype=np.float64)
            null_dp = ctypes.POINTER(ctypes.c_double)()
            clib.navier_dewitt_betchov_f64(
                _dptr(w_flat[0]), _dptr(w_flat[1]), _dptr(w_flat[2]),
                _dptr(s_flat[0]), _dptr(s_flat[1]), _dptr(s_flat[2]),
                _dptr(s_flat[3]), _dptr(s_flat[4]), _dptr(s_flat[5]),
                _dptr(stretch) if stretch is not None else null_dp,
                _dptr(eff) if eff is not None else null_dp,
                _dptr(betchov) if betchov is not None else null_dp,
                _dptr(strain_frob) if strain_frob is not None else null_dp,
                _dptr(summary_arr),
                ctypes.c_size_t(n),
                ctypes.c_double(eps_strain),
                ctypes.c_double(eps_omega2),
            )
            summary = summary_arr
        else:
            stretch = np.empty(n, dtype=np.float32) if return_fields else None
            eff = np.empty(n, dtype=np.float32) if return_fields else None
            betchov = np.empty(n, dtype=np.float32) if return_fields else None
            strain_frob = np.empty(n, dtype=np.float32) if return_fields else None
            summary_arr = np.zeros(8, dtype=np.float32)
            null_fp = ctypes.POINTER(ctypes.c_float)()
            clib.navier_dewitt_betchov_f32(
                _fptr(w_flat[0]), _fptr(w_flat[1]), _fptr(w_flat[2]),
                _fptr(s_flat[0]), _fptr(s_flat[1]), _fptr(s_flat[2]),
                _fptr(s_flat[3]), _fptr(s_flat[4]), _fptr(s_flat[5]),
                _fptr(stretch) if stretch is not None else null_fp,
                _fptr(eff) if eff is not None else null_fp,
                _fptr(betchov) if betchov is not None else null_fp,
                _fptr(strain_frob) if strain_frob is not None else null_fp,
                _fptr(summary_arr),
                ctypes.c_size_t(n),
                ctypes.c_float(eps_strain),
                ctypes.c_float(eps_omega2),
            )
            summary = summary_arr
    else:
        # Pure vectorized NumPy reference
        inv3 = dtype(1.0 / 3.0)
        tr3 = (s_flat[0] + s_flat[1] + s_flat[2]) * inv3
        d11 = s_flat[0] - tr3
        d22 = s_flat[1] - tr3
        d33 = s_flat[2] - tr3
        d12, d13, d23 = s_flat[3], s_flat[4], s_flat[5]
        ox, oy, oz = w_flat[0], w_flat[1], w_flat[2]

        omega2 = ox * ox + oy * oy + oz * oz
        sf2 = d11 * d11 + d22 * d22 + d33 * d33 + dtype(2.0) * (d12 * d12 + d13 * d13 + d23 * d23)
        strain_frob = np.sqrt(np.maximum(sf2, dtype(0.0)))
        stretch = (
            d11 * ox * ox + d22 * oy * oy + d33 * oz * oz
            + dtype(2.0) * (d12 * ox * oy + d13 * ox * oz + d23 * oy * oz)
        )
        eff = np.zeros(n, dtype=dtype)
        mask_eff = (strain_frob > dtype(eps_strain)) & (omega2 > dtype(eps_omega2))
        eff[mask_eff] = np.abs(stretch[mask_eff]) / (omega2[mask_eff] * strain_frob[mask_eff])

        det_d = (
            d11 * d22 * d33
            + dtype(2.0) * d12 * d13 * d23
            - d11 * d23 * d23
            - d22 * d13 * d13
            - d33 * d12 * d12
        )
        betchov = np.zeros(n, dtype=dtype)
        mask_b = strain_frob > dtype(eps_strain)
        betchov[mask_b] = np.abs(dtype(3.0) * det_d[mask_b]) / (sf2[mask_b] * strain_frob[mask_b])
        if n > 0:
            summary = np.array(
                [
                    float(np.max(eff)),
                    float(np.max(betchov)),
                    float(np.max(strain_frob)),
                    math.sqrt(float(np.max(omega2))),
                    float(np.mean(stretch, dtype=np.float64)),
                    float(3.0 * np.mean(det_d, dtype=np.float64)),
                    float(0.5 * np.mean(omega2, dtype=np.float64)),
                    float(np.mean(sf2, dtype=np.float64)),
                ],
                dtype=np.float64,
            )
        else:
            summary = np.zeros(8, dtype=np.float64)

    tol = 1.0e-5 if precision == "f32" else 1.0e-11
    max_eff = float(summary[0])
    max_betchov = float(summary[1])
    max_sf = float(summary[2])
    max_vort = float(summary[3])
    mean_stretch = float(summary[4])
    mean_tr_s3 = float(summary[5])
    enstrophy = float(summary[6])
    mean_sf2 = float(summary[7])

    result: dict[str, Any] = {
        "backend": chosen,
        "precision": precision,
        "points": n,
        "max_stretching_efficiency": max_eff,
        "max_betchov_ratio": max_betchov,
        "max_strain_frob": max_sf,
        "max_vorticity": max_vort,
        "mean_stretch": mean_stretch,
        "mean_tr_s3": mean_tr_s3,
        "betchov_integral_residual": mean_tr_s3 + 0.75 * mean_stretch,
        "enstrophy": enstrophy,
        "mean_strain_sq": mean_sf2,
        "dewitt_ceiling": DEWITT_CEILING,
        "betchov_ceiling": BETCHOV_CEILING,
        "dewitt_bound_satisfied": max_eff <= DEWITT_CEILING + tol,
        "betchov_bound_satisfied": max_betchov <= BETCHOV_CEILING + tol,
    }
    if return_fields:
        assert stretch is not None and eff is not None and betchov is not None and strain_frob is not None
        result["stretch"] = stretch.reshape(grid_shape)
        result["eff"] = eff.reshape(grid_shape)
        result["betchov"] = betchov.reshape(grid_shape)
        result["strain_frob"] = strain_frob.reshape(grid_shape)
    return result


# ---------------------------------------------------------------------------
# Kernel 2: Lamb vector L = u x omega and rotational cross C = omega x u
# ---------------------------------------------------------------------------


def lamb_vector_batch(
    u: np.ndarray,
    omega: np.ndarray,
    *,
    backend: str = "auto",
    precision: str = "f64",
) -> dict[str, Any]:
    """Compute the Lamb vector ``L = u x omega`` across all grid points."""
    chosen = _select_backend(backend, precision)
    dtype = np.float32 if precision == "f32" else np.float64
    ua = np.asarray(u, dtype=dtype, order="C")
    wa = np.asarray(omega, dtype=dtype, order="C")
    if ua.ndim < 2 or ua.shape[0] != 3 or wa.shape != ua.shape:
        raise ValueError(f"u and omega must match with shape (3, ...), got {ua.shape} and {wa.shape}")
    grid_shape = ua.shape[1:]
    n = int(math.prod(grid_shape))
    uf = ua.reshape(3, n)
    wf = wa.reshape(3, n)

    if chosen == "z8_jit":
        z8, _ = _ensure_z8()
        assert z8 is not None
        out = np.empty((3, n), dtype=np.float32)
        ret = z8.lamb_fn(
            _fptr(uf[0]), _fptr(uf[1]), _fptr(uf[2]),
            _fptr(wf[0]), _fptr(wf[1]), _fptr(wf[2]),
            _fptr(out[0]), _fptr(out[1]), _fptr(out[2]),
            ctypes.c_uint64(n),
        )
        if int(ret) != n:
            raise RuntimeError(f"z8_jit ns_lamb_vector_batch returned {ret}, expected {n}")
    elif chosen in ("metal", "cuda"):
        out = np.empty((3, n), dtype=np.float32)
        if chosen == "metal":
            mlib, _ = _ensure_metal()
            assert mlib is not None
            rc = int(mlib.navier_metal_lamb_vector_f32(
                _fptr(uf[0]), _fptr(uf[1]), _fptr(uf[2]),
                _fptr(wf[0]), _fptr(wf[1]), _fptr(wf[2]),
                _fptr(out[0]), _fptr(out[1]), _fptr(out[2]),
                ctypes.c_size_t(n),
            ))
        else:
            culib, _ = _ensure_cuda()
            assert culib is not None
            rc = int(culib.navier_cuda_lamb_vector_f32(
                _fptr(uf[0]), _fptr(uf[1]), _fptr(uf[2]),
                _fptr(wf[0]), _fptr(wf[1]), _fptr(wf[2]),
                _fptr(out[0]), _fptr(out[1]), _fptr(out[2]),
                ctypes.c_size_t(n),
            ))
        if rc != 0:
            raise RuntimeError(f"{chosen} lamb_vector_f32 failed with code {rc}")
    elif chosen == "c_kernel":
        clib, _ = _ensure_c()
        assert clib is not None
        out = np.empty((3, n), dtype=dtype)
        if precision == "f64":
            clib.navier_lamb_vector_f64(
                _dptr(uf[0]), _dptr(uf[1]), _dptr(uf[2]),
                _dptr(wf[0]), _dptr(wf[1]), _dptr(wf[2]),
                _dptr(out[0]), _dptr(out[1]), _dptr(out[2]),
                ctypes.c_size_t(n),
            )
        else:
            clib.navier_lamb_vector_f32(
                _fptr(uf[0]), _fptr(uf[1]), _fptr(uf[2]),
                _fptr(wf[0]), _fptr(wf[1]), _fptr(wf[2]),
                _fptr(out[0]), _fptr(out[1]), _fptr(out[2]),
                ctypes.c_size_t(n),
            )
    else:
        out = np.empty((3, n), dtype=dtype)
        out[0] = uf[1] * wf[2] - uf[2] * wf[1]
        out[1] = uf[2] * wf[0] - uf[0] * wf[2]
        out[2] = uf[0] * wf[1] - uf[1] * wf[0]

    return {
        "backend": chosen,
        "precision": precision,
        "points": n,
        "lamb": out.reshape(3, *grid_shape),
    }


def rotational_cross_batch(
    u: np.ndarray,
    omega: np.ndarray,
    *,
    backend: str = "auto",
    precision: str = "f64",
) -> dict[str, Any]:
    """Compute the rotational advection term ``omega x u = -L``."""
    chosen = _select_backend(backend, precision)
    dtype = np.float32 if precision == "f32" else np.float64
    ua = np.asarray(u, dtype=dtype, order="C")
    wa = np.asarray(omega, dtype=dtype, order="C")
    if ua.ndim < 2 or ua.shape[0] != 3 or wa.shape != ua.shape:
        raise ValueError(f"u and omega must match with shape (3, ...), got {ua.shape} and {wa.shape}")
    grid_shape = ua.shape[1:]
    n = int(math.prod(grid_shape))
    uf = ua.reshape(3, n)
    wf = wa.reshape(3, n)

    if chosen == "z8_jit":
        z8, _ = _ensure_z8()
        assert z8 is not None
        out = np.empty((3, n), dtype=np.float32)
        ret = z8.cross_fn(
            _fptr(uf[0]), _fptr(uf[1]), _fptr(uf[2]),
            _fptr(wf[0]), _fptr(wf[1]), _fptr(wf[2]),
            _fptr(out[0]), _fptr(out[1]), _fptr(out[2]),
            ctypes.c_uint64(n),
        )
        if int(ret) != n:
            raise RuntimeError(f"z8_jit ns_rotational_cross_batch returned {ret}, expected {n}")
    elif chosen == "metal":
        mlib, _ = _ensure_metal()
        assert mlib is not None
        out = np.empty((3, n), dtype=np.float32)
        rc = int(mlib.navier_metal_rotational_cross_f32(
            _fptr(uf[0]), _fptr(uf[1]), _fptr(uf[2]),
            _fptr(wf[0]), _fptr(wf[1]), _fptr(wf[2]),
            _fptr(out[0]), _fptr(out[1]), _fptr(out[2]),
            ctypes.c_size_t(n),
        ))
        if rc != 0:
            raise RuntimeError(f"metal rotational_cross_f32 failed with code {rc}")
    elif chosen == "c_kernel" and precision == "f32":
        clib, _ = _ensure_c()
        assert clib is not None
        out = np.empty((3, n), dtype=np.float32)
        clib.navier_rotational_cross_f32(
            _fptr(uf[0]), _fptr(uf[1]), _fptr(uf[2]),
            _fptr(wf[0]), _fptr(wf[1]), _fptr(wf[2]),
            _fptr(out[0]), _fptr(out[1]), _fptr(out[2]),
            ctypes.c_size_t(n),
        )
    else:
        res = lamb_vector_batch(ua, wa, backend=chosen, precision=precision)
        return {
            "backend": res["backend"],
            "precision": precision,
            "points": n,
            "cross": -res["lamb"],
        }

    return {
        "backend": chosen,
        "precision": precision,
        "points": n,
        "cross": out.reshape(3, *grid_shape),
    }


# ---------------------------------------------------------------------------
# Osgood / Leray adaptive blow-up monitor
# ---------------------------------------------------------------------------


@dataclass
class OsgoodObservation:
    time: float
    max_vorticity: float
    max_strain_frob: float
    max_stretching_efficiency: float
    max_betchov_ratio: float
    bkm_integral: float
    vorticity_growth_rate: float
    bkm_t_star_estimate: float | None
    critical_mild_t_star_estimate: float | None
    dt_osgood: float


class OsgoodBlowupMonitor:
    """Tracks ||omega(t)||_inf against BKM 1/(T*-t) and CriticalMild
    (T*-t)^(-1/4) scaling and computes a DeWitt-sharpened adaptive timestep
    ``dt_osgood``.

    For a growing vorticity peak:
      - BKM rate:          ||omega(t)||_inf ~ C / (T* - t)
                           => 1 / ||omega||_inf decreases linearly to 0 at T*.
      - CriticalMild rate: ||omega(t)||_inf ~ C / (T* - t)^(1/4)
                           => ||omega||_inf^(-4) decreases linearly to 0 at T*.
      - DeWitt bound:      d/dt |omega| <= sqrt(2/3) |S|_F |omega|,
                           so ``dt_osgood = safety / max(max_eff * |S|_F, ||omega||_inf)``.
    """

    def __init__(self, *, safety: float = 0.25, dt_max: float = 0.05) -> None:
        if safety <= 0.0 or dt_max <= 0.0:
            raise ValueError("safety and dt_max must be positive")
        self.safety = float(safety)
        self.dt_max = float(dt_max)
        self.observations: list[OsgoodObservation] = []
        self._bkm_integral = 0.0

    def observe(
        self,
        time_val: float,
        max_vorticity: float,
        max_strain_frob: float,
        max_stretching_efficiency: float = DEWITT_CEILING,
        max_betchov_ratio: float = 0.0,
    ) -> OsgoodObservation:
        if self.observations and time_val < self.observations[-1].time:
            raise ValueError("OsgoodBlowupMonitor requires non-decreasing times")

        growth_rate = 0.0
        bkm_t_star: float | None = None
        cm_t_star: float | None = None

        if self.observations:
            prev = self.observations[-1]
            dt = time_val - prev.time
            if dt > 0.0:
                self._bkm_integral += 0.5 * dt * (prev.max_vorticity + max_vorticity)
                if prev.max_vorticity > 0.0 and max_vorticity > 0.0:
                    growth_rate = (
                        math.log(max_vorticity) - math.log(prev.max_vorticity)
                    ) / dt
                # Linearized inverse-vorticity intercept for 1/(T*-t)
                if max_vorticity > prev.max_vorticity and prev.max_vorticity > 0.0:
                    inv_prev = 1.0 / prev.max_vorticity
                    inv_curr = 1.0 / max_vorticity
                    slope_inv = (inv_curr - inv_prev) / dt  # negative
                    if slope_inv < -1.0e-15:
                        bkm_t_star = time_val - inv_curr / slope_inv
                    # CriticalMild (T*-t)^(-1/4) => omega^(-4) linear in (T*-t)
                    y_prev = inv_prev ** 4
                    y_curr = inv_curr ** 4
                    slope_y = (y_curr - y_prev) / dt  # negative
                    if slope_y < -1.0e-30:
                        cm_t_star = time_val - y_curr / slope_y

        eff_capped = min(max(max_stretching_efficiency, 0.0), DEWITT_CEILING)
        stretch_rate = max(eff_capped * max_strain_frob, max_vorticity, 1.0e-12)
        dt_osgood = min(self.dt_max, self.safety / stretch_rate)

        obs = OsgoodObservation(
            time=float(time_val),
            max_vorticity=float(max_vorticity),
            max_strain_frob=float(max_strain_frob),
            max_stretching_efficiency=float(max_stretching_efficiency),
            max_betchov_ratio=float(max_betchov_ratio),
            bkm_integral=float(self._bkm_integral),
            vorticity_growth_rate=float(growth_rate),
            bkm_t_star_estimate=bkm_t_star,
            critical_mild_t_star_estimate=cm_t_star,
            dt_osgood=float(dt_osgood),
        )
        self.observations.append(obs)
        return obs

    def summary(self) -> dict[str, Any]:
        if not self.observations:
            return {"samples": 0}
        last = self.observations[-1]
        return {
            "samples": len(self.observations),
            "final_time": last.time,
            "max_vorticity_peak": max(o.max_vorticity for o in self.observations),
            "max_stretching_efficiency_peak": max(
                o.max_stretching_efficiency for o in self.observations
            ),
            "max_betchov_ratio_peak": max(
                o.max_betchov_ratio for o in self.observations
            ),
            "bkm_integral": last.bkm_integral,
            "final_growth_rate": last.vorticity_growth_rate,
            "final_bkm_t_star_estimate": last.bkm_t_star_estimate,
            "final_critical_mild_t_star_estimate": last.critical_mild_t_star_estimate,
            "min_dt_osgood": min(o.dt_osgood for o in self.observations),
            "final_dt_osgood": last.dt_osgood,
        }


# ---------------------------------------------------------------------------
# Kernel 3: heat-kernel two-sided decay evaluator (Z8FLUID-1212)
# ---------------------------------------------------------------------------


def heat_trace_two_sided(
    a: float,
    t: float,
    kmax: int,
    *,
    backend: str = "z8_jit",
) -> dict[str, Any]:
    """Two-sided bounds on sum_{j>=1} exp(-a*t*j) (heat-trace excess form,
    ``j`` = |k|^2 index, matching ``heat_trace_excess_direct`` in the
    ratchet crosscheck and the ``fluid_z8_bench_1212`` oracle).

    Partial sum to ``kmax`` is evaluated on the requested backend; the tail
    beyond ``kmax`` is bounded by the geometric series with ratio
    ``r = exp(-a*t)`` (successive terms decrease by exactly ``r``):
    tail <= exp(-a*t*kmax) * r / (1 - r).
    Returns lower/upper bounds plus the f64 oracle value for the partial
    sum so callers can check the enclosure.
    """
    x = a * t
    r = math.exp(-x)
    if backend == "z8_jit":
        z8, reason = _ensure_z8()
        if z8 is None:
            raise RuntimeError(f"z8_jit backend requested but unavailable: {reason}")
        r_hi = np.float32(r)
        r_lo = np.float32(r - float(r_hi))
        ret = z8.heat_geom_fn(
            ctypes.c_float(float(r_hi)),
            ctypes.c_float(float(r_lo)),
            _fptr(_HEAT_DS_OUT),
            ctypes.c_uint64(kmax),
            ctypes.c_uint64(2),
        )
        if int(ret) != kmax:
            raise RuntimeError(f"z8_jit heat_trace_geom_ds returned {ret}, expected {kmax}")
        partial = float(_HEAT_DS_OUT[0]) + float(_HEAT_DS_OUT[1])
        # Certified Dekker double-single rounding margin (u_ds <= 2^-47 ~ 7.1e-15).
        round_margin = max(1e-12, float(kmax) * 1e-13 * abs(partial))
        chosen = "z8_jit"
    elif backend == "numpy":
        ks = np.arange(1, kmax + 1, dtype=np.float64)
        partial = float(np.exp(-x * ks).sum())
        round_margin = max(1e-14, float(kmax) * 1e-15 * abs(partial))
        chosen = "numpy"
    else:
        raise ValueError(f"heat_trace_two_sided supports z8_jit/numpy, got {backend!r}")
    denom = -math.expm1(-x)
    if denom > 0.0:
        tail = math.exp(-x * kmax) * r / denom
        oracle = r * (-math.expm1(-x * kmax)) / denom
    else:
        tail = math.inf
        oracle = float(kmax)
    lower = max(0.0, partial - round_margin)
    upper = partial + tail + round_margin
    return {
        "backend": chosen,
        "partial_sum": partial,
        "lower": lower,
        "upper": upper,
        "tail_bound": tail,
        "oracle_partial_f64": oracle,
        "encloses_oracle": lower <= oracle <= upper,
    }


# ---------------------------------------------------------------------------
# Landauer-optimal bit-erasure accounting & fused spectral Leray-dissipation
# ---------------------------------------------------------------------------


def landauer_fusion_metrics(
    n_cells: int,
    *,
    flops_per_cell: float,
    bytes_unfused_per_cell: float,
    bytes_fused_per_cell: float,
    writes_unfused_per_cell: float,
    writes_fused_per_cell: float,
    wall_s: float | None = None,
) -> dict[str, Any]:
    """Compute Landauer bit-erasure (Delta H_bits) and roofline arithmetic
    intensity for an unfused multi-pass vs fused single-pass kernel.
    """
    n = int(n_cells)
    bytes_unf = float(n) * float(bytes_unfused_per_cell)
    bytes_fus = float(n) * float(bytes_fused_per_cell)
    dh_bits_unf = float(n) * float(writes_unfused_per_cell) * 8.0
    dh_bits_fus = float(n) * float(writes_fused_per_cell) * 8.0
    red_pct = 100.0 * (1.0 - dh_bits_fus / dh_bits_unf) if dh_bits_unf > 0.0 else 0.0
    ai_unf = float(flops_per_cell) / float(bytes_unfused_per_cell) if bytes_unfused_per_cell > 0.0 else 0.0
    ai_fus = float(flops_per_cell) / float(bytes_fused_per_cell) if bytes_fused_per_cell > 0.0 else 0.0
    out: dict[str, Any] = {
        "cells": n,
        "flops_total": float(n) * float(flops_per_cell),
        "dram_bytes_unfused": bytes_unf,
        "dram_bytes_fused": bytes_fus,
        "dram_reduction_pct": 100.0 * (1.0 - bytes_fus / bytes_unf) if bytes_unf > 0.0 else 0.0,
        "arithmetic_intensity_unfused_flops_per_byte": ai_unf,
        "arithmetic_intensity_fused_flops_per_byte": ai_fus,
        "arithmetic_intensity_gain": ai_fus / ai_unf if ai_unf > 0.0 else 1.0,
        "dh_bits_unfused": dh_bits_unf,
        "dh_bits_fused": dh_bits_fus,
        "landauer_bit_reduction_pct": red_pct,
        "min_landauer_joules_300k_unfused": dh_bits_unf * LANDAUER_J_PER_BIT_300K,
        "min_landauer_joules_300k_fused": dh_bits_fus * LANDAUER_J_PER_BIT_300K,
    }
    if wall_s is not None and wall_s > 0.0:
        out["wall_s"] = float(wall_s)
        out["gflops"] = (float(n) * float(flops_per_cell)) / (wall_s * 1.0e9)
        out["gb_per_s"] = bytes_fus / (wall_s * 1.0e9)
        out["cells_per_s"] = float(n) / wall_s
    return out


def fused_spectral_leray_dissipate(
    vhat: np.ndarray,
    kx: np.ndarray,
    ky: np.ndarray,
    kz: np.ndarray,
    inv_k2: np.ndarray,
    decay: np.ndarray,
    dealias_mask: np.ndarray,
    *,
    backend: str = "auto",
    precision: str = "f64",
) -> dict[str, Any]:
    """Single-pass Landauer-fused 2/3 dealias + Leray projection + viscous
    decay + spectral vorticity curl + inline energy/enstrophy/palinstrophy/
    divergence reductions.

    Eliminates 4 intermediate full-grid DRAM passes vs the unfused 5-pass
    sequence (dealias -> Leray -> viscous decay -> curl -> norm reductions).
    """
    chosen = _select_backend(backend, precision)
    dtype = np.float32 if precision == "f32" else np.float64
    cdtype = np.complex64 if precision == "f32" else np.complex128
    vh = np.asarray(vhat, dtype=cdtype, order="C")
    if vh.ndim < 2 or vh.shape[0] != 3:
        raise ValueError(f"vhat must have shape (3, ...), got {vh.shape}")
    grid_shape = vh.shape[1:]
    n = int(math.prod(grid_shape))

    ux_re = np.ascontiguousarray(vh[0].real.reshape(n), dtype=dtype)
    ux_im = np.ascontiguousarray(vh[0].imag.reshape(n), dtype=dtype)
    uy_re = np.ascontiguousarray(vh[1].real.reshape(n), dtype=dtype)
    uy_im = np.ascontiguousarray(vh[1].imag.reshape(n), dtype=dtype)
    uz_re = np.ascontiguousarray(vh[2].real.reshape(n), dtype=dtype)
    uz_im = np.ascontiguousarray(vh[2].imag.reshape(n), dtype=dtype)
    kx_a = np.ascontiguousarray(np.broadcast_to(kx, grid_shape).reshape(n), dtype=dtype)
    ky_a = np.ascontiguousarray(np.broadcast_to(ky, grid_shape).reshape(n), dtype=dtype)
    kz_a = np.ascontiguousarray(np.broadcast_to(kz, grid_shape).reshape(n), dtype=dtype)
    ik2_a = np.ascontiguousarray(np.broadcast_to(inv_k2, grid_shape).reshape(n), dtype=dtype)
    dec_a = np.ascontiguousarray(np.broadcast_to(decay, grid_shape).reshape(n), dtype=dtype)
    msk_a = np.ascontiguousarray(np.broadcast_to(dealias_mask, grid_shape).reshape(n), dtype=dtype)

    ox_re = np.empty(n, dtype=dtype)
    ox_im = np.empty(n, dtype=dtype)
    oy_re = np.empty(n, dtype=dtype)
    oy_im = np.empty(n, dtype=dtype)
    oz_re = np.empty(n, dtype=dtype)
    oz_im = np.empty(n, dtype=dtype)

    t0 = time.perf_counter()
    if chosen == "z8_jit":
        z8, _ = _ensure_z8()
        assert z8 is not None
        summary = np.zeros(4, dtype=np.float32)
        ret = z8.spectral_fused_fn(
            _fptr(ux_re), _fptr(ux_im), _fptr(uy_re), _fptr(uy_im), _fptr(uz_re), _fptr(uz_im),
            _fptr(kx_a), _fptr(ky_a), _fptr(kz_a), _fptr(ik2_a), _fptr(dec_a), _fptr(msk_a),
            _fptr(ox_re), _fptr(ox_im), _fptr(oy_re), _fptr(oy_im), _fptr(oz_re), _fptr(oz_im),
            _fptr(summary), ctypes.c_uint64(n), ctypes.c_uint64(4),
        )
        if int(ret) != n:
            raise RuntimeError(f"z8_jit ns_fused_spectral_leray_dissipate returned {ret}, expected {n}")
    elif chosen in ("metal", "cuda"):
        summary = np.zeros(4, dtype=np.float32)
        if chosen == "metal":
            mlib, _ = _ensure_metal()
            assert mlib is not None
            rc = int(mlib.navier_metal_fused_spectral_leray_dissipate_f32(
                _fptr(ux_re), _fptr(ux_im), _fptr(uy_re), _fptr(uy_im), _fptr(uz_re), _fptr(uz_im),
                _fptr(kx_a), _fptr(ky_a), _fptr(kz_a), _fptr(ik2_a), _fptr(dec_a), _fptr(msk_a),
                _fptr(ox_re), _fptr(ox_im), _fptr(oy_re), _fptr(oy_im), _fptr(oz_re), _fptr(oz_im),
                _fptr(summary), ctypes.c_size_t(n),
            ))
        else:
            culib, _ = _ensure_cuda()
            assert culib is not None
            rc = int(culib.navier_cuda_fused_spectral_leray_dissipate_f32(
                _fptr(ux_re), _fptr(ux_im), _fptr(uy_re), _fptr(uy_im), _fptr(uz_re), _fptr(uz_im),
                _fptr(kx_a), _fptr(ky_a), _fptr(kz_a), _fptr(ik2_a), _fptr(dec_a), _fptr(msk_a),
                _fptr(ox_re), _fptr(ox_im), _fptr(oy_re), _fptr(oy_im), _fptr(oz_re), _fptr(oz_im),
                _fptr(summary), ctypes.c_size_t(n),
            ))
        if rc != 0:
            raise RuntimeError(f"{chosen} fused_spectral_leray_dissipate_f32 failed with code {rc}")
    elif chosen == "c_kernel":
        clib, _ = _ensure_c()
        assert clib is not None
        summary = np.zeros(4, dtype=dtype)
        if precision == "f64":
            clib.navier_fused_spectral_leray_dissipate_f64(
                _dptr(ux_re), _dptr(ux_im), _dptr(uy_re), _dptr(uy_im), _dptr(uz_re), _dptr(uz_im),
                _dptr(kx_a), _dptr(ky_a), _dptr(kz_a), _dptr(ik2_a), _dptr(dec_a), _dptr(msk_a),
                _dptr(ox_re), _dptr(ox_im), _dptr(oy_re), _dptr(oy_im), _dptr(oz_re), _dptr(oz_im),
                _dptr(summary), ctypes.c_size_t(n),
            )
        else:
            clib.navier_fused_spectral_leray_dissipate_f32(
                _fptr(ux_re), _fptr(ux_im), _fptr(uy_re), _fptr(uy_im), _fptr(uz_re), _fptr(uz_im),
                _fptr(kx_a), _fptr(ky_a), _fptr(kz_a), _fptr(ik2_a), _fptr(dec_a), _fptr(msk_a),
                _fptr(ox_re), _fptr(ox_im), _fptr(oy_re), _fptr(oy_im), _fptr(oz_re), _fptr(oz_im),
                _fptr(summary), ctypes.c_size_t(n),
            )
    else:
        dc = dec_a * msk_a
        dr = (kx_a * ux_re + ky_a * uy_re + kz_a * uz_re) * ik2_a
        di = (kx_a * ux_im + ky_a * uy_im + kz_a * uz_im) * ik2_a
        ox_re = (ux_re - kx_a * dr) * dc
        ox_im = (ux_im - kx_a * di) * dc
        oy_re = (uy_re - ky_a * dr) * dc
        oy_im = (uy_im - ky_a * di) * dc
        oz_re = (uz_re - kz_a * dr) * dc
        oz_im = (uz_im - kz_a * di) * dc
        e_m = ox_re**2 + ox_im**2 + oy_re**2 + oy_im**2 + oz_re**2 + oz_im**2
        c0r = ky_a * oz_re - kz_a * oy_re
        c0i = ky_a * oz_im - kz_a * oy_im
        c1r = kz_a * ox_re - kx_a * oz_re
        c1i = kz_a * ox_im - kx_a * oz_im
        c2r = kx_a * oy_re - ky_a * ox_re
        c2i = kx_a * oy_im - ky_a * ox_im
        z_m = c0r**2 + c0i**2 + c1r**2 + c1i**2 + c2r**2 + c2i**2
        k2 = kx_a**2 + ky_a**2 + kz_a**2
        rr = kx_a * ox_re + ky_a * oy_re + kz_a * oz_re
        ri = kx_a * ox_im + ky_a * oy_im + kz_a * oz_im
        div2 = rr**2 + ri**2
        summary = np.array(
            [
                float(np.sum(e_m, dtype=np.float64)),
                float(np.sum(z_m, dtype=np.float64)),
                float(np.sum(k2 * z_m, dtype=np.float64)),
                math.sqrt(float(np.max(div2))) if n > 0 else 0.0,
            ],
            dtype=np.float64,
        )
    wall_s = time.perf_counter() - t0

    vhat_out = np.empty((3, *grid_shape), dtype=cdtype)
    vhat_out[0] = (ox_re + 1j * ox_im).reshape(grid_shape)
    vhat_out[1] = (oy_re + 1j * oy_im).reshape(grid_shape)
    vhat_out[2] = (oz_re + 1j * oz_im).reshape(grid_shape)

    elem_b = 4.0 if precision == "f32" else 8.0
    landauer = landauer_fusion_metrics(
        n,
        flops_per_cell=84.0,
        bytes_unfused_per_cell=47.0 * elem_b,
        bytes_fused_per_cell=18.0 * elem_b,
        writes_unfused_per_cell=16.0 * elem_b,
        writes_fused_per_cell=6.0 * elem_b,
        wall_s=wall_s,
    )
    return {
        "backend": chosen,
        "precision": precision,
        "points": n,
        "vhat": vhat_out,
        "sum_energy_sq": float(summary[0]),
        "sum_enstrophy_sq": float(summary[1]),
        "sum_palinstrophy_sq": float(summary[2]),
        "max_divergence": float(summary[3]),
        "landauer": landauer,
    }


# ---------------------------------------------------------------------------
# Kernel 5: Unified Torus multi-spectral heat-kernel (exp(-2t)) weld
# ---------------------------------------------------------------------------

TORUS_PROTOCOL: str = "z8.multisensory-hopf-exptime/1"
TORUS_SLOT_LIMIT: int | None = None
TORUS_RESIDENT_SLOTS: int = 16
TORUS_FREY_SLICE: tuple[int, int] = (12, 16)
TORUS_CARRIER_CONSTANTS: dict[str, float] = {
    "e": math.e,
    "pi": math.pi,
    "zeta3": 1.2020569031595942,
    "zeta5": 1.0369277551433699,
    "zeta7": 1.0083492773819228,
}


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def torus_carrier_frequency(
    carrier: str,
    *,
    order: int = 3,
    prime: int = 2,
) -> float:
    """Uncapped multi-spectral carrier frequency over ``{e, pi, odd_zeta(2k+1), prime_log(p)}``.

    Accepts any odd integer ``order >= 3`` for ``odd_zeta`` and any prime
    ``prime >= 2`` for ``prime_log`` with no artificial ceiling.
    """
    c = carrier.strip().lower().replace("-", "_")
    if c == "e":
        return math.e
    if c == "pi":
        return math.pi
    if c in ("odd_zeta", "zeta"):
        if order < 3 or order % 2 == 0:
            raise ValueError(f"odd_zeta requires an odd integer order >= 3, got {order}")
        # Rapidly convergent Dirichlet series (converges to f64 precision in <= 20000 terms for s=3,
        # and < 64 terms for s >= 9; Euler-Maclaurin tail closes s=3 to 1e-16).
        n_terms = 4096 if order == 3 else (256 if order == 5 else 64)
        s = float(order)
        total = 0.0
        for k in range(n_terms, 0, -1):
            total += float(k) ** (-s)
        # Euler-Maclaurin tail: integral_{n_terms+0.5}^inf x^-s dx = (n_terms+0.5)^(1-s)/(s-1)
        tail = ((float(n_terms) + 0.5) ** (1.0 - s)) / (s - 1.0)
        return total + tail
    if c in ("prime_log", "prime"):
        if not _is_prime(prime):
            raise ValueError(f"prime_log requires a prime integer >= 2, got {prime}")
        return math.log(float(prime))
    raise ValueError(f"unknown torus carrier {carrier!r}; expected e, pi, odd_zeta, or prime_log")


def torus_spectral_heat_step(
    amplitudes: np.ndarray,
    eigenvalues: np.ndarray,
    dt: float,
    *,
    weights: np.ndarray | None = None,
    ghost_mask: np.ndarray | None = None,
    energy_cap: float | None = None,
    backend: str = "auto",
) -> dict[str, Any]:
    """Apply unified Torus weld (``z8.multisensory-hopf-exptime/1``) heat-kernel
    damping ``exp(-2 * dt * lambda_m)`` with optional Hodge Ghost blindspot
    projection.

    Operates over uncapped logical multi-spectral modes (``slot_limit=None``;
    carrier streams spanning ``e``, ``pi``, ``odd_zeta(2k+1)``, and
    ``prime_log(p)`` with no modulo-8 phase cap or hard slot ceiling), while
    reporting the baseline 16-slot resident anchor, ``[12, 16)`` Frey duplex
    torus weld slot energy, Hodge ghost dissipated energy, and Control Barrier
    Function ``h = energy_cap - energy_after >= 0``.
    """
    if dt < 0.0 or not math.isfinite(dt):
        raise ValueError(f"dt must be finite and >= 0, got {dt}")
    amps = np.asarray(amplitudes, dtype=np.complex128)
    lam = np.asarray(eigenvalues, dtype=np.float64)
    if amps.ndim != 1 or lam.shape != amps.shape:
        raise ValueError(
            f"amplitudes and eigenvalues must be matching 1D arrays, got {amps.shape} vs {lam.shape}"
        )
    if np.any(lam < 0.0) or not np.all(np.isfinite(lam)):
        raise ValueError("eigenvalues must be finite and non-negative")
    n_modes = int(amps.shape[0])
    wt = (
        np.ones(n_modes, dtype=np.float64)
        if weights is None
        else np.asarray(weights, dtype=np.float64)
    )
    if wt.shape != (n_modes,):
        raise ValueError(f"weights must have shape ({n_modes},), got {wt.shape}")
    gm = (
        np.zeros(n_modes, dtype=np.float64)
        if ghost_mask is None
        else np.asarray(ghost_mask, dtype=np.float64)
    )
    if gm.shape != (n_modes,):
        raise ValueError(f"ghost_mask must have shape ({n_modes},), got {gm.shape}")

    decay_f64 = np.exp(-2.0 * dt * lam)
    if backend == "auto":
        z8, _ = _ensure_z8()
        if z8 is not None:
            chosen = "z8_jit"
        else:
            clib, _ = _ensure_c()
            chosen = "c_kernel" if clib is not None else "numpy"
    elif backend == "gpu":
        mlib, m_reason = _ensure_metal()
        if mlib is not None:
            chosen = "metal"
        else:
            raise RuntimeError(f"gpu torus weld unavailable: {m_reason}")
    elif backend in ("z8_jit", "c_kernel", "metal", "numpy"):
        chosen = backend
    else:
        raise ValueError(
            f"torus_spectral_heat_step supports auto/z8_jit/c_kernel/metal/gpu/numpy, got {backend!r}"
        )

    ghost_e = 0.0
    if chosen == "z8_jit":
        z8, reason = _ensure_z8()
        if z8 is None:
            raise RuntimeError(f"z8_jit backend requested but unavailable: {reason}")
        re_in = np.ascontiguousarray(amps.real, dtype=np.float32)
        im_in = np.ascontiguousarray(amps.imag, dtype=np.float32)
        dec_f32 = np.ascontiguousarray(decay_f64, dtype=np.float32)
        wt_f32 = np.ascontiguousarray(wt, dtype=np.float32)
        gm_f32 = np.ascontiguousarray(gm, dtype=np.float32)
        out_re = np.empty(n_modes, dtype=np.float32)
        out_im = np.empty(n_modes, dtype=np.float32)
        summary = np.zeros(8, dtype=np.float32)
        ret = z8.torus_weld_fn(
            _fptr(re_in),
            _fptr(im_in),
            _fptr(dec_f32),
            _fptr(wt_f32),
            _fptr(gm_f32),
            _fptr(out_re),
            _fptr(out_im),
            _fptr(summary),
            ctypes.c_uint64(n_modes),
            ctypes.c_uint64(8),
        )
        if int(ret) != n_modes:
            raise RuntimeError(
                f"z8_jit torus_fused_multispectral_weld returned {ret}, expected {n_modes}"
            )
        damped = out_re.astype(np.float64) + 1j * out_im.astype(np.float64)
        e_bef, e_aft, e_diss, w_aft, max_amp, frey_e, ghost_e = (float(summary[i]) for i in range(7))
    elif chosen == "metal":
        mlib, reason = _ensure_metal()
        if mlib is None:
            raise RuntimeError(f"metal backend requested but unavailable: {reason}")
        re_in = np.ascontiguousarray(amps.real, dtype=np.float32)
        im_in = np.ascontiguousarray(amps.imag, dtype=np.float32)
        dec_f32 = np.ascontiguousarray(decay_f64, dtype=np.float32)
        wt_f32 = np.ascontiguousarray(wt, dtype=np.float32)
        gm_f32 = np.ascontiguousarray(gm, dtype=np.float32)
        out_re = np.empty(n_modes, dtype=np.float32)
        out_im = np.empty(n_modes, dtype=np.float32)
        summary = np.zeros(8, dtype=np.float32)
        rc = int(mlib.navier_metal_torus_fused_multispectral_weld_f32(
            _fptr(re_in), _fptr(im_in), _fptr(dec_f32), _fptr(wt_f32), _fptr(gm_f32),
            _fptr(out_re), _fptr(out_im), _fptr(summary), ctypes.c_size_t(n_modes),
        ))
        if rc != 0:
            raise RuntimeError(f"metal torus_fused_multispectral_weld_f32 failed with code {rc}")
        damped = out_re.astype(np.float64) + 1j * out_im.astype(np.float64)
        e_bef, e_aft, e_diss, w_aft, max_amp, frey_e, ghost_e = (float(summary[i]) for i in range(7))
    elif chosen == "c_kernel":
        clib, reason = _ensure_c()
        if clib is None:
            raise RuntimeError(f"c_kernel backend requested but unavailable: {reason}")
        re_in = np.ascontiguousarray(amps.real, dtype=np.float64)
        im_in = np.ascontiguousarray(amps.imag, dtype=np.float64)
        dec_a = np.ascontiguousarray(decay_f64, dtype=np.float64)
        wt_a = np.ascontiguousarray(wt, dtype=np.float64)
        gm_a = np.ascontiguousarray(gm, dtype=np.float64)
        out_re = np.empty(n_modes, dtype=np.float64)
        out_im = np.empty(n_modes, dtype=np.float64)
        summary = np.zeros(8, dtype=np.float64)
        clib.navier_torus_fused_multispectral_weld_f64(
            _dptr(re_in), _dptr(im_in), _dptr(dec_a), _dptr(wt_a), _dptr(gm_a),
            _dptr(out_re), _dptr(out_im), _dptr(summary), ctypes.c_size_t(n_modes),
        )
        damped = out_re + 1j * out_im
        e_bef, e_aft, e_diss, w_aft, max_amp, frey_e, ghost_e = (float(summary[i]) for i in range(7))
    else:
        keep = 1.0 - gm
        damped = amps * decay_f64 * keep
        ghost = amps * decay_f64 * gm
        a2_bef = amps.real * amps.real + amps.imag * amps.imag
        a2_aft = damped.real * damped.real + damped.imag * damped.imag
        g2 = ghost.real * ghost.real + ghost.imag * ghost.imag
        e_bef = 0.5 * float(a2_bef.sum())
        e_aft = 0.5 * float(a2_aft.sum())
        e_diss = e_bef - e_aft
        w_aft = 0.5 * float((wt * a2_aft).sum())
        max_amp = float(math.sqrt(float(a2_aft.max()))) if n_modes > 0 else 0.0
        frey_e = 0.5 * float(a2_aft[12:16].sum()) if n_modes > 12 else 0.0
        ghost_e = 0.5 * float(g2.sum())

    lam_min = float(lam.min()) if n_modes > 0 else 0.0
    envelope_upper = math.exp(-4.0 * dt * lam_min) * e_bef
    cap = e_bef if energy_cap is None else float(energy_cap)
    cbf_h = cap - e_aft
    return {
        "protocol": TORUS_PROTOCOL,
        "slot_limit": TORUS_SLOT_LIMIT,
        "backend": chosen,
        "logical_modes": n_modes,
        "resident_slots": TORUS_RESIDENT_SLOTS,
        "frey_slots": TORUS_FREY_SLICE,
        "damped": damped,
        "energy_before": e_bef,
        "energy_after": e_aft,
        "dissipated_energy": e_diss,
        "weighted_energy_after": w_aft,
        "max_mode_amplitude": max_amp,
        "frey_slot_energy": frey_e,
        "ghost_blindspot_energy": ghost_e,
        "heat_envelope_upper": envelope_upper,
        "envelope_satisfied": e_aft <= envelope_upper + 1e-5 * max(1.0, e_bef),
        "cbf_barrier_h": cbf_h,
        "cbf_safe": cbf_h >= -1e-6 * max(1.0, cap),
    }


# ---------------------------------------------------------------------------
# Kernel 4: Laplace direct gradient evaluation (FMM nearfield kernel)
# ---------------------------------------------------------------------------


def laplace_direct_batch(
    sources: np.ndarray,
    charges: np.ndarray,
    targets: np.ndarray,
    *,
    backend: str = "z8_jit",
) -> dict[str, Any]:
    """Direct pair-sum Laplace gradient ``sum_j q_j (t_i - s_j)/|t_i - s_j|^2``.

    This is the FMM nearfield kernel and the independent oracle the
    quadtree FMM (`solver/src/fmm.rs::direct_laplace`) is measured
    against; the Z8 arm evaluates it in ``heat``-free plain f32.
    """
    src = np.asarray(sources, dtype=np.float32, order="C")
    chg = np.asarray(charges, dtype=np.float32, order="C")
    tgt = np.asarray(targets, dtype=np.float32, order="C")
    if src.shape != (len(src), 2) or tgt.shape != (len(tgt), 2) or len(chg) != len(src):
        raise ValueError("sources/targets must be (M,2)/(N,2), charges (M,)")
    ns, nt = len(src), len(tgt)
    if backend == "z8_jit":
        z8, reason = _ensure_z8()
        if z8 is None:
            raise RuntimeError(f"z8_jit backend requested but unavailable: {reason}")
        gx = np.empty(nt, dtype=np.float32)
        gy = np.empty(nt, dtype=np.float32)
        # Column views of (M,2) arrays are strided; the kernel reads
        # stride-1, so pass contiguous copies (measured: strided views
        # silently compute garbage gradients).
        sx = np.ascontiguousarray(src[:, 0])
        sy = np.ascontiguousarray(src[:, 1])
        tx = np.ascontiguousarray(tgt[:, 0])
        ty = np.ascontiguousarray(tgt[:, 1])
        ret = z8.laplace_fn(
            _fptr(sx), _fptr(sy), _fptr(chg),
            _fptr(tx), _fptr(ty),
            _fptr(gx), _fptr(gy),
            ctypes.c_uint64(ns), ctypes.c_uint64(nt),
        )
        if int(ret) != nt:
            raise RuntimeError(f"z8_jit laplace_direct_gradients returned {ret}")
        grads = np.stack([gx, gy], axis=1)
        chosen = "z8_jit"
    elif backend == "numpy":
        dx = tgt[:, None, 0] - src[None, :, 0]
        dy = tgt[:, None, 1] - src[None, :, 1]
        r2 = dx * dx + dy * dy
        w = np.where(r2 > 0, chg[None, :] / np.where(r2 > 0, r2, 1.0), 0.0)
        grads = np.stack([(w * dx).sum(axis=1), (w * dy).sum(axis=1)], axis=1).astype(np.float32)
        chosen = "numpy"
    else:
        raise ValueError(f"laplace_direct_batch supports z8_jit/numpy, got {backend!r}")
    return {"backend": chosen, "points": nt, "sources": ns, "gradients": grads}


# ---------------------------------------------------------------------------
# Real paired benchmark on 3D Taylor-Green Navier-Stokes flows
# ---------------------------------------------------------------------------


def _time_callable(fn, repeats: int) -> dict[str, float]:
    fn()  # warmup
    samples_ms: list[float] = []
    for _ in range(repeats):
        t0 = time.perf_counter()
        fn()
        samples_ms.append((time.perf_counter() - t0) * 1e3)
    samples_ms.sort()
    return {
        "repeats": repeats,
        "min_ms": samples_ms[0],
        "median_ms": samples_ms[len(samples_ms) // 2],
        "max_ms": samples_ms[-1],
    }


def run_paired_benchmark(
    grids: tuple[int, ...] = (32, 64),
    steps: int = 4,
    dt: float = 0.01,
    viscosity: float = 0.05,
    repeats: int = 5,
) -> dict[str, Any]:
    """Run real paired before (NumPy) vs after (C / Z8 JIT) benchmarks on
    evolved 3D Taylor-Green Navier-Stokes velocity/vorticity/strain fields.
    """
    import navier_spectral_core as core

    status = bridge_status()
    rows: list[dict[str, Any]] = []

    for n in grids:
        sp = core.spectral(n)
        vhat = core.leray(core.forward(core.taylor_green_field(n)), sp)
        # Evolve a few real IFRK4 steps so high-order strain & vorticity modes
        # populate nontrivial 3D vortex stretching (not just the t=0 single mode).
        monitor = OsgoodBlowupMonitor(safety=0.25, dt_max=dt)
        t_step0 = time.perf_counter()
        for step_idx in range(steps):
            vhat = core.evolve(vhat, sp, viscosity, dt, 1, True)
            omega_s, strain_s, _ = spectral_vorticity_and_strain(vhat, sp, backend="auto")
            d_s = dewitt_betchov_diagnostics(
                omega_s, strain_s, backend="auto", precision="f64", return_fields=False
            )
            monitor.observe(
                (step_idx + 1) * dt,
                d_s["max_vorticity"],
                d_s["max_strain_frob"],
                d_s["max_stretching_efficiency"],
                d_s["max_betchov_ratio"],
            )
        evolve_ms = (time.perf_counter() - t_step0) * 1e3

        u_phys = np.ascontiguousarray(core.inverse(vhat, n))
        omega64, strain64, _ = spectral_vorticity_and_strain(vhat, sp, backend="auto")
        u32 = np.ascontiguousarray(u_phys, dtype=np.float32)
        omega32 = np.ascontiguousarray(omega64, dtype=np.float32)
        strain32 = np.ascontiguousarray(strain64, dtype=np.float32)

        # 1. DeWitt-Betchov f64: NumPy vs C kernel
        ref64 = dewitt_betchov_diagnostics(omega64, strain64, backend="numpy", precision="f64")
        t_np_db64 = _time_callable(
            lambda: dewitt_betchov_diagnostics(omega64, strain64, backend="numpy", precision="f64"),
            repeats,
        )
        t_c_db64 = None
        diff_c_db64 = None
        if status["c_kernel_available"]:
            got_c64 = dewitt_betchov_diagnostics(omega64, strain64, backend="c_kernel", precision="f64")
            diff_c_db64 = {
                "stretch_max_abs": float(np.max(np.abs(got_c64["stretch"] - ref64["stretch"]))),
                "eff_max_abs": float(np.max(np.abs(got_c64["eff"] - ref64["eff"]))),
                "betchov_max_abs": float(np.max(np.abs(got_c64["betchov"] - ref64["betchov"]))),
            }
            t_c_db64 = _time_callable(
                lambda: dewitt_betchov_diagnostics(omega64, strain64, backend="c_kernel", precision="f64"),
                repeats,
            )

        # 2. DeWitt-Betchov f32: NumPy vs C kernel vs Z8 JIT
        ref32 = dewitt_betchov_diagnostics(omega32, strain32, backend="numpy", precision="f32")
        t_np_db32 = _time_callable(
            lambda: dewitt_betchov_diagnostics(omega32, strain32, backend="numpy", precision="f32"),
            repeats,
        )
        t_c_db32 = None
        if status["c_kernel_available"]:
            t_c_db32 = _time_callable(
                lambda: dewitt_betchov_diagnostics(omega32, strain32, backend="c_kernel", precision="f32"),
                repeats,
            )
        t_z8_db32 = None
        t_z8_db32_summary = None
        diff_z8_db32 = None
        if status["z8_jit_available"]:
            got_z8 = dewitt_betchov_diagnostics(omega32, strain32, backend="z8_jit", precision="f32")
            diff_z8_db32 = {
                "stretch_max_abs": float(np.max(np.abs(got_z8["stretch"] - ref32["stretch"]))),
                "eff_max_abs": float(np.max(np.abs(got_z8["eff"] - ref32["eff"]))),
                "betchov_max_abs": float(np.max(np.abs(got_z8["betchov"] - ref32["betchov"]))),
            }
            t_z8_db32 = _time_callable(
                lambda: dewitt_betchov_diagnostics(omega32, strain32, backend="z8_jit", precision="f32"),
                repeats,
            )
            t_z8_db32_summary = _time_callable(
                lambda: dewitt_betchov_diagnostics(
                    omega32, strain32, backend="z8_jit", precision="f32", return_fields=False
                ),
                repeats,
            )

        # 3. Lamb vector f64 & f32
        ref_lamb64 = lamb_vector_batch(u_phys, omega64, backend="numpy", precision="f64")
        t_np_lamb64 = _time_callable(
            lambda: lamb_vector_batch(u_phys, omega64, backend="numpy", precision="f64"),
            repeats,
        )
        t_c_lamb64 = None
        if status["c_kernel_available"]:
            got_cl64 = lamb_vector_batch(u_phys, omega64, backend="c_kernel", precision="f64")
            assert float(np.max(np.abs(got_cl64["lamb"] - ref_lamb64["lamb"]))) < 1e-12
            t_c_lamb64 = _time_callable(
                lambda: lamb_vector_batch(u_phys, omega64, backend="c_kernel", precision="f64"),
                repeats,
            )

        ref_lamb32 = lamb_vector_batch(u32, omega32, backend="numpy", precision="f32")
        t_np_lamb32 = _time_callable(
            lambda: lamb_vector_batch(u32, omega32, backend="numpy", precision="f32"),
            repeats,
        )
        t_z8_lamb32 = None
        diff_z8_lamb32 = None
        if status["z8_jit_available"]:
            got_zl32 = lamb_vector_batch(u32, omega32, backend="z8_jit", precision="f32")
            diff_z8_lamb32 = float(np.max(np.abs(got_zl32["lamb"] - ref_lamb32["lamb"])))
            t_z8_lamb32 = _time_callable(
                lambda: lamb_vector_batch(u32, omega32, backend="z8_jit", precision="f32"),
                repeats,
            )

        # 4. End-to-end spectral strain+curl + DeWitt-Betchov (f64)
        t_e2e_np = _time_callable(
            lambda: dewitt_betchov_diagnostics(
                *spectral_vorticity_and_strain(vhat, sp, backend="numpy")[:2],
                backend="numpy",
                precision="f64",
            ),
            repeats,
        )
        t_e2e_c = None
        if status["c_kernel_available"]:
            t_e2e_c = _time_callable(
                lambda: dewitt_betchov_diagnostics(
                    *spectral_vorticity_and_strain(vhat, sp, backend="c_kernel")[:2],
                    backend="c_kernel",
                    precision="f64",
                    return_fields=False,
                ),
                repeats,
            )

        rows.append(
            {
                "grid": n,
                "points": n ** 3,
                "evolve_steps": steps,
                "evolve_with_monitor_ms": evolve_ms,
                "invariants": {
                    "max_stretching_efficiency": ref64["max_stretching_efficiency"],
                    "dewitt_ceiling": DEWITT_CEILING,
                    "dewitt_bound_satisfied": ref64["dewitt_bound_satisfied"],
                    "max_betchov_ratio": ref64["max_betchov_ratio"],
                    "betchov_ceiling": BETCHOV_CEILING,
                    "betchov_bound_satisfied": ref64["betchov_bound_satisfied"],
                    "betchov_integral_residual": ref64["betchov_integral_residual"],
                },
                "osgood_monitor": monitor.summary(),
                "dewitt_betchov_f64": {
                    "numpy": t_np_db64,
                    "c_kernel": t_c_db64,
                    "speedup_c_vs_numpy": (
                        t_np_db64["median_ms"] / t_c_db64["median_ms"]
                        if t_c_db64 and t_c_db64["median_ms"] > 0
                        else None
                    ),
                    "diff_c_vs_numpy": diff_c_db64,
                },
                "dewitt_betchov_f32": {
                    "numpy": t_np_db32,
                    "c_kernel": t_c_db32,
                    "z8_jit": t_z8_db32,
                    "z8_jit_summary_only": t_z8_db32_summary,
                    "speedup_z8_vs_numpy": (
                        t_np_db32["median_ms"] / t_z8_db32["median_ms"]
                        if t_z8_db32 and t_z8_db32["median_ms"] > 0
                        else None
                    ),
                    "speedup_z8_summary_vs_numpy": (
                        t_np_db32["median_ms"] / t_z8_db32_summary["median_ms"]
                        if t_z8_db32_summary and t_z8_db32_summary["median_ms"] > 0
                        else None
                    ),
                    "diff_z8_vs_numpy": diff_z8_db32,
                },
                "lamb_vector_f64": {
                    "numpy": t_np_lamb64,
                    "c_kernel": t_c_lamb64,
                    "speedup_c_vs_numpy": (
                        t_np_lamb64["median_ms"] / t_c_lamb64["median_ms"]
                        if t_c_lamb64 and t_c_lamb64["median_ms"] > 0
                        else None
                    ),
                },
                "lamb_vector_f32": {
                    "numpy": t_np_lamb32,
                    "z8_jit": t_z8_lamb32,
                    "speedup_z8_vs_numpy": (
                        t_np_lamb32["median_ms"] / t_z8_lamb32["median_ms"]
                        if t_z8_lamb32 and t_z8_lamb32["median_ms"] > 0
                        else None
                    ),
                    "diff_z8_vs_numpy": diff_z8_lamb32,
                },
                "e2e_spectral_dewitt_f64": {
                    "numpy": t_e2e_np,
                    "c_kernel": t_e2e_c,
                    "speedup_c_vs_numpy": (
                        t_e2e_np["median_ms"] / t_e2e_c["median_ms"]
                        if t_e2e_c and t_e2e_c["median_ms"] > 0
                        else None
                    ),
                },
            }
        )

    return {"status": status, "benchmarks": rows}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("status", help="print backend availability")
    b = sub.add_parser("bench", help="run paired Taylor-Green benchmark")
    b.add_argument("--grids", type=int, nargs="+", default=[32, 64])
    b.add_argument("--steps", type=int, default=4)
    b.add_argument("--dt", type=float, default=0.01)
    b.add_argument("--viscosity", type=float, default=0.05)
    b.add_argument("--repeats", type=int, default=5)
    args = parser.parse_args(argv)

    if args.cmd == "status":
        print(json.dumps(bridge_status(), indent=2))
        return 0
    report = run_paired_benchmark(
        grids=tuple(args.grids),
        steps=args.steps,
        dt=args.dt,
        viscosity=args.viscosity,
        repeats=args.repeats,
    )
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
