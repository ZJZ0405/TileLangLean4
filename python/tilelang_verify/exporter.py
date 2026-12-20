"""TileLang -> CUDA source -> PTX + verification metadata exporter.

This module is the low-intrusion hook on the TileLang side: it takes a normal
TileLang ``PrimFunc``, lowers it with the stock TileLang pipeline, asks NVCC for
PTX, and writes the PTX together with a structured specification/metadata JSON
file.  It never changes the default compilation path.
"""

from __future__ import annotations

import glob
import hashlib
import inspect
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

from .spec import VerifyOptions
from .annotations import VerificationTask


class ExportError(RuntimeError):
    pass


def find_cuda_home() -> tuple[Path, Path]:
    """Locate a CUDA toolkit directory containing ``bin/nvcc``."""
    candidates: list[Path] = []
    for env_name in ("CUDA_HOME", "CUDA_PATH"):
        val = os.environ.get(env_name)
        if val:
            candidates.append(Path(val))
    for prefix in {sys.prefix, sys.base_prefix}:
        for pattern in (
            "lib/python*/site-packages/nvidia/*",
            "lib64/python*/site-packages/nvidia/*",
        ):
            for p in sorted(glob.glob(str(Path(prefix) / pattern))):
                candidates.append(Path(p))
    which = shutil.which("nvcc")
    if which:
        candidates.append(Path(which).resolve().parent.parent)
    for home in candidates:
        nvcc = home / "bin" / "nvcc"
        if nvcc.is_file():
            return home, nvcc
    raise ExportError(
        "could not find nvcc: install the CUDA toolkit, or set CUDA_HOME, or "
        "install the 'nvidia-cuda-nvcc' wheel in the active environment"
    )


def _configure_cuda_env() -> tuple[Path, Path]:
    cuda_home, nvcc = find_cuda_home()
    os.environ.setdefault("CUDA_HOME", str(cuda_home))
    bin_dir = str(cuda_home / "bin")
    lib_dir = str(cuda_home / "lib")
    path_parts = os.environ.get("PATH", "").split(os.pathsep)
    if bin_dir not in path_parts:
        os.environ["PATH"] = bin_dir + os.pathsep + os.environ.get("PATH", "")
    ld_parts = os.environ.get("LD_LIBRARY_PATH", "").split(os.pathsep)
    if lib_dir not in ld_parts:
        os.environ["LD_LIBRARY_PATH"] = lib_dir + os.pathsep + os.environ.get("LD_LIBRARY_PATH", "")
    return cuda_home, nvcc


def _tilelang_dirs() -> tuple[Path, Path, Path]:
    try:
        import tilelang  # type: ignore
    except Exception as exc:  # pragma: no cover - depends on env
        raise ExportError(
            f"TileLang is not importable in this environment: {exc!r}. "
            "Install the 'tilelang' wheel (and its Python dependencies) to export kernels."
        ) from exc
    tl_dir = Path(tilelang.__file__).resolve().parent
    src_inc = tl_dir / "src"
    cutlass_inc = tl_dir / "3rdparty" / "cutlass" / "include"
    if not src_inc.is_dir():
        raise ExportError(f"TileLang include directory not found: {src_inc}")
    return tl_dir, src_inc, cutlass_inc


def compile_tilelang_to_cuda(prim_func: Any, arch: str = "sm_86") -> str:
    """Lower a TileLang PrimFunc to CUDA source using the stock pipeline."""
    _configure_cuda_env()
    try:
        import tilelang  # type: ignore
    except Exception as exc:  # pragma: no cover
        raise ExportError(f"TileLang is not importable: {exc!r}") from exc
    try:
        kernel = tilelang.compile(
            prim_func,
            target={"kind": "cuda", "arch": arch},
            execution_backend="tvm_ffi",
        )
        source = kernel.get_kernel_source()
    except Exception as exc:
        raise ExportError(f"TileLang compilation failed: {exc}") from exc
    if not isinstance(source, str) or not source.strip():
        raise ExportError("TileLang returned an empty kernel source")
    return source


def nvcc_to_ptx(cuda_source: str, arch: str = "sm_86", work_dir: str | Path | None = None) -> str:
    """Compile CUDA source to PTX with NVCC (no host linking required)."""
    cuda_home, nvcc = _configure_cuda_env()
    _, src_inc, cutlass_inc = _tilelang_dirs()
    with tempfile.TemporaryDirectory(prefix="tilelang_verify_") as tmp:
        tmp_path = Path(tmp)
        cu_path = tmp_path / "kernel.cu"
        ptx_path = tmp_path / "kernel.ptx"
        cu_path.write_text(cuda_source, encoding="utf-8")
        env = dict(os.environ)
        env["PATH"] = str(nvcc.parent) + os.pathsep + env.get("PATH", "")
        ld = env.get("LD_LIBRARY_PATH", "")
        env["LD_LIBRARY_PATH"] = str(cuda_home / "lib") + (os.pathsep + ld if ld else "")
        cmd = [
            str(nvcc),
            "-std=c++20",
            "-w",
            "-ptx",
            f"-arch={arch}",
            str(cu_path),
            f"-I{src_inc}",
            f"-I{cutlass_inc}",
            "-o",
            str(ptx_path),
        ]
        proc = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=180)
        if proc.returncode != 0:
            raise ExportError(
                "nvcc -ptx failed:\n" + (proc.stderr or proc.stdout or "")[-4000:]
            )
        ptx = ptx_path.read_text(encoding="utf-8")
    if work_dir is not None:
        work = Path(work_dir)
        work.mkdir(parents=True, exist_ok=True)
        (work / "kernel.cu").write_text(cuda_source, encoding="utf-8")
        (work / "kernel.ptx").write_text(ptx, encoding="utf-8")
    return ptx


_CUDA_KERNEL_RE = re.compile(
    r'extern\s+"C"\s+__global__\s+void\s+(\w+)\s*\(([^)]*)\)', re.S
)
_PTX_ENTRY_RE = re.compile(
    r"\.visible\s+\.entry\s+(\w+)\s*\(([^)]*)\)", re.S
)


def _split_cuda_params(text: str) -> list[str]:
    parts: list[str] = []
    depth = 0
    cur = ""
    for ch in text:
        if ch in "<([":
            depth += 1
        elif ch in ">)]":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    if cur.strip():
        parts.append(cur)
    return [p.strip() for p in parts]


def _param_name(decl: str) -> str:
    decl = decl.strip()
    m = re.search(r"([A-Za-z_]\w*)\s*(?:\[[^\]]*\])?\s*$", decl)
    if not m:
        raise ExportError(f"cannot parse CUDA kernel parameter declaration: {decl!r}")
    return m.group(1)


def infer_ptx_params(
    cuda_source: str,
    ptx_text: str,
    options: VerifyOptions,
) -> tuple[str, list[str]]:
    """Infer the PTX parameter order from the generated CUDA kernel signature.

    TileLang names kernel parameters after the TIR buffers / scalar variables /
    dynamic-shape symbols, so the CUDA signature gives a reliable mapping from
    PTX parameter indices to logical names in the verification metadata.
    """
    m = _CUDA_KERNEL_RE.search(cuda_source)
    if not m:
        raise ExportError("could not find the __global__ kernel declaration in CUDA source")
    kernel_name = m.group(1)
    cuda_params = [_param_name(p) for p in _split_cuda_params(m.group(2))]

    logical: set[str] = {t.name for t in options.tensors}
    logical |= {s.name for s in options.scalars}
    logical |= set(options.symbols)
    unknown = [p for p in cuda_params if p not in logical]
    if unknown:
        raise ExportError(
            f"CUDA kernel parameters {cuda_params} include names {unknown} that are not "
            "declared in the verification specification (tensors/scalars/symbols)"
        )

    pm = _PTX_ENTRY_RE.search(ptx_text)
    if not pm:
        raise ExportError("could not find .visible .entry in generated PTX")
    ptx_entry = pm.group(1)
    ptx_param_count = len(re.findall(r"\.param\b", pm.group(2)))
    if ptx_param_count != len(cuda_params):
        raise ExportError(
            f"PTX entry '{ptx_entry}' has {ptx_param_count} parameters but CUDA kernel "
            f"'{kernel_name}' has {len(cuda_params)} ({cuda_params})"
        )

    if options.ptx_params is not None:
        if len(options.ptx_params) != len(cuda_params):
            raise ExportError(
                f"explicit ptx_params has {len(options.ptx_params)} entries but kernel has "
                f"{len(cuda_params)} parameters"
            )
        ptx_params = list(options.ptx_params)
    else:
        ptx_params = cuda_params
    return ptx_entry, ptx_params


def build_metadata(options: VerifyOptions, ptx_params: list[str]) -> dict[str, Any]:
    meta = options.to_metadata(ptx_params)
    meta["arch"] = options.arch
    return meta


def _export_key(task: VerificationTask, arch: str) -> str:
    h = hashlib.sha256()
    try:
        h.update(inspect.getsource(task.func).encode())
    except (OSError, TypeError):
        pass
    if task.source_file and Path(task.source_file).is_file():
        try:
            h.update(Path(task.source_file).read_bytes())
        except OSError:
            pass
    preview = task.options.to_metadata(task.options.ptx_params or [])
    h.update(json.dumps(preview, sort_keys=True).encode())
    h.update(arch.encode())
    try:
        import tilelang  # type: ignore
        h.update(str(getattr(tilelang, "__version__", "?")).encode())
    except Exception:
        pass
    try:
        cuda_home, nvcc = find_cuda_home()
        h.update(str(nvcc).encode())
        st = nvcc.stat()
        h.update(f"{st.st_mtime_ns}:{st.st_size}".encode())
    except ExportError:
        pass
    return h.hexdigest()


def export_task(
    task: VerificationTask,
    out_dir: str | Path,
    *,
    arch: str | None = None,
    use_cache: bool = True,
) -> dict[str, Any]:
    """Export a registered kernel builder into PTX + spec JSON artifacts."""
    out = Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    effective_arch = arch or task.options.arch
    key = _export_key(task, effective_arch)
    meta_path = out / "export_meta.json"
    ptx_path = out / "kernel.ptx"
    spec_path = out / "spec.json"
    if use_cache and meta_path.is_file() and ptx_path.is_file() and spec_path.is_file():
        try:
            prev = json.loads(meta_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            prev = {}
        if prev.get("key") == key:
            spec_meta = json.loads(spec_path.read_text(encoding="utf-8"))
            return {
                "kernel": task.options.name,
                "entry": prev.get("entry"),
                "arch": effective_arch,
                "ptx_path": str(ptx_path),
                "cuda_path": str(out / "kernel.cu"),
                "spec_path": str(spec_path),
                "metadata": spec_meta,
                "cached": True,
            }
    try:
        built = task.func()
    except Exception as exc:
        raise ExportError(f"kernel builder '{task.func.__name__}' failed: {exc}") from exc
    cuda_source = compile_tilelang_to_cuda(built, arch=effective_arch)
    ptx_text = nvcc_to_ptx(cuda_source, arch=effective_arch, work_dir=out)
    entry_name, ptx_params = infer_ptx_params(cuda_source, ptx_text, task.options)
    spec_meta = build_metadata(task.options, ptx_params)
    spec_path.write_text(
        json.dumps(spec_meta, indent=2) + "\n", encoding="utf-8"
    )
    meta_path.write_text(
        json.dumps({"key": key, "entry": entry_name, "arch": effective_arch}, indent=2) + "\n",
        encoding="utf-8",
    )
    return {
        "kernel": task.options.name,
        "entry": entry_name,
        "arch": effective_arch,
        "ptx_path": str(ptx_path),
        "cuda_path": str(out / "kernel.cu"),
        "spec_path": str(spec_path),
        "metadata": spec_meta,
        "cached": False,
    }


def export_options_metadata(
    options: VerifyOptions, ptx_params: list[str] | None = None
) -> dict[str, Any]:
    """Build metadata JSON for an already-exported PTX (no TileLang needed)."""
    if ptx_params is None:
        ptx_params = options.ptx_params or []
    return build_metadata(options, ptx_params)
