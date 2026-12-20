"""End-to-end verification driver: verifier executable + Lean proof checking,
counterexample validation, verdict classification, and proof caching.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

PACKAGE_DIR = Path(__file__).resolve().parent
REPO_ROOT = PACKAGE_DIR.parent.parent
DEFAULT_VERIFIER_BIN = REPO_ROOT / "lean" / ".lake" / "build" / "bin" / "tilelang-verify"
SCHEMA_VERSION = "tlv-v0.1"


class VerificationToolError(RuntimeError):
    pass


def find_lean_bin() -> str:
    env = os.environ.get("LEAN_BIN")
    if env and Path(env).is_file():
        return env
    which = shutil.which("lean")
    if which:
        return which
    candidate = Path.home() / ".elan" / "bin" / "lean"
    if candidate.is_file():
        return str(candidate)
    raise VerificationToolError(
        "could not find the Lean executable: set LEAN_BIN or install Lean 4 via elan"
    )


def find_verifier_bin() -> str:
    env = os.environ.get("TILELANG_VERIFY_BIN")
    if env and Path(env).is_file():
        return env
    if DEFAULT_VERIFIER_BIN.is_file():
        return str(DEFAULT_VERIFIER_BIN)
    raise VerificationToolError(
        f"Lean verifier executable not found at {DEFAULT_VERIFIER_BIN}; "
        "build it with `lake build` in the lean/ directory or set TILELANG_VERIFY_BIN"
    )


_FILE_HASH_CACHE: dict[tuple[str, int, int], str] = {}
_LEAN_VERSION_CACHE: dict[str, str] = {}


def _file_hash(path: str) -> str:
    try:
        st = os.stat(path)
        key = (path, st.st_mtime_ns, st.st_size)
    except OSError:
        key = (path, 0, 0)
    cached = _FILE_HASH_CACHE.get(key)
    if cached is not None:
        return cached
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    digest = h.hexdigest()
    _FILE_HASH_CACHE[key] = digest
    return digest


def _run_lean(lean_bin: str, proof_path: str, cwd: str | None = None,
              timeout: int = 300) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [lean_bin, proof_path],
        capture_output=True,
        text=True,
        cwd=cwd,
        timeout=timeout,
    )


_ERROR_RE = re.compile(
    r"^(?P<file>.*?):(?P<line>\d+):(?P<col>\d+):\s*error(?:\([^)]*\))?:\s*(?P<msg>.*)$"
)


def _parse_lean_errors(output: str) -> list[dict[str, Any]]:
    errors: list[dict[str, Any]] = []
    for line in output.splitlines():
        m = _ERROR_RE.match(line.strip())
        if m:
            errors.append(
                {
                    "line": int(m.group("line")),
                    "col": int(m.group("col")),
                    "message": m.group("msg"),
                }
            )
    return errors


def _parse_proof_markers(proof_text: str) -> tuple[list[dict[str, Any]], dict[str, tuple[int, int]]]:
    obligations: list[dict[str, Any]] = []
    ranges: dict[str, tuple[int, int]] = {}
    current: dict[str, Any] | None = None
    for lineno, line in enumerate(proof_text.splitlines(), start=1):
        m = re.match(r"--\s*TL_OBLIGATION_BEGIN\s+(\S+)\s+(\S+)", line)
        if m:
            current = {
                "id": m.group(1),
                "kind": m.group(2),
                "start_line": lineno,
            }
            obligations.append(current)
            continue
        m = re.match(r"--\s*TL_OBLIGATION_END\s+(\S+)", line)
        if m and current is not None and m.group(1) == current["id"]:
            ranges[current["id"]] = (current["start_line"], lineno)
            current = None
    return obligations, ranges


def _lean_version(lean_bin: str) -> str:
    cached = _LEAN_VERSION_CACHE.get(lean_bin)
    if cached is not None:
        return cached
    try:
        proc = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, timeout=30)
        version = (proc.stdout or proc.stderr).strip()
    except Exception:
        version = "unknown"
    _LEAN_VERSION_CACHE[lean_bin] = version
    return version


def _write_json(path: Path, data: Any) -> None:
    path.write_text(json.dumps(data, indent=2, sort_keys=False) + "\n", encoding="utf-8")


def _invoke_verifier(
    verifier_bin: str, args: list[str], timeout: int = 300
) -> dict[str, Any]:
    proc = subprocess.run(
        [verifier_bin] + args, capture_output=True, text=True, timeout=timeout
    )
    out = proc.stdout.strip()
    if not out:
        raise VerificationToolError(
            f"tilelang-verify {args[0]} produced no output (rc={proc.returncode}): "
            f"{proc.stderr[-2000:]}"
        )
    try:
        return json.loads(out.splitlines()[-1])
    except json.JSONDecodeError as exc:
        raise VerificationToolError(
            f"could not parse verifier JSON output ({exc}): {out[-2000:]}\n{proc.stderr[-1000:]}"
        ) from exc


def _cache_key(ptx_text: str, spec_text: str, lean_bin: str, verifier_bin: str) -> str:
    h = hashlib.sha256()
    h.update(SCHEMA_VERSION.encode())
    h.update(b"\0ptx\0")
    h.update(ptx_text.encode())
    h.update(b"\0spec\0")
    h.update(spec_text.encode())
    h.update(b"\0lean\0")
    h.update(_lean_version(lean_bin).encode())
    h.update(b"\0verifier\0")
    h.update(_file_hash(verifier_bin).encode())
    return h.hexdigest()


def _cache_root() -> Path:
    env = os.environ.get("TILELANG_VERIFY_CACHE_DIR")
    if env:
        return Path(env)
    return Path.home() / ".cache" / "tilelang_verify"


def run_verification(
    ptx_path: str | Path,
    spec_path: str | Path,
    out_dir: str | Path,
    *,
    use_cache: bool = True,
) -> dict[str, Any]:
    """Verify one exported kernel artifact pair and return a verdict report."""
    ptx_path = Path(ptx_path).resolve()
    spec_path = Path(spec_path).resolve()
    out = Path(out_dir).resolve()
    out.mkdir(parents=True, exist_ok=True)

    ptx_text = ptx_path.read_text(encoding="utf-8")
    spec_text = spec_path.read_text(encoding="utf-8")
    verifier_bin = find_verifier_bin()
    lean_bin = find_lean_bin()

    cache_dir = _cache_root() / _cache_key(ptx_text, spec_text, lean_bin, verifier_bin)
    report_path = out / "report.json"
    if use_cache and (cache_dir / "verdict.json").is_file():
        cached = json.loads((cache_dir / "verdict.json").read_text(encoding="utf-8"))
        # copy cached artifacts into the requested output directory
        for name in ("proof.lean", "cex.lean"):
            src = cache_dir / name
            if src.is_file():
                shutil.copy2(src, out / name)
        report = dict(cached)
        report["cached"] = True
        for key in ("proof", "counterexample"):
            val = report.get(key)
            if isinstance(val, dict) and val.get("path"):
                report[key] = dict(val)
                report[key]["path"] = str(out / Path(val["path"]).name)
        if isinstance(report.get("proof"), str):
            report["proof"] = str(out / Path(report["proof"]).name)
        report["out_dir"] = str(out)
        _write_json(report_path, report)
        return report

    timings: dict[str, float] = {}
    proof_path = out / "proof.lean"
    cex_path = out / "cex.lean"
    for stale in (proof_path, cex_path):
        if stale.exists():
            stale.unlink()

    t0 = time.monotonic()
    try:
        emit = _invoke_verifier(
            verifier_bin,
            ["emit", "--ptx", str(ptx_path), "--spec", str(spec_path), "--proof", str(proof_path)],
        )
    except (VerificationToolError, subprocess.TimeoutExpired) as exc:
        report = _mk_report(None, "unknown", f"verifier failed to emit obligations: {exc}", out)
        _write_json(report_path, report)
        return report
    timings["emit"] = time.monotonic() - t0

    if emit.get("status") != "ok":
        stage = emit.get("stage", "emit")
        reason = emit.get("reason", "unknown verifier error")
        report = _mk_report(None, "unknown", f"{stage}: {reason}", out)
        report["timings"] = timings
        _write_json(report_path, report)
        return report

    obligations = emit.get("obligations", [])
    proof_text = proof_path.read_text(encoding="utf-8")
    markers, ranges = _parse_proof_markers(proof_text)

    t0 = time.monotonic()
    proc = _run_lean(lean_bin, str(proof_path), timeout=600)
    timings["lean"] = time.monotonic() - t0
    errors = _parse_lean_errors((proc.stdout or "") + "\n" + (proc.stderr or ""))

    if proc.returncode == 0 and not errors:
        report = {
            "kernel": emit.get("kernel"),
            "verdict": "proved",
            "reason": None,
            "cached": False,
            "paths": emit.get("paths"),
            "obligations": [
                {"id": o.get("id"), "kind": o.get("kind"), "status": "proved"}
                for o in obligations
            ],
            "proof": str(proof_path),
            "counterexample": None,
            "timings": timings,
            "out_dir": str(out),
        }
        if use_cache:
            _store_cache(cache_dir, report, out)
        _write_json(report_path, report)
        return report

    # Some obligation(s) failed to discharge. Map Lean error lines back to obligations.
    failed_ids: list[str] = []
    for err in errors:
        for obl_id, (start, end) in ranges.items():
            if start <= err["line"] <= end and obl_id not in failed_ids:
                failed_ids.append(obl_id)
    obl_kind = {o.get("id"): o.get("kind") for o in obligations}
    first_error = errors[0]["message"] if errors else (proc.stderr or proc.stdout)[-400:]

    if not failed_ids and errors:
        report = _mk_report(
            emit.get("kernel"),
            "unknown",
            f"Lean rejected the generated proof file outside a known obligation: {first_error}",
            out,
        )
        report["obligations"] = obligations
        report["proof"] = str(proof_path)
        report["timings"] = timings
        report["lean_errors"] = errors[:10]
        _write_json(report_path, report)
        return report

    if not failed_ids:
        report = _mk_report(
            emit.get("kernel"),
            "unknown",
            f"Lean exited with code {proc.returncode} but no error line was parsed",
            out,
        )
        report["timings"] = timings
        _write_json(report_path, report)
        return report

    # Try to obtain a machine-checked counterexample for each failed obligation.
    # A failed `coverage_guard` only refutes the user-supplied witness hint; it
    # does not by itself witness a kernel bug, so it is reported as `unknown`.
    cex_info: dict[str, Any] | None = None
    cex_notes: list[str] = []
    cex_candidates = [i for i in failed_ids if obl_kind.get(i) != "coverage_guard"]
    hint_only = all(obl_kind.get(i) == "coverage_guard" for i in failed_ids)
    if hint_only:
        cex_notes.append(
            "coverage witness hint did not verify; supply/correct the witness mapping "
            "in the output specification (this is an incomplete proof, not a bug witness)"
        )
    for obl_id in cex_candidates:
        try:
            cex_json = _invoke_verifier(
                verifier_bin,
                [
                    "cex",
                    "--ptx", str(ptx_path),
                    "--spec", str(spec_path),
                    "--oblig", obl_id,
                    "--proof", str(cex_path),
                ],
            )
        except (VerificationToolError, subprocess.TimeoutExpired) as exc:
            cex_notes.append(f"cex invocation failed for {obl_id}: {exc}")
            continue
        if cex_json.get("status") == "ok" and cex_json.get("found"):
            cex_proc = _run_lean(lean_bin, str(cex_path), timeout=120)
            if cex_proc.returncode == 0:
                cex_info = {
                    "obligation": obl_id,
                    "kind": cex_json.get("kind", obl_kind.get(obl_id)),
                    "model": cex_json.get("model"),
                    "ints": cex_json.get("ints", {}),
                    "rats": cex_json.get("rats", {}),
                    "theorem": cex_json.get("theorem"),
                    "path": str(cex_path),
                }
                break
            else:
                cex_notes.append(
                    f"counterexample proof for {obl_id} failed Lean check: "
                    + ((cex_proc.stdout or "") + (cex_proc.stderr or ""))[-300:]
                )
        else:
            cex_notes.append(f"no bounded counterexample found for {obl_id}")

    failed_summary = ", ".join(f"{i} ({obl_kind.get(i, '?')})" for i in failed_ids)
    if cex_info is not None:
        report = {
            "kernel": emit.get("kernel"),
            "verdict": "bug",
            "reason": (
                f"machine-checked counterexample to obligation {cex_info['obligation']} "
                f"({cex_info['kind']})"
            ),
            "cached": False,
            "paths": emit.get("paths"),
            "obligations": [
                {
                    "id": o.get("id"),
                    "kind": o.get("kind"),
                    "status": "bug" if o.get("id") == cex_info["obligation"] else "proved",
                }
                for o in obligations
            ],
            "proof": str(proof_path),
            "counterexample": cex_info,
            "failed_obligations": failed_ids,
            "lean_errors": errors[:10],
            "timings": timings,
            "out_dir": str(out),
        }
    else:
        reasons = "; ".join(cex_notes) if cex_notes else "no counterexample search attempted"
        report = {
            "kernel": emit.get("kernel"),
            "verdict": "unknown",
            "reason": (
                f"proof obligation(s) not discharged: {failed_summary}. {reasons}. "
                f"First Lean error: {first_error}"
            ),
            "cached": False,
            "paths": emit.get("paths"),
            "obligations": [
                {
                    "id": o.get("id"),
                    "kind": o.get("kind"),
                    "status": "unknown" if o.get("id") in failed_ids else "proved",
                }
                for o in obligations
            ],
            "proof": str(proof_path),
            "counterexample": None,
            "failed_obligations": failed_ids,
            "lean_errors": errors[:10],
            "timings": timings,
            "out_dir": str(out),
        }
    if use_cache:
        _store_cache(cache_dir, report, out)
    _write_json(report_path, report)
    return report


def _mk_report(kernel: str | None, verdict: str, reason: str, out: Path) -> dict[str, Any]:
    return {
        "kernel": kernel,
        "verdict": verdict,
        "reason": reason,
        "cached": False,
        "paths": None,
        "obligations": [],
        "proof": None,
        "counterexample": None,
        "timings": {},
        "out_dir": str(out),
    }


def _store_cache(cache_dir: Path, report: dict[str, Any], out_dir: Path) -> None:
    try:
        cache_dir.mkdir(parents=True, exist_ok=True)
        cached = json.loads(json.dumps(report))
        cached["cached"] = False
        # rewrite artifact paths to cache-relative names for portability
        proof = out_dir / "proof.lean"
        if proof.is_file():
            shutil.copy2(proof, cache_dir / "proof.lean")
            cached["proof"] = str(cache_dir / "proof.lean")
        cex = cached.get("counterexample")
        if isinstance(cex, dict):
            proof_file = out_dir / "cex.lean"
            if proof_file.is_file():
                shutil.copy2(proof_file, cache_dir / "cex.lean")
                cex["path"] = str(cache_dir / "cex.lean")
        _write_json(cache_dir / "verdict.json", cached)
    except OSError:
        # Caching is best-effort and must not affect correctness of verification.
        pass
