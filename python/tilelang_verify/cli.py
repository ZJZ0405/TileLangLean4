"""Command line interface for the TileLang Lean 4 verification prototype."""

from __future__ import annotations

import argparse
import importlib.util
import json
import sys
import time
from pathlib import Path
from typing import Any

from . import annotations
from .exporter import ExportError, export_task
from .runner import VerificationToolError, run_verification


def _load_module(path: Path):
    annotations.clear_registry()
    module_name = f"_tlv_target_{path.stem}"
    spec = importlib.util.spec_from_file_location(module_name, str(path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot import module from {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    spec.loader.exec_module(module)
    return module


def _print_report(report: dict[str, Any]) -> None:
    verdict = report.get("verdict", "?")
    kernel = report.get("kernel") or "kernel"
    cached = " (cached)" if report.get("cached") else ""
    obl = report.get("obligations") or []
    proved_count = sum(1 for o in obl if o.get("status") == "proved")
    print(f"[{verdict}] {kernel}{cached} — {proved_count}/{len(obl)} obligations proved")
    if verdict == "proved":
        return
    reason = report.get("reason")
    if reason:
        print(f"  reason: {reason}")
    if verdict == "bug" and report.get("counterexample"):
        cex = report["counterexample"]
        print(
            f"  counterexample: obligation={cex.get('obligation')} kind={cex.get('kind')} "
            f"model={cex.get('model')}"
        )
        print(f"  ints={cex.get('ints')} rats={cex.get('rats')}")
        print(f"  checked proof: {cex.get('path')}")
    if report.get("proof"):
        print(f"  proof: {report['proof']}")


def cmd_verify_module(args: argparse.Namespace) -> int:
    path = Path(args.path).resolve()
    if not path.is_file():
        print(f"error: module not found: {path}", file=sys.stderr)
        return 2
    try:
        _load_module(path)
    except Exception as exc:
        print(f"error: failed to import {path}: {exc}", file=sys.stderr)
        return 2
    tasks = annotations.registered_tasks()
    if not tasks:
        print(f"error: no @verify tasks registered in {path}", file=sys.stderr)
        return 2
    out_root = Path(args.out_dir).resolve() if args.out_dir else (Path.cwd() / "build" / "verify" / path.stem)
    results: list[dict[str, Any]] = []
    for task in tasks:
        task_out = out_root / task.options.name
        t0 = time.monotonic()
        try:
            exported = export_task(task, task_out, arch=args.arch, use_cache=not args.no_cache)
        except ExportError as exc:
            report = {
                "kernel": task.options.name,
                "verdict": "unknown",
                "reason": f"export: {exc}",
                "obligations": [],
                "proof": None,
                "counterexample": None,
                "cached": False,
            }
            report["timings"] = {"export": time.monotonic() - t0}
            task_out.mkdir(parents=True, exist_ok=True)
            (task_out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
            results.append(report)
            if not args.json:
                _print_report(report)
            continue
        try:
            report = run_verification(
                exported["ptx_path"],
                exported["spec_path"],
                task_out,
                use_cache=not args.no_cache,
            )
        except VerificationToolError as exc:
            report = {
                "kernel": task.options.name,
                "verdict": "unknown",
                "reason": f"tool error: {exc}",
                "obligations": [],
                "proof": None,
                "counterexample": None,
                "cached": False,
            }
        report["export"] = {
            "entry": exported.get("entry"),
            "arch": exported.get("arch"),
            "ptx": exported.get("ptx_path"),
            "spec": exported.get("spec_path"),
        }
        report["timings"] = {**report.get("timings", {}), "export": time.monotonic() - t0}
        task_out.mkdir(parents=True, exist_ok=True)
        (task_out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        results.append(report)
        if not args.json:
            _print_report(report)
    if args.json:
        print(json.dumps(results, indent=2))
    return _exit_code(results)


def cmd_verify_raw(args: argparse.Namespace) -> int:
    ptx = Path(args.ptx).resolve()
    spec = Path(args.spec).resolve()
    out = Path(args.out_dir).resolve() if args.out_dir else (Path.cwd() / "build" / "verify" / ptx.parent.name)
    try:
        report = run_verification(ptx, spec, out, use_cache=not args.no_cache)
    except VerificationToolError as exc:
        report = {
            "kernel": None,
            "verdict": "unknown",
            "reason": f"tool error: {exc}",
            "obligations": [],
            "proof": None,
            "counterexample": None,
            "cached": False,
        }
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        _print_report(report)
    return _exit_code([report])


def cmd_export(args: argparse.Namespace) -> int:
    path = Path(args.path).resolve()
    try:
        _load_module(path)
    except Exception as exc:
        print(f"error: failed to import {path}: {exc}", file=sys.stderr)
        return 2
    tasks = annotations.registered_tasks()
    if not tasks:
        print(f"error: no @verify tasks registered in {path}", file=sys.stderr)
        return 2
    out_root = Path(args.out_dir).resolve() if args.out_dir else (Path.cwd() / "build" / "export" / path.stem)
    for task in tasks:
        task_out = out_root / task.options.name
        try:
            exported = export_task(task, task_out, arch=args.arch)
        except ExportError as exc:
            print(f"[export-failed] {task.options.name}: {exc}", file=sys.stderr)
            return 2
        print(
            f"[exported] {exported['kernel']} -> {exported['ptx_path']} "
            f"(entry={exported['entry']}, arch={exported['arch']})"
        )
    return 0


def _exit_code(results: list[dict[str, Any]]) -> int:
    verdicts = {r.get("verdict") for r in results}
    if "bug" in verdicts:
        return 1
    if "unknown" in verdicts or not results:
        return 2
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="tilelang-verify",
        description="Lean 4 formal verification prototype for TileLang PTX kernels",
    )
    sub = p.add_subparsers(dest="command", required=True)

    vm = sub.add_parser("verify", help="export and verify @verify-annotated kernels in a Python module")
    vm.add_argument("path", help="Python module containing @verify kernel builders")
    vm.add_argument("--out-dir", default=None)
    vm.add_argument("--arch", default=None, help="CUDA arch, e.g. sm_86")
    vm.add_argument("--no-cache", action="store_true")
    vm.add_argument("--json", action="store_true")
    vm.set_defaults(func=cmd_verify_module)

    vr = sub.add_parser("verify-raw", help="verify an existing PTX + spec.json pair")
    vr.add_argument("--ptx", required=True)
    vr.add_argument("--spec", required=True)
    vr.add_argument("--out-dir", default=None)
    vr.add_argument("--no-cache", action="store_true")
    vr.add_argument("--json", action="store_true")
    vr.set_defaults(func=cmd_verify_raw)

    ex = sub.add_parser("export", help="export PTX and spec metadata from a kernel module")
    ex.add_argument("path", help="Python module containing @verify kernel builders")
    ex.add_argument("--out-dir", default=None)
    ex.add_argument("--arch", default=None)
    ex.set_defaults(func=cmd_export)
    return p


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())
