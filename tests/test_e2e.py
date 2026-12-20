import importlib.util
import json
import os
import shutil
import tempfile
import unittest
from pathlib import Path

from tilelang_verify import annotations, export_task, run_verification
from tilelang_verify.exporter import ExportError, find_cuda_home

ROOT = Path(__file__).resolve().parent.parent
HAS_LEAN = bool(os.environ.get("LEAN_BIN")) or shutil.which("lean") or (
    Path.home() / ".elan" / "bin" / "lean"
).is_file()
HAS_VERIFIER = (ROOT / "lean/.lake/build/bin/tilelang-verify").is_file() or bool(
    os.environ.get("TILELANG_VERIFY_BIN")
)

try:
    _has_tilelang = importlib.util.find_spec("tilelang") is not None
except Exception:
    _has_tilelang = False
try:
    find_cuda_home()
    _has_nvcc = True
except ExportError:
    _has_nvcc = False

HAS_TOOLCHAIN = HAS_LEAN and HAS_VERIFIER
HAS_TILELANG_EXPORT = HAS_TOOLCHAIN and _has_tilelang and _has_nvcc


@unittest.skipUnless(HAS_TOOLCHAIN, "Lean toolchain / verifier executable not available")
class EndToEndTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._tmp = tempfile.TemporaryDirectory(prefix="tlv_tests_")
        cls.tmp = Path(cls._tmp.name)
        cls._old_cache = os.environ.get("TILELANG_VERIFY_CACHE_DIR")
        os.environ["TILELANG_VERIFY_CACHE_DIR"] = str(cls.tmp / "cache")

    @classmethod
    def tearDownClass(cls):
        if cls._old_cache is None:
            os.environ.pop("TILELANG_VERIFY_CACHE_DIR", None)
        else:
            os.environ["TILELANG_VERIFY_CACHE_DIR"] = cls._old_cache
        cls._tmp.cleanup()

    def test_good_fixture_proved(self):
        report = run_verification(
            ROOT / "examples/vector_add/kernel.ptx",
            ROOT / "examples/vector_add/spec.json",
            self.tmp / "good",
            use_cache=False,
        )
        self.assertEqual(report["verdict"], "proved", report.get("reason"))
        self.assertGreaterEqual(len(report["obligations"]), 6)
        self.assertTrue(all(o["status"] == "proved" for o in report["obligations"]))
        self.assertTrue(Path(report["proof"]).is_file())

    def test_tolerance_spec_proved(self):
        spec = json.loads((ROOT / "examples/vector_add/spec.json").read_text())
        for out in spec["outputs"]:
            out["atol"] = {"n": 1, "d": 100}
            out["rtol"] = {"n": 1, "d": 100}
        spec_path = self.tmp / "spec_tol.json"
        spec_path.write_text(json.dumps(spec))
        report = run_verification(
            ROOT / "examples/vector_add/kernel.ptx",
            spec_path,
            self.tmp / "tol",
            use_cache=False,
        )
        self.assertEqual(report["verdict"], "proved", report.get("reason"))

    def test_bug_fixtures(self):
        expected = {
            "offbyone": ("bug", "bounds_read"),
            "wrong_op": ("bug", "value"),
            "race_drop_tid": ("bug", "race"),
            "write_to_readonly": ("bug", "permission"),
            "unguarded": ("bug", "bounds_read"),
            "guard_drop_tid": ("bug", "bounds_read"),
            "unsupported": ("unknown", None),
        }
        for name, (verdict, kind) in expected.items():
            with self.subTest(fixture=name):
                d = ROOT / "examples/buggy" / name
                report = run_verification(
                    d / "kernel.ptx", d / "spec.json", self.tmp / "buggy" / name, use_cache=False
                )
                self.assertEqual(report["verdict"], verdict, report.get("reason"))
                if verdict == "bug":
                    cex = report["counterexample"]
                    self.assertIsNotNone(cex)
                    self.assertEqual(cex["kind"], kind)
                    self.assertTrue(Path(cex["path"]).is_file())
                    # The counterexample file was already machine-checked by the runner;
                    # verify the report path actually points at the generated proof.
                    self.assertIn("theorem cex_", Path(cex["path"]).read_text())
                else:
                    self.assertIn("unsupported", report["reason"])

    def test_second_run_uses_cache(self):
        ptx = ROOT / "examples/vector_add/kernel.ptx"
        spec = ROOT / "examples/vector_add/spec.json"
        out1 = self.tmp / "cache_a"
        out2 = self.tmp / "cache_b"
        r1 = run_verification(ptx, spec, out1, use_cache=True)
        r2 = run_verification(ptx, spec, out2, use_cache=True)
        self.assertEqual(r1["verdict"], "proved")
        self.assertEqual(r2["verdict"], "proved")
        self.assertFalse(r1["cached"])
        self.assertTrue(r2["cached"])
        self.assertTrue((out2 / "proof.lean").is_file())

    def test_unknown_verdict_is_not_bug(self):
        # A proof obligation that fails with no counterexample must be `unknown`.
        ptx = (ROOT / "examples/buggy/offbyone/kernel.ptx").read_text()
        spec = json.loads((ROOT / "examples/buggy/offbyone/spec.json").read_text())
        # Restrict the domain so the buggy guard cannot be exhibited by the
        # bounded counterexample search (N forced to be huge).
        spec["requires"].append({"op": "ge", "args": [{"op": "var", "name": "N"}, {"op": "int", "v": 1000000}]})
        d = self.tmp / "unknown_case"
        d.mkdir(parents=True, exist_ok=True)
        (d / "kernel.ptx").write_text(ptx)
        (d / "spec.json").write_text(json.dumps(spec))
        report = run_verification(d / "kernel.ptx", d / "spec.json", d / "out", use_cache=False)
        self.assertEqual(report["verdict"], "unknown", report.get("reason"))
        self.assertIsNone(report.get("counterexample"))


@unittest.skipUnless(HAS_TILELANG_EXPORT, "TileLang / NVCC not available")
class TileLangExportTests(unittest.TestCase):
    def test_export_and_verify_subset(self):
        from tilelang_verify.cli import _load_module

        _load_module(ROOT / "examples/kernels.py")
        tasks = {t.options.name: t for t in annotations.registered_tasks()}
        self.assertIn("saxpy", tasks)
        with tempfile.TemporaryDirectory(prefix="tlv_tl_") as tmp:
            for name in ("saxpy", "f16_add"):
                out = Path(tmp) / name
                exported = export_task(tasks[name], out, use_cache=False)
                self.assertTrue(Path(exported["ptx_path"]).is_file())
                meta = json.loads(Path(exported["spec_path"]).read_text())
                self.assertEqual(meta["name"], name)
                report = run_verification(
                    exported["ptx_path"], exported["spec_path"], out, use_cache=False
                )
                self.assertEqual(report["verdict"], "proved", f"{name}: {report.get('reason')}")


if __name__ == "__main__":
    unittest.main()
