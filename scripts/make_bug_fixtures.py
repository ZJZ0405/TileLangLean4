#!/usr/bin/env python3
"""Create bug-injected PTX fixtures from a verified baseline kernel.

The baseline is the real TileLang -> NVCC PTX for `vector_add` exported by
`python -m tilelang_verify export examples/kernels.py`.  Mutations only edit
PTX text, keeping the original spec.json unchanged, so every fixture is a
known bug relative to the same specification.
"""

from __future__ import annotations

import argparse
import json
import re
import shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--baseline", default=str(ROOT / "build/verify/kernels/vector_add"))
    ap.add_argument("--out", default=str(ROOT / "examples/buggy"))
    args = ap.parse_args()
    base = Path(args.baseline)
    out = Path(args.out)
    ptx = (base / "kernel.ptx").read_text()
    spec = (base / "spec.json").read_text()

    variants: dict[str, tuple[str, str]] = {}

    # 1. off-by-one guard: `>= N` exit becomes `> N` exit, allowing idx == N.
    off = re.sub(r"setp\.ge\.s32(\s+)%p1, %r5, %r3;", r"setp.gt.s32\1%p1, %r5, %r3;", ptx)
    assert off != ptx
    variants["offbyone"] = (off, "guard allows idx == N -> OOB access")

    # 2. wrong arithmetic operator: add -> sub.
    wrong = re.sub(r"add\.f32(\s+)%f3, %f2, %f1;", r"sub.f32\1%f3, %f2, %f1;", ptx)
    assert wrong != ptx
    variants["wrong_op"] = (wrong, "computes A - B instead of A + B")

    # 3a. drop thread index from the guard index (keeps address correct).
    guard_tid = re.sub(r"add\.s32(\s+)%r5, %r4, %r2;", r"mov.u32\1%r5, %r4;", ptx)
    assert guard_tid != ptx
    variants["guard_drop_tid"] = (guard_tid, "guard ignores threadIdx.x -> OOB access allowed")

    # 3b. drop thread index from the address computation: all threads in a block
    #     write the same element -> write-write data race and missing coverage.
    race = re.sub(r"add\.s64(\s+)%rd7, %rd5, %rd6;", r"mov.u64\1%rd7, %rd5;", ptx)
    assert race != ptx
    variants["race_drop_tid"] = (race, "address ignores threadIdx.x -> write-write race")

    # 4. write to read-only tensor A instead of output C.
    ro = ptx.replace("cvta.to.global.u64 \t%rd12, %rd3;", "cvta.to.global.u64 \t%rd12, %rd1;")
    assert ro != ptx
    variants["write_to_readonly"] = (ro, "stores into read-only input A")

    # 5. remove the bounds guard entirely.
    lines = []
    removed = 0
    for line in ptx.splitlines(keepends=True):
        if re.search(r"setp\.ge\.s32\s+%p1, %r5, %r3;", line) or re.search(r"@%p1\s+bra\s+\$L__BB0_2;", line):
            removed += 1
            continue
        lines.append(line)
    assert removed == 2
    unguarded = "".join(lines)
    variants["unguarded"] = (unguarded, "no bounds guard -> OOB for idx >= N")

    # 6. unsupported instruction -> verdict unknown (not proved/bug).
    unsupported = re.sub(r"add\.f32(\s+)%f3, %f2, %f1;", r"sin.approx.f32\1%f3, %f2;", ptx)
    assert unsupported != ptx
    variants["unsupported"] = (unsupported, "instruction outside the verified subset")

    for name, (text, note) in variants.items():
        d = out / name
        d.mkdir(parents=True, exist_ok=True)
        (d / "kernel.ptx").write_text(text)
        (d / "spec.json").write_text(spec)
        (d / "README.txt").write_text(note + "\n")
        print(f"wrote {d}  ({note})")


if __name__ == "__main__":
    main()
