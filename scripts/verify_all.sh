#!/usr/bin/env bash
# Example CI gate:
#   - all real TileLang kernels in examples/kernels.py must be proved (exit 0)
#   - bug fixtures must be rejected with verdict=bug (exit 1)
#   - unsupported fixture must be unknown (exit 2), never falsely proved/bug
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PY="${PYTHON:-$ROOT/.venv/bin/python}"
export PYTHONPATH="$ROOT/python${PYTHONPATH:+:$PYTHONPATH}"

cd "$ROOT"

echo "== verifying TileLang kernel suite =="
"$PY" -m tilelang_verify verify examples/kernels.py --out-dir build/ci/kernels
rc=$?
if [ "$rc" -ne 0 ]; then
  echo "CI FAIL: kernel suite returned $rc (expected 0=proved)" >&2
  exit 1
fi

echo "== verifying bug fixtures =="
for d in examples/buggy/*/; do
  name="$(basename "$d")"
  "$PY" -m tilelang_verify verify-raw --ptx "$d/kernel.ptx" --spec "$d/spec.json" \
      --out-dir "build/ci/buggy/$name" > /tmp/tlv_ci_out.txt 2>&1
  rc=$?
  first="$(head -1 /tmp/tlv_ci_out.txt)"
  if [ "$name" = "unsupported" ]; then
    if [ "$rc" -ne 2 ] || ! grep -q '^\[unknown\]' /tmp/tlv_ci_out.txt; then
      echo "CI FAIL: $name expected unknown(2), got rc=$rc: $first" >&2
      exit 1
    fi
  else
    if [ "$rc" -ne 1 ] || ! grep -q '^\[bug\]' /tmp/tlv_ci_out.txt; then
      echo "CI FAIL: $name expected bug(1), got rc=$rc: $first" >&2
      exit 1
    fi
  fi
  echo "  $name: $first"
done

echo "== running unit/e2e tests =="
"$PY" -m unittest discover -s tests -v
echo "CI OK"
