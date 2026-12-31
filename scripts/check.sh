#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if [[ ${1:-} == --wfail ]]; then shift; fi
if (( $# )); then
  echo "Usage: $0 [--wfail]" >&2
  exit 2
fi

if grep -rnE --include='*.lean' '\b(axiom|sorry|admit|native_decide|unsafe|extern|implemented_by)\b' \
    OnlineMetricMatching.lean OnlineMetricMatching Verify.lean; then
  exit 1
else
  test "$?" = 1
fi
lake build --wfail
python3 -IB scripts/audit.py
