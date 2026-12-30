#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/lean/erdos153"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"

lean --version
if grep -nEw 'sorry|admit|native_decide|axiom|unsafe' Erdos153.lean Erdos153/*.lean; then
    echo "Unexpected proof shortcut or axiom declaration" >&2
    exit 1
else
    test "$?" -eq 1
fi

if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get Mathlib
fi
lake build Erdos153
for module in Erdos153.Partial Erdos153.Upstream; do
    lake env leanchecker "$module"
    echo "Replayed $module"
done
python3 audit.py
