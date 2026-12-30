#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

python3 verify.py
python3 verify.py --self-test
rc=0
python3 verify.py --planted-fault >"$work/fault" || rc=$?
test "$rc" -eq 10
test "$(grep -c '^VIOLATION:' "$work/fault")" -eq 3

for prover in A B; do
    g++ -O3 -march=native -pthread -std=c++17 "src/prover_$prover.cpp" -o "$work/prover"
    "$work/prover" 10 55 70 377 2 >"$work/result"
    grep "^PROVER_${prover}_DONE .*final_inc=376 " "$work/result"
done

for packet in barriers translate expansion differences pairs exact thinning; do
    echo "Checking $packet"
    dir="$work/$packet"
    mkdir "$dir"
    script=verify.py
    args=()
    if [[ "$packet" == barriers ]]; then
        script=verify_153_compute.py
        args=(--emit-constants)
        cp compute/barriers/witnesses.json "$dir/"
    fi
    cp "compute/$packet/$script" "$dir/"
    python3 "$dir/$script" --self-test
    python3 "$dir/$script" "${args[@]}"
    diff -u "compute/$packet/constants.json" "$dir/constants.json"
done
echo 'Gate 0 passed for all seven packets.'
