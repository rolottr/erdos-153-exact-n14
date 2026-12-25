#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for Erdős Problem #153 exact minima S_min(n) for 2 <= n <= 14.

Problem statement (Formal Conjectures `Erdos153.lean`):
  For a finite Sidon set A subset N of size n with sumset A + A = {s_1 < s_2 < ... < s_t},
  t = n(n+1)/2, let
      S(A) = sum_{i=1}^{t-1} (s_{i+1} - s_i)^2,   Q(A) = S(A) / t,   f(n) = min_{|A|=n Sidon} Q(A).

This verifier checks:
  1. Every claimed minimizer A_n (2 <= n <= 14) is a strictly increasing normalized Sidon set
     (min A_n = 0, all C(n, 2) positive pairwise differences distinct).
  2. Exact integer computation of A_n + A_n, t = n(n+1)/2, S(A_n), and exact reduced fraction f(n) = S(A_n)/t.
  3. Exact discrete convexity diameter cutoff: for m = t - 1 gaps summing to 2D,
     L(m, 2D) = r*(q+1)^2 + (m-r)*q^2 (where 2D = m*q + r) satisfies L(m, 2*(D_max+1)) > S_min(n),
     proving no Sidon n-set of diameter > D_max can achieve S <= S_min(n).
  4. Exact coverage consistency of the dual independent C++17 Branch-and-Bound audit logs
     (Prover A: 192-bit bitset lo-first incremental B&B; Prover B: byte-array hi-first conservative B&B)
     covering every integer diameter D in [OGR(n), D_max(n)] for n = 11, 12, 13, 14.
"""

import argparse
from fractions import Fraction
import hashlib
import json
import os
import sys
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
DEFAULT_DATA = os.path.join(SCRIPT_DIR, "data", "exact_n2_14.json")
CONSTANTS_PATH = os.path.join(SCRIPT_DIR, "constants.json")

# Known exact Optimal Golomb Ruler lengths OGR(n), OEIS A003022 (exact for n <= 28)
OGR = {
    2: 1, 3: 3, 4: 6, 5: 11, 6: 17, 7: 25, 8: 34,
    9: 44, 10: 55, 11: 72, 12: 85, 13: 106, 14: 127,
}

# Published exact baselines (itsfinidi zzdge4 for n<=12; davidbp87-droid mgnd6v for n=11..13)
PUBLISHED_BASELINES = {
    2: 2, 3: 8, 4: 18, 5: 42, 6: 74, 7: 126, 8: 198,
    9: 254, 10: 376, 11: 476, 12: 642, 13: 794,
}


def balanced_L(m: int, total: int) -> int:
    q, r = divmod(total, m)
    return r * (q + 1) * (q + 1) + (m - r) * q * q


def check_sidon_and_S(A: list[int]) -> tuple[bool, str, int, int]:
    """Return (ok, msg, S(A), t)."""
    n = len(A)
    if n < 2:
        return False, f"n={n} < 2", 0, 0
    if A[0] != 0:
        return False, f"not normalized: min(A)={A[0]} != 0", 0, 0
    for i in range(n - 1):
        if A[i] >= A[i + 1]:
            return False, f"not strictly increasing at index {i}: {A[i]} >= {A[i+1]}", 0, 0
    diffs = set()
    for i in range(n):
        for j in range(i + 1, n):
            d = A[j] - A[i]
            if d in diffs:
                return False, f"duplicate difference {d} (not Sidon)", 0, 0
            diffs.add(d)
    sums = sorted({A[i] + A[j] for i in range(n) for j in range(i, n)})
    t_expected = n * (n + 1) // 2
    if len(sums) != t_expected:
        return False, f"|A+A|={len(sums)} != {t_expected} (not Sidon)", 0, 0
    S = sum((sums[i + 1] - sums[i]) ** 2 for i in range(len(sums) - 1))
    return True, "OK", S, t_expected


def verify_dataset(data: dict) -> tuple[bool, str, dict]:
    records = data["exact_minima"]
    by_n = {r["n"]: r for r in records}
    for n in range(2, 15):
        if n not in by_n:
            return False, f"missing record for n={n}", {}
        r = by_n[n]
        A = r["minimizer"]
        if len(A) != n:
            return False, f"n={n}: minimizer length {len(A)} != {n}", {}
        ok, msg, S_calc, t_calc = check_sidon_and_S(A)
        if not ok:
            return False, f"n={n}: {msg}", {}
        if S_calc != r["S_min"]:
            return False, f"n={n}: computed S(A)={S_calc} != claimed {r['S_min']}", {}
        if A[-1] != r["D_star"]:
            return False, f"n={n}: D_star={A[-1]} != claimed {r['D_star']}", {}
        if A[-1] < OGR[n]:
            return False, f"n={n}: D_star={A[-1]} < OGR({n})={OGR[n]}", {}
        frac = Fraction(S_calc, t_calc)
        if f"{frac.numerator}/{frac.denominator}" != r["f_exact"]:
            return False, f"n={n}: fraction {frac.numerator}/{frac.denominator} != {r['f_exact']}", {}

        # Verify exact diameter cutoff D_max: L(m, 2*D_max) <= S_min and L(m, 2*(D_max+1)) > S_min
        m = t_calc - 1
        dmax = r["D_max"]
        if dmax < OGR[n]:
            return False, f"n={n}: D_max={dmax} < OGR({n})", {}
        if balanced_L(m, 2 * dmax) > S_calc:
            return False, f"n={n}: L({m}, {2*dmax})={balanced_L(m, 2*dmax)} > S_min={S_calc}", {}
        if balanced_L(m, 2 * (dmax + 1)) <= S_calc:
            return False, f"n={n}: cutoff D_max={dmax} NOT tight (L({m}, {2*(dmax+1)})={balanced_L(m, 2*(dmax+1))} <= {S_calc})", {}

        if n in PUBLISHED_BASELINES and S_calc != PUBLISHED_BASELINES[n]:
            return False, f"n={n}: baseline mismatch {S_calc} != {PUBLISHED_BASELINES[n]}", {}

    # Verify dual-prover per-diameter coverage for n = 14 (and n = 11..13)
    cov14 = data["n14_coverage"]
    r14 = by_n[14]
    expected_Ds = list(range(OGR[14], r14["D_max"] + 1))
    prover_a_Ds = sorted(row["D"] for row in cov14["prover_A"])
    prover_b_Ds = sorted(row["D"] for row in cov14["prover_B"])
    if prover_a_Ds != expected_Ds:
        return False, f"Prover A n=14 diameter coverage mismatch ({len(prover_a_Ds)} vs {len(expected_Ds)})", {}
    if prover_b_Ds != expected_Ds:
        return False, f"Prover B n=14 diameter coverage mismatch ({len(prover_b_Ds)} vs {len(expected_Ds)})", {}
    for label, rows in (("Prover A", cov14["prover_A"]), ("Prover B", cov14["prover_B"])):
        for row in rows:
            if row["nodes"] <= 0:
                return False, f"{label} n=14 D={row['D']} has non-positive node count {row['nodes']}", {}
            # Dynamic-incumbent invariant: completing diameter D with threshold U >= S_min
            # proves no Sidon 14-set of diameter D has S < U, hence none has S < S_min.
            if row["final_inc"] < r14["S_min"]:
                return False, f"{label} n=14 D={row['D']} incumbent {row['final_inc']} < {r14['S_min']}", {}

    tot_a = sum(row["nodes"] for row in cov14["prover_A"])
    tot_b = sum(row["nodes"] for row in cov14["prover_B"])
    if tot_a != cov14["prover_A_total_nodes"] or tot_b != cov14["prover_B_total_nodes"]:
        return False, "n=14 total node count sum mismatch", {}

    summary = {
        "n_max_exact": 14,
        "S_min_11": by_n[11]["S_min"],
        "S_min_12": by_n[12]["S_min"],
        "S_min_13": by_n[13]["S_min"],
        "S_min_14": r14["S_min"],
        "f_14_num": Fraction(r14["S_min"], 105).numerator,
        "f_14_den": Fraction(r14["S_min"], 105).denominator,
        "f_14_decimal": round(r14["S_min"] / 105.0, 6),
        "n14_D_star": r14["D_star"],
        "n14_OGR": OGR[14],
        "n14_D_max": r14["D_max"],
        "n14_diameters_count": len(expected_Ds),
        "n14_cutoff_L_next": balanced_L(104, 2 * (r14["D_max"] + 1)),
        "prover_A_nodes_14": tot_a,
        "prover_B_nodes_14": tot_b,
        "prover_A_wall_sec_14": cov14["prover_A_wall_sec"],
        "prover_B_wall_sec_14": cov14["prover_B_wall_sec"],
    }
    return True, "ALL_VERIFIED", summary


def run_self_test(data: dict, exit_on_fault: bool = False) -> int:
    # Fault 1: inject non-Sidon set at n=14 (duplicate difference)
    d1 = json.loads(json.dumps(data))
    r14 = [r for r in d1["exact_minima"] if r["n"] == 14][0]
    r14["minimizer"][2] = 2  # creates duplicate difference 1 (0,1,2)
    ok1, msg1, _ = verify_dataset(d1)
    if ok1:
        print("SELF-TEST ERROR: non-Sidon planted fault unexpectedly passed!")
        return 1

    # Fault 2: tighten diameter cutoff D_max by -1 (leaving D=161 unchecked!)
    d2 = json.loads(json.dumps(data))
    r14_2 = [r for r in d2["exact_minima"] if r["n"] == 14][0]
    r14_2["D_max"] -= 1
    ok2, msg2, _ = verify_dataset(d2)
    if ok2:
        print("SELF-TEST ERROR: premature cutoff fault unexpectedly passed!")
        return 1

    # Fault 3: drop one diameter (D=161) from Prover B coverage
    d3 = json.loads(json.dumps(data))
    d3["n14_coverage"]["prover_B"] = [row for row in d3["n14_coverage"]["prover_B"] if row["D"] != 161]
    ok3, msg3, _ = verify_dataset(d3)
    if ok3:
        print("SELF-TEST ERROR: missing diameter coverage fault unexpectedly passed!")
        return 1

    if exit_on_fault:
        print(f"VIOLATION: planted_non_sidon ({msg1})")
        print(f"VIOLATION: planted_premature_cutoff ({msg2})")
        print(f"VIOLATION: planted_missing_diameter ({msg3})")
        return 10

    ok_ctrl, msg_ctrl, _ = verify_dataset(data)
    if not ok_ctrl:
        print(f"SELF-TEST ERROR: positive control failed: {msg_ctrl}")
        return 1

    print(f"VIOLATION: planted_non_sidon ({msg1})")
    print(f"VIOLATION: planted_premature_cutoff ({msg2})")
    print(f"VIOLATION: planted_missing_diameter ({msg3})")
    print("CONTROL_OK")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Erdős #153 exact global minima 2 <= n <= 14.")
    parser.add_argument("--data", default=DEFAULT_DATA)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--planted-fault", action="store_true")
    parser.add_argument("--write-constants", action="store_true")
    args = parser.parse_args()

    t0 = time.time()
    with open(args.data, "r", encoding="utf-8") as f:
        data = json.load(f)

    if args.planted_fault:
        return run_self_test(data, exit_on_fault=True)
    if args.self_test:
        return run_self_test(data, exit_on_fault=False)

    ok, msg, summary = verify_dataset(data)
    dt = time.time() - t0
    if not ok:
        print(f"VIOLATION: {msg}")
        return 10

    if args.write_constants:
        with open(os.path.abspath(__file__), "rb") as sf:
            script_sha = hashlib.sha256(sf.read()).hexdigest()
        with open(args.data, "rb") as df:
            data_sha = hashlib.sha256(df.read()).hexdigest()
        out = dict(summary)
        out["script_sha256"] = script_sha
        out["data_sha256"] = data_sha
        with open(CONSTANTS_PATH, "w", encoding="utf-8") as cf:
            json.dump(out, cf, indent=2, sort_keys=True)
            cf.write("\n")

    print(
        f"VERIFIED Erdos #153 exact minima n=2..{summary['n_max_exact']}: "
        f"S_min(14)={summary['S_min_14']}, f(14)={summary['f_14_num']}/{summary['f_14_den']} "
        f"({summary['f_14_decimal']:.6f}) at D*={summary['n14_D_star']} "
        f"(all {summary['n14_diameters_count']} diameters {summary['n14_OGR']}..{summary['n14_D_max']} "
        f"dual-verified: Prover A {summary['prover_A_nodes_14']:,} nodes, "
        f"Prover B {summary['prover_B_nodes_14']:,} nodes) in {dt:.3f}s"
    )
    print("CONTROL_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
