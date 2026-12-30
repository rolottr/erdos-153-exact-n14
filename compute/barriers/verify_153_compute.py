#!/usr/bin/env python3
"""Exact deterministic Gate-0 verifier for Erdős #153.

Verifies with exact integer and Fraction arithmetic (no floating-point pass/fail decisions):
  1. Five exact U-shaped Sidon witnesses (n=60,80,100,120,150) in witnesses.json:
     - exact Sidon property (|A+A| = n(n+1)/2),
     - exact sum of squared gaps, F(A), and scale-invariant Phi(A) = F(A) / (D/n^2)^2,
     - exact bulk [0.1D, 1.9D] vs boundary [0, 0.1D) U (1.9D, 2D] decomposition,
     - exact dyadic shell strict decrease on u_n150_c100,
     - zero missing residue classes in bulk (A+A) mod m for 2 <= m <= 12.
  2. Deterministic algebraic Sidon cores (Singer q=11,23,53,101 and Erdos-Turan ET2 p=53,101):
     - exact Sidon property, bulk [0.3D, 1.7D] mean squared gaps.
  3. Exact rational Barrier-I certificate (discrete approximation to (x(1-x))^{-1/4} on M=64, 128 bins):
     - exact Fraction autocorrelation max_k R[k] <= 11/10,
     - exact Fraction macroscopic Cauchy-Schwarz gap functional < 29.
  4. Exact integer verification of the translate inequality:
     2*k*m*h <= n*k^2 + h*(|B+U| - k^2 + 3*|E+U|) across intervals and APs on all sets.

CLI:
  python3 verify_153_compute.py                  # full exact verification
  python3 verify_153_compute.py --emit-constants # run verification & write constants.json
  python3 verify_153_compute.py --self-test      # direction-aware planted violation (exit 10) + control (exit 0)
"""
import argparse
import hashlib
import json
import os
import sys
from fractions import Fraction
from math import isqrt

VIOLATION_EXIT = 10


def require(cond, tag, detail):
    if not cond:
        print(f"VIOLATION: {tag}: {detail}")
        raise SystemExit(VIOLATION_EXIT)


def build_et2(p):
    return sorted(2 * p * k + (k * k) % p for k in range(p))


def build_singer(q):
    N = q * q + q + 1
    ord_g = q ** 3 - 1

    def mul3(u, v, a, b):
        d0 = u[0] * v[0]
        d1 = u[0] * v[1] + u[1] * v[0]
        d2 = u[0] * v[2] + u[1] * v[1] + u[2] * v[0]
        d3 = u[1] * v[2] + u[2] * v[1]
        d4 = u[2] * v[2]
        d2 -= d4 * a
        d1 -= d4 * b
        d1 -= d3 * a
        d0 -= d3 * b
        return (d0 % q, d1 % q, d2 % q)

    def pow3(base, e, a, b):
        res = (1, 0, 0)
        while e > 0:
            if e & 1:
                res = mul3(res, base, a, b)
            base = mul3(base, base, a, b)
            e >>= 1
        return res

    tmp = ord_g
    pf = []
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            pf.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        pf.append(tmp)

    pa = pb = -1
    for b in range(1, q):
        for a in range(q):
            if pow3((0, 1, 0), ord_g, a, b) != (1, 0, 0):
                continue
            if all(pow3((0, 1, 0), ord_g // f, a, b) != (1, 0, 0) for f in pf):
                pa, pb = a, b
                break
        if pa != -1:
            break
    require(pa != -1, "SINGER_POLY", f"no primitive cubic found for q={q}")

    A = []
    cur = (1, 0, 0)
    for i in range(N):
        if cur[2] == 0:
            A.append(i)
        cur = mul3(cur, (0, 1, 0), pa, pb)
    mn = A[0]
    return [x - mn for x in A]


def verify_sidon_and_gaps(name, A, phi_bnd_upper=None, check_residues=False):
    """Verify exact Sidon property and compute exact integer/Fraction gap metrics."""
    require(all(type(x) is int for x in A), "INPUT", "expected integer marks")
    A_sorted = sorted(A)
    n = len(A_sorted)
    require(n >= 2, "SIZE", f"{name} has n={n} < 2")
    for i in range(1, n):
        require(A_sorted[i] != A_sorted[i - 1], "DUPLICATE_ELEM", f"{name} has duplicate element {A_sorted[i]}")

    mn = A_sorted[0]
    A0 = [x - mn for x in A_sorted]
    D = A0[-1]
    require(D > 0, "DIAMETER", f"{name} has non-positive D={D}")

    sums = []
    for i in range(n):
        ai = A0[i]
        for j in range(i, n):
            sums.append(ai + A0[j])
    sums.sort()
    t_expected = n * (n + 1) // 2
    for i in range(1, len(sums)):
        require(sums[i] != sums[i - 1], "NOT_SIDON", f"{name} has repeated sum {sums[i]}")
    require(len(sums) == t_expected, "SUMSET_SIZE", f"{name} |A+A|={len(sums)} != {t_expected}")

    sum_g2 = 0
    b10_g2 = 0
    bnd10_g2 = 0
    b30_g2 = 0
    b30_cnt = 0
    # Exact integer midpoint check: mid = (s_i + s_{i-1}) / 2 in [0.1*D, 1.9*D]
    # <=> 5*(s_i + s_{i-1}) in [D, 19*D]
    # mid in [0.3*D, 1.7*D] <=> 5*(s_i + s_{i-1}) in [3*D, 17*D]
    for i in range(1, t_expected):
        g = sums[i] - sums[i - 1]
        g2 = g * g
        sum_g2 += g2
        mid10 = 5 * (sums[i] + sums[i - 1])
        if D <= mid10 <= 19 * D:
            b10_g2 += g2
        else:
            bnd10_g2 += g2
        if 3 * D <= mid10 <= 17 * D:
            b30_g2 += g2
            b30_cnt += 1

    F_exact = Fraction(sum_g2, t_expected)
    C_exact = Fraction(D, n * n)
    Phi_exact = Fraction(sum_g2 * (n ** 4), t_expected * D * D)
    Phi_b10 = Fraction(b10_g2 * (n ** 4), t_expected * D * D)
    Phi_bnd10 = Fraction(bnd10_g2 * (n ** 4), t_expected * D * D)
    b30_msg = Fraction(b30_g2, b30_cnt) if b30_cnt > 0 else Fraction(0)

    if phi_bnd_upper is not None:
        require(
            Phi_bnd10 <= phi_bnd_upper,
            "PHI_BND_BOUND",
            f"{name} Phi_bnd10={float(Phi_bnd10):.4f} exceeds bound {float(phi_bnd_upper):.4f}",
        )

    missing_mods = []
    if check_residues:
        # Bulk [0.2*D, 1.8*D] <=> 5*s in [D, 9*D]
        S_bulk = [s for s in sums if D <= 5 * s <= 9 * D]
        for m in range(2, 13):
            seen = set(s % m for s in S_bulk)
            if len(seen) < m:
                missing_mods.append(m)
        require(not missing_mods, "MISSING_RESIDUE", f"{name} missing bulk sumset residues mod {missing_mods}")

    return {
        "name": name,
        "n": n,
        "D": D,
        "t": t_expected,
        "sum_g2": sum_g2,
        "C": C_exact,
        "F": F_exact,
        "Phi": Phi_exact,
        "Phi_b10": Phi_b10,
        "Phi_bnd10": Phi_bnd10,
        "b30_msg": b30_msg,
        "A0": A0,
        "sums": sums,
    }


def verify_shell_decay_u150(info, shell_upper_j7=Fraction(1, 4)):
    """Verify exact dyadic shell Phi_j decay and edge counts on u_n150_c100."""
    A0 = info["A0"]
    sums = info["sums"]
    n = info["n"]
    D = info["D"]
    t = info["t"]
    shell_phis = []
    shell_mL = []
    for j in range(8):
        # Shell j left: mid = (s_i + s_{i-1})/2 in [D/2^{j+1}, D/2^j)
        # <=> (s_i + s_{i-1}) * 2^j in [D, 2*D)
        # Right: 2D - mid in [D/2^{j+1}, D/2^j) <=> (4D - (s_i + s_{i-1})) * 2^j in [D, 2*D)
        scale = 1 << j
        mL = sum(1 for x in A0 if x * scale <= D)
        sq = 0
        for i in range(1, t):
            ss = sums[i] + sums[i - 1]
            g = sums[i] - sums[i - 1]
            lval = ss * scale
            rval = (4 * D - ss) * scale
            if D <= lval < 2 * D:
                sq += g * g
            if D <= rval < 2 * D:
                sq += g * g
        phi_j = Fraction(sq * (n ** 4), t * D * D)
        shell_phis.append(phi_j)
        shell_mL.append(mL)

    require(
        shell_phis[7] <= shell_upper_j7,
        "SHELL_DECAY",
        f"u_n150_c100 Phi_j7={float(shell_phis[7]):.4f} > {float(shell_upper_j7):.4f}",
    )
    # Check strictly decreasing from j=0 through j=7
    for j in range(7):
        require(
            shell_phis[j + 1] < shell_phis[j],
            "SHELL_MONOTONE",
            f"u_n150_c100 Phi_{j+1}={float(shell_phis[j+1]):.4f} >= Phi_{j}={float(shell_phis[j]):.4f}",
        )
    return shell_phis, shell_mL


def verify_barrier1_exact_rational(M=64, r0_upper=Fraction(11, 10), fcs_upper=Fraction(29, 1)):
    """Exact Fraction verification of Barrier I using rational weights approximating (x(1-x))^{-1/4}.

    Uses integer weights w_i = round(10000 * ((i+0.5)/M * (1-(i+0.5)/M))^{-1/4}), normalized exactly
    in Q as p_i = Fraction(w_i, W). All correlation, convolution, and CS checks are 100% exact in Q.
    """
    raw_ints = []
    for i in range(M):
        # Round the positive fourth root of num / den, with ties to even.
        num = 10000**4 * (2*M)**2
        den = (2*i+1) * (2*M-2*i-1)
        w = isqrt(isqrt(num // den))
        delta = 16*num - den * (2*w+1)**4
        raw_ints.append(w + int(delta > 0 or (delta == 0 and w % 2)))
    W = sum(raw_ints)
    p = [Fraction(w, W) for w in raw_ints]

    # Exact autocorrelation R[k] = M * sum_{i=0}^{M-1-k} p[i] * p[i+k]
    R_vals = []
    for k in range(M):
        s = sum(p[i] * p[i + k] for i in range(M - k))
        R_vals.append(M * s)
    R_max = max(R_vals)
    R0 = R_vals[0]

    # Exact convolution conv[m] = sum_{i+j=m} p[i]*p[j] for m = 0..2M-2
    conv = [Fraction(0)] * (2 * M - 1)
    for i in range(M):
        pi = p[i]
        for j in range(M):
            conv[i + j] += pi * p[j]

    # Exact CS integral = sum_m (1/M^2) / conv[m]
    cs_int = sum(Fraction(1, M * M) / c for c in conv)
    # Exact F_cs at C = R_max: 4 * R_max^2 * cs_int
    F_cs = 4 * R_max * R_max * cs_int

    require(R_max <= r0_upper, "BARRIER1_RMAX", f"M={M} max R(u)={float(R_max):.6f} > {float(r0_upper):.6f}")
    require(R_max == R0, "R0", "maximum occurs away from zero")
    require(F_cs < fcs_upper, "BARRIER1_FCS", f"M={M} F_cs={float(F_cs):.6f} >= {float(fcs_upper):.6f}")

    return {"M": M, "R0": R0, "R_max": R_max, "cs_int": cs_int, "F_cs": F_cs}


def ap_sumset_size(X, step, h_len):
    buckets = {}
    for x in X:
        buckets.setdefault(x % step, []).append(x // step)
    tot = 0
    for vals in buckets.values():
        vals.sort()
        tot += h_len
        for i in range(1, len(vals)):
            diff = vals[i] - vals[i - 1]
            tot += diff if diff < h_len else h_len
    return tot


def verify_translate_inequality(info, rhs_scale=Fraction(1, 1)):
    """Verify the translate inequality:
       2*k*m*h <= rhs_scale * (n*k^2 + h*(|B+U| - k^2 + 3*|E+U|))
    in exact integer/Fraction arithmetic across intervals and APs.
    """
    A0 = info["A0"]
    n = info["n"]
    D = info["D"]
    tests = 0
    max_ratio = Fraction(0)

    # Intervals U = [0..h-1] with edge cap E = [0, delta*D]
    for delta_num in (1, 2):  # 1/10, 2/10
        E = [a for a in A0 if 10 * a <= delta_num * D]
        B = [a for a in A0 if 10 * a > delta_num * D]
        if not E or not B:
            continue
        for h_div in (100, 20, 10):
            h = max(2, D // h_div)
            BU = ap_sumset_size(B, 1, h)
            EU = ap_sumset_size(E, 1, h)
            k, m = len(B), len(E)
            lhs = 2 * k * m * h
            rhs = n * k * k + h * (BU - k * k + 3 * EU)
            require(
                Fraction(lhs) <= rhs_scale * Fraction(rhs),
                "TRANSLATE_INEQ",
                f"{info['name']} INT delta={delta_num}/10 h={h}: lhs={lhs} > {float(rhs_scale)*rhs:.2f}",
            )
            tests += 1
            if rhs > 0:
                rat = Fraction(lhs, rhs)
                if rat > max_ratio:
                    max_ratio = rat

    # APs U = q * [0..h-1] with top-r residue classes mod q
    E = [a for a in A0 if 10 * a <= D]
    for q in (2, 3, 5, 6):
        by_res = [[] for _ in range(q)]
        for a in A0:
            by_res[a % q].append(a)
        order = sorted(range(q), key=lambda r: (-len(by_res[r]), r))
        r_cnt = max(1, q // 2)
        B = sorted(x for r in order[:r_cnt] for x in by_res[r])
        if len(B) < 2 or not E:
            continue
        for h_div in (50, 10):
            h = max(2, D // (h_div * q))
            BU = ap_sumset_size(B, q, h)
            EU = ap_sumset_size(E, q, h)
            k, m = len(B), len(E)
            lhs = 2 * k * m * h
            rhs = n * k * k + h * (BU - k * k + 3 * EU)
            require(
                Fraction(lhs) <= rhs_scale * Fraction(rhs),
                "TRANSLATE_INEQ_AP",
                f"{info['name']} AP q={q} h={h}: lhs={lhs} > {float(rhs_scale)*rhs:.2f}",
            )
            tests += 1
            if rhs > 0:
                rat = Fraction(lhs, rhs)
                if rat > max_ratio:
                    max_ratio = rat

    return tests, max_ratio


def run_all_checks(witness_path, emit_constants_path=None):
    with open(witness_path, "r", encoding="utf-8") as f:
        wits = json.load(f)

    expected_names = ["u_n60_c25", "u_n80_c40", "u_n100_c60", "u_n120_c60", "u_n150_c100"]
    for nm in expected_names:
        require(nm in wits, "MISSING_WITNESS", f"{nm} missing from {witness_path}")

    print("=== 1. EXACT U-SHAPED SIDON WITNESSES (witnesses.json) ===")
    wit_results = {}
    total_translate_tests = 0
    for nm in expected_names:
        res = verify_sidon_and_gaps(nm, wits[nm], phi_bnd_upper=Fraction(9, 2), check_residues=True)
        require(res["n"] == int(nm.split("_")[1][1:]), "SIZE", nm)
        require(res["Phi"] < 31, "PHI", nm)
        cnt, max_rat = verify_translate_inequality(res)
        total_translate_tests += cnt
        res["translate_tests"] = cnt
        res["translate_max_ratio"] = max_rat
        wit_results[nm] = res
        print(
            f"  {nm:12s} n={res['n']:3d} D={res['D']:6d} C={float(res['C']):5.3f} "
            f"F={float(res['F']):8.3f} Phi={float(res['Phi']):6.3f} "
            f"Phi_b10={float(res['Phi_b10']):6.3f} Phi_bnd10={float(res['Phi_bnd10']):5.3f} "
            f"translate_max={float(max_rat):.4f} ({cnt} checks, 0 missing residues)"
        )

    shell_phis, shell_mL = verify_shell_decay_u150(wit_results["u_n150_c100"])
    print(
        "  u_n150_c100 shells j=0..7 Phi_j: "
        + ", ".join(f"{float(v):.3f}" for v in shell_phis)
        + " | mL: "
        + ", ".join(str(m) for m in shell_mL)
    )

    print("\n=== 2. EXACT ALGEBRAIC SIDON CORES (SINGER & ERDOS-TURAN) ===")
    alg_results = {}
    for q in (11, 23, 53, 101):
        A = build_singer(q)
        res = verify_sidon_and_gaps(f"Singer_{q}", A)
        cnt, max_rat = verify_translate_inequality(res)
        total_translate_tests += cnt
        res["translate_max_ratio"] = max_rat
        alg_results[f"Singer_{q}"] = res
        print(
            f"  Singer_{q:<3d}   n={res['n']:3d} D={res['D']:6d} C={float(res['C']):5.3f} "
            f"F={float(res['F']):7.3f} b30_msg={float(res['b30_msg']):6.3f} "
            f"translate_max={float(max_rat):.4f}"
        )
    for p in (53, 101):
        A = build_et2(p)
        res = verify_sidon_and_gaps(f"ET2_{p}", A)
        cnt, max_rat = verify_translate_inequality(res)
        total_translate_tests += cnt
        res["translate_max_ratio"] = max_rat
        alg_results[f"ET2_{p}"] = res
        print(
            f"  ET2_{p:<3d}      n={res['n']:3d} D={res['D']:6d} C={float(res['C']):5.3f} "
            f"F={float(res['F']):7.3f} b30_msg={float(res['b30_msg']):6.3f} "
            f"translate_max={float(max_rat):.4f}"
        )

    print("\n=== 3. EXACT RATIONAL BARRIER-I CERTIFICATE ((x(1-x))^{-1/4} PROFILE) ===")
    b64 = verify_barrier1_exact_rational(M=64)
    b128 = verify_barrier1_exact_rational(M=128)
    for b in (b64, b128):
        print(
            f"  M={b['M']:3d} exact: R_max=R0={float(b['R_max']):.6f} "
            f"int_1/(mu*mu)={float(b['cs_int']):.6f} F_cs={float(b['F_cs']):.6f} (< 29)"
        )

    print(f"\nALL_CHECKS_PASSED (translate_tests={total_translate_tests}, violations=0)")

    if emit_constants_path:
        script_sha = hashlib.sha256(open(__file__, "rb").read()).hexdigest()
        u150 = wit_results["u_n150_c100"]
        u120 = wit_results["u_n120_c60"]
        u100 = wit_results["u_n100_c60"]
        u80 = wit_results["u_n80_c40"]
        u60 = wit_results["u_n60_c25"]
        s101 = alg_results["Singer_101"]
        et101 = alg_results["ET2_101"]
        consts = {
            "script": os.path.basename(__file__),
            "script_sha256": script_sha,
            "constants": {
                "U60_D": str(u60["D"]),
                "U60_PHI": f"{float(u60['Phi']):.3f}",
                "U60_PHI_BND10": f"{float(u60['Phi_bnd10']):.3f}",
                "U80_D": str(u80["D"]),
                "U80_PHI": f"{float(u80['Phi']):.3f}",
                "U80_PHI_BND10": f"{float(u80['Phi_bnd10']):.3f}",
                "U100_D": str(u100["D"]),
                "U100_PHI": f"{float(u100['Phi']):.3f}",
                "U100_PHI_BND10": f"{float(u100['Phi_bnd10']):.3f}",
                "U120_D": str(u120["D"]),
                "U120_PHI": f"{float(u120['Phi']):.3f}",
                "U120_PHI_BND10": f"{float(u120['Phi_bnd10']):.3f}",
                "U150_D": str(u150["D"]),
                "U150_PHI": f"{float(u150['Phi']):.3f}",
                "U150_PHI_BND10": f"{float(u150['Phi_bnd10']):.3f}",
                "U150_SHELL_J0": f"{float(shell_phis[0]):.3f}",
                "U150_SHELL_J7": f"{float(shell_phis[7]):.3f}",
                "U150_ML_J7": str(shell_mL[7]),
                "SINGER101_F": f"{float(s101['F']):.3f}",
                "SINGER101_B30_MSG": f"{float(s101['b30_msg']):.3f}",
                "ET101_F": f"{float(et101['F']):.3f}",
                "ET101_B30_MSG": f"{float(et101['b30_msg']):.3f}",
                "BARRIER1_M128_R0": f"{float(b128['R0']):.6f}",
                "BARRIER1_M128_FCS": f"{float(b128['F_cs']):.4f}",
                "TRANSLATE_TESTS": str(total_translate_tests),
                "SINGER101_TRANSLATE_MAX": f"{float(s101['translate_max_ratio']):.4f}",
                "U150_TRANSLATE_MAX": f"{float(u150['translate_max_ratio']):.4f}",
            },
        }
        with open(emit_constants_path, "w", encoding="utf-8") as cf:
            json.dump(consts, cf, indent=2, sort_keys=True)
            cf.write("\n")
        print(f"Wrote constants manifest to {emit_constants_path}")


def run_self_test(witness_path):
    """Direction-aware planted violation test calling the real verification functions."""
    with open(witness_path, "r", encoding="utf-8") as f:
        wits = json.load(f)
    u60 = list(wits["u_n60_c25"])

    # Force equality between sums from two different unordered pairs.
    corrupt = list(u60)
    corrupt[-1] = corrupt[1] + corrupt[2] - corrupt[0]
    caught_sidon = False
    try:
        verify_sidon_and_gaps("planted_non_sidon", corrupt)
    except SystemExit as exc:
        if exc.code == VIOLATION_EXIT:
            caught_sidon = True
        else:
            raise
    if not caught_sidon:
        print("SELF_TEST_FAIL: planted non-Sidon witness was not rejected!")
        raise SystemExit(1)

    # 2. Direction-aware Barrier-I bound violation: tighten F_cs upper bound downward below the measured value
    caught_barrier = False
    try:
        verify_barrier1_exact_rational(M=64, r0_upper=Fraction(11, 10), fcs_upper=Fraction(20, 1))
    except SystemExit as exc:
        if exc.code == VIOLATION_EXIT:
            caught_barrier = True
        else:
            raise
    if not caught_barrier:
        print("SELF_TEST_FAIL: tightened Barrier-I upper bound was not rejected!")
        raise SystemExit(1)

    # 3. Direction-aware translate inequality violation: tighten rhs_scale downward below observed max ratio
    res_u60 = verify_sidon_and_gaps("u_n60_c25_ctrl", u60, phi_bnd_upper=Fraction(9, 2), check_residues=True)
    caught_ineq = False
    try:
        verify_translate_inequality(res_u60, rhs_scale=Fraction(1, 10))
    except SystemExit as exc:
        if exc.code == VIOLATION_EXIT:
            caught_ineq = True
        else:
            raise
    if not caught_ineq:
        print("SELF_TEST_FAIL: tightened translate inequality was not rejected!")
        raise SystemExit(1)

    # 4. Positive control: restored original inputs must pass cleanly
    verify_sidon_and_gaps("u_n60_c25_ctrl", u60, phi_bnd_upper=Fraction(9, 2), check_residues=True)
    verify_barrier1_exact_rational(M=64, r0_upper=Fraction(11, 10), fcs_upper=Fraction(29, 1))
    verify_translate_inequality(res_u60, rhs_scale=Fraction(1, 1))
    print("CONTROL_OK (3/3 planted violations exited 10; restored controls passed)")


def main():
    parser = argparse.ArgumentParser(description="Gate-0 verifier for Erdos #153 compute packet")
    parser.add_argument(
        "--witnesses",
        default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "witnesses.json"),
    )
    parser.add_argument("--emit-constants", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--planted-fault", choices=["sidon", "barrier1", "translate"], default=None)
    args = parser.parse_args()

    if args.planted_fault:
        with open(args.witnesses, "r", encoding="utf-8") as f:
            wits = json.load(f)
        if args.planted_fault == "sidon":
            corrupt = list(wits["u_n60_c25"])
            corrupt[-1] = corrupt[1] + corrupt[2] - corrupt[0]
            verify_sidon_and_gaps("planted_non_sidon", corrupt)
        elif args.planted_fault == "barrier1":
            verify_barrier1_exact_rational(M=64, r0_upper=Fraction(11, 10), fcs_upper=Fraction(20, 1))
        elif args.planted_fault == "translate":
            res = verify_sidon_and_gaps("u_n60_c25", wits["u_n60_c25"])
            verify_translate_inequality(res, rhs_scale=Fraction(1, 10))
        return

    if args.self_test:
        run_self_test(args.witnesses)
        return

    const_path = (
        os.path.join(os.path.dirname(os.path.abspath(__file__)), "constants.json")
        if args.emit_constants
        else None
    )
    run_all_checks(args.witnesses, emit_constants_path=const_path)


if __name__ == "__main__":
    main()
