"""Exact finite checks of the pair-count relaxation. No Sidon realization is asserted."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import subprocess
import sys


def require(ok, label):
    if not ok:
        print("VIOLATION:", label)
        raise SystemExit(10)


def convolution(x, y):
    result = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            result[i+j] += a*b
    return result


def profile(n, threshold=288):
    d = 8*n*n
    size = d+1
    z = [1 << (((size//min(i+1, size-i)).bit_length()-1)//4) for i in range(size)]
    total = sum(z)
    require(size <= total <= 2*size and sum(x*x for x in z) <= 4*size, ("norm", n))
    p = [n*n*x for x in convolution(z, z)]
    den = 2*total**2
    require(2*sum(p) == den*n*n and 4*max(p) <= den, ("mass", n))
    for i, a in enumerate(p[:size]):
        require(a*a*threshold**2*size >= den**2*(i+1), ("endpoint", n, i, threshold))
    q = [2*n*n*x for x in convolution(z, z[::-1])]
    require(sum(q) == n*n*den and q == q[::-1] and max(q)*2 <= den, ("q", n))
    require(convolution(q, q[::-1]) == [4*x for x in convolution(p, p[::-1])],
            ("all lags", n))
    # Distance from s to the next selected site, with the midpoint forced.
    dist = Fraction(0)
    cost = Fraction(0)
    for i in range(d-1, -1, -1):
        dist = 1 + Fraction(den-p[i+1], den)*dist
        cost += 2*dist-1
    require(2*cost <= 2304*size, ("gap expectation", n))
    return 2*cost/size


def check_edits():
    count = 0
    for bits in range(1 << 8):
        s = [0]+[i+1 for i in range(8) if bits >> i & 1]+[9]
        def energy(xs):
            return sum((x-y)**2 for x, y in zip(xs[1:], xs))
        for parity in (0, 1):
            t = [s[0]] + [x for i,x in enumerate(s[1:-1], 1) if i % 2 == parity] + [s[-1]]
            require(energy(t) <= 2*energy(s), ("edits", s, t))
            count += 1
    return count


def self_test():
    for flag, code, word in [("--plant", 10, "VIOLATION:"), ("--control", 0, "CONTROL_OK")]:
        p = subprocess.run([sys.executable, __file__, flag], capture_output=True, text=True)
        print(p.stdout, end="")
        if p.returncode != code or word not in p.stdout:
            raise SystemExit("self-test failed: " + p.stderr)


def main():
    if "--self-test" in sys.argv:
        self_test()
        return
    if "--plant" in sys.argv or "--control" in sys.argv:
        profile(2, 1 if "--plant" in sys.argv else 288)
        print("CONTROL_OK")
        return
    values = []
    for n in (2, 3, 4, 6, 8):
        x = profile(n)
        values.append(x)
        print(f"n={n} expected cost/N times 1000 rounded down={int(x*1000)} ({float(x):.6f}) bound=2304")
    edits = check_edits()
    print(f"edits={edits} minimum margin>={int(2304-max(values))} ({float(2304-max(values)):.6f})")
    script = Path(__file__)
    manifest = {"script": script.name, "script_sha256": hashlib.sha256(script.read_bytes()).hexdigest(),
                "constants": {"edits": str(edits), "weight": str(32*9), "cost": str(8*288),
                              "mean": str(8*288*4*18)}}
    script.with_name("constants.json").write_text(json.dumps(manifest, indent=2)+"\n")


if __name__ == "__main__":
    main()
