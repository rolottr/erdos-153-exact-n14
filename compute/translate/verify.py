"""Finite probes for the translate inequality and clipped gap bound."""
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import sys
from collections import Counter
from fractions import Fraction


def require(ok, detail):
    if not ok:
        print("VIOLATION:", detail)
        raise SystemExit(10)


def subsets(a):
    for k in range(len(a) + 1):
        yield from itertools.combinations(a, k)


def add(a, b):
    return {i + j for i in a for j in b}


def check_translate(a, b, e, u, extra=0):
    n, k, m, h = map(len, (a, b, e, u))
    q, w = len(add(b, u)), len(add(e, u))
    slack = n*k*k + h*(q - k*k + 3*w) - 2*k*m*h
    require(slack >= extra, ("translate bound", a, b, e, u, slack, extra))
    return slack


def check_energy(a, u):
    counts = Counter(i+j for i in a for j in u)
    n, h = len(a), len(u)
    energy = sum(x*x for x in counts.values())
    require(energy <= h*(n+h-1), ("energy", a, u))
    return energy


def check_gaps(a):
    n = len(a)
    s = sorted(add(a, a))
    t = n*(n+1)//2
    require(len(s) == t, ("Sidon", a))
    gaps = [y-x for x, y in zip(s, s[1:])]
    cost = sum(g*g for g in gaps)
    diameter = a[-1]-a[0]
    require(cost*(t-1) >= 4*diameter**2, ("diameter", a))
    require(sum(v*v for v in Counter(x-y for x in a for y in a).values())
            == 2*n*n-n, ("difference energy", a))
    for start in range(1, min(6, diameter+1)):
        used = [0]*len(gaps)
        length = start
        charge = Fraction(0)
        while length <= diameter:
            lo, hi = 2*a[0]+length, 2*a[0]+2*length
            cut = [max(0, min(hi, y)-max(lo, x)) for x, y in zip(s, s[1:])]
            e = tuple(x for x in a if x < a[0]+2*length)
            require(sum(cut) == length and sum(x > 0 for x in cut) <= len(e)**2,
                    ("clip", a, start, length))
            charge += Fraction(length**2, len(e)**2)
            used = [v+x*x for v, x in zip(used, cut)]
            require(all(v <= g*g for v, g in zip(used, gaps)) and charge <= cost,
                    ("dyadic charge", a, start, length))
            length *= 2
    return cost


def check_progression(a, step, length):
    n = len(a)
    b = tuple(x for x in a if x % step == 0)
    k = len(b)
    e = tuple(x for x in a if x < a[0]+2*length)
    h = (length+step-1)//step
    # Compute the support by merging h-term intervals of a common residue.
    def size(points):
        last = {}
        total = 0
        for x in points:
            r = x % step
            total += min(h, (x-last.get(r, x-h*step))//step)
            last[r] = x
        return total
    q, w = size(b), size(e)
    require(2*k*len(e)*h <= n*k*k + h*(q-k*k+3*w), ("AP", n, step, length))
    require(w <= 3*length, ("support", n, step, length))
    if n*k*k <= length*h and q <= k*k+2*length:
        require(k*len(e) <= 6*length, ("prefix", n, step, length))
        return 1
    return 0


def probe(inject):
    a = (0, 1)
    require(check_gaps(a) == 2, "calibration at {0,1}")
    check_energy(a, a)
    check_translate(a, a, a, a, extra=9 if inject else 0)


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
    if "--control" in sys.argv or "--plant" in sys.argv:
        probe("--plant" in sys.argv)
        print("CONTROL_OK")
        return
    probe(False)
    checks = tested = eligible = 0
    smallest = None
    digest = hashlib.sha256()
    for a in subsets(range(8)):
        if not a or len(add(a, a)) != len(a)*(len(a)+1)//2:
            continue
        tested += 1
        cost = check_gaps(a)
        digest.update(json.dumps([a, cost]).encode())
        for u in subsets(range(4)):
            check_energy(a, u)
            for b in subsets(a):
                for e in subsets(a):
                    slack = check_translate(a, b, e, u)
                    checks += 1
                    if a and b and e and u:
                        smallest = slack if smallest is None else min(smallest, slack)
    for p in (3, 5, 11, 31, 101, 257):
        a = tuple(2*p*i + i*i % p for i in range(p))
        check_gaps(a)
        for step in (1, 2, 5, 17):
            scaled = tuple(step*x for x in a)
            for j in range((step*p*p*4).bit_length()):
                eligible += check_progression(scaled, step, 2**j)
    require(eligible > 0, "empty AP test")
    print(f"Sidon sets={tested} translate checks={checks} min nonempty slack={smallest} ({float(smallest):.4f})")
    print(f"AP probes meeting conditions={eligible} gap coefficient=1/36 ({1/36:.8f})")
    print("sha256 of ordered small-set gap records", digest.hexdigest())
    script = Path(__file__)
    manifest = {"script": script.name, "script_sha256": hashlib.sha256(script.read_bytes()).hexdigest(),
                "constants": {"slack": str(smallest), "sets": str(tested),
                              "checks": str(checks), "ap": str(eligible), "loss": str(6**2)}}
    script.with_name("constants.json").write_text(json.dumps(manifest, indent=2)+"\n")


if __name__ == "__main__":
    main()
