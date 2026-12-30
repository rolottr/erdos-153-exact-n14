"""Exact checks for the two-shift estimate and the dyadic missing-difference charge."""
import hashlib
import itertools as it
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path
import subprocess
import sys


def require(ok, label):
    if not ok:
        print("VIOLATION:", label)
        raise SystemExit(10)


def test(a, d, width, left, right, fault=False):
    n, h = len(a), len(left)
    e = sum(x < a[0]+2*width for x in a)
    defect = sum(y-x not in d for x in left for y in right)
    u = Counter(x+y for x in a for y in left)
    v = Counter(x+y for x in a for y in right)
    cross = sum(u[z]*v[z] for z in v)
    norm = sum((u[z]-v[z])**2 for z in u.keys() | v.keys())
    require(cross + defect == h*h, ("intersections", a, left, right))
    require(norm <= 2*(h*n+defect), ("energy", a, left, right))
    strip = sum(u[z]-v[z] for z in u if z < a[0]+3*width)
    require(strip >= e*h+int(fault), ("left strip", a, left, right, strip))
    require((e*h)**2 <= 3*width*norm, ("strip CS", a, left, right))
    require((e*h)**2 <= 6*width*(h*n+defect), ("prefix", a, left, right))
    return defect


def check_cost(a, first):
    n = len(a)
    d = {x-y for x in a for y in a if x > y}
    b = sorted({x+y for x in a for y in a})
    cost = sum((y-x)**2 for x, y in zip(b, b[1:]))
    width = first
    charge = Fraction(0)
    while width <= a[-1]-a[0]:
        best = None
        for z in (2*width, 2*width+1, 3*width, 7*width, 2*width+a[-1]-a[0]):
            holes = sum(t not in d for t in range(z, z+2*width))
            if n <= 6:
                defect = test(a, d, width, range(width), range(z+width, z+2*width))
                require(defect <= width*holes, ("annulus", a, width, z))
            best = min(holes, best) if best is not None else holes
        charge += Fraction(width*width, 6*(n+best))
        require(charge*len(b) <= cost*n*n, ("weighted mean", a, first, width))
        require(charge <= cost, ("weighted cost", a, first, width))
        width *= 2


def main():
    if "--self-test" in sys.argv:
        for arg, code, word in [("--plant", 10, "VIOLATION:"), ("--control", 0, "CONTROL_OK")]:
            p = subprocess.run([sys.executable, __file__, arg], capture_output=True, text=True)
            print(p.stdout, end="")
            if p.returncode != code or word not in p.stdout:
                raise SystemExit("self-test failed: " + p.stderr)
        return
    if "--plant" in sys.argv or "--control" in sys.argv:
        test((0, 3), {3}, 1, (0,), (3,), "--plant" in sys.argv)
        print("CONTROL_OK")
        return
    sets = [a for k in range(1, 9) for a in it.combinations(range(8), k)
            if len({x+y for x in a for y in a}) == k*(k+1)//2]
    cases = costs = large = 0
    for a in sets:
        d = {x-y for x in a for y in a if x > y}
        for width in range(1, 5):
            for h in range(1, width+1):
                for left in it.combinations(range(width), h):
                    for right in it.combinations(range(3*width, 3*width+5), h):
                        test(a, d, width, left, right)
                        cases += 1
        for first in range(1, 8):
            check_cost(a, first)
            costs += 1
    for p in (7, 11, 19, 31, 61, 127):
        for dilation in (1, 2, 5):
            a = tuple(dilation*(2*p*x+(x*x % p)) for x in range(p))
            require(len({x+y for x in a for y in a}) == p*(p+1)//2, ("Sidon", p))
            for first in (1, p-1, p, p+1):
                check_cost(a, first)
                large += 1
    print(f"sets={len(sets)} shift pairs={cases} dyadic checks={costs} progression checks={large}")
    print(f"cost factor=1/6 ({1/6:.8f})")
    path = Path(__file__)
    constants = dict(sets=str(len(sets)), cases=str(cases), costs=str(costs), large=str(large))
    path.with_name("constants.json").write_text(json.dumps({
        "script": path.name, "script_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "constants": constants}, indent=2)+"\n")


if __name__ == "__main__":
    main()
