"""Exhaust exact-lag data at bounded diameter and test the homometric variance step."""
from collections import Counter, defaultdict
from itertools import combinations
import hashlib
import json
from math import comb
from pathlib import Path
import subprocess
import sys


def require(ok, label):
    if not ok:
        print("VIOLATION:", label)
        raise SystemExit(10)


def correlation(w):
    return tuple(sum(w[j]*w[j+h] for j in range(len(w)-h)) for h in range(len(w)))


def ordered_sum(a, b, d):
    count = Counter(x+y for x in a for y in b)
    return tuple(count[i] for i in range(2*d+1))


def positive(a):
    return tuple(sorted(y-x for x, y in combinations(a, 2)))


def variance(a):
    return len(a)*sum(x*x for x in a)-sum(a)**2


def decode(w, n, h, tighten=False):
    a2 = tuple(i for i, t in enumerate(w) if t == 1)
    require(positive(a2) == tuple(2*d for d in h), ("parity", w, h))
    require(all(i % 2 == 0 for i in a2), ("even positions", w, h))
    a = tuple(i//2 for i in a2)
    require(len(a) == n and positive(a) == h, ("difference recovery", w, h))
    require(ordered_sum(a, a, max(h)) == w, ("sum recovery", w, h))
    check_factor(a, a, w, tighten)


def check_factor(b, c, w, tighten=False):
    n = len(b)
    if max(w) > 2:
        return False
    partners = [[y for y in c if w[x+y] == 1] for x in b]
    require(all(len(s) == 1 for s in partners), ("singletons", b, c))
    perm = tuple(s[0] for s in partners)
    require(tuple(sorted(perm)) == c, ("permutation", b, c))
    singles = tuple(i for i, t in enumerate(w) if t == 1)
    delta = tuple(x-y for x, y in zip(b, perm))
    require(variance(singles)+variance(delta) == 4*variance(b), ("parallelogram", b, c))
    require(variance(singles) <= 4*variance(b)-int(tighten), ("variance bound", b, c))
    gap = 4*variance(b)-variance(singles)
    require(gap != 0 or b == c, ("equality", b, c, gap))
    require(n == len(singles), ("count", b, c))
    return True


def exhaustive():
    words = solutions = flips = 0
    for d in range(1, 8):
        for n in range(2, 5):
            k = comb(n, 2)
            if k > d:
                continue
            targets = defaultdict(list)
            for low in combinations(range(1, d), k-1):
                h = low+(d,)
                r = tuple(n if i == 0 else int(abs(i) in h) for i in range(-d, d+1))
                targets[correlation(r)].append(h)
            for j in combinations(range(1, 2*d), n-2):
                allowed = tuple(x for x in range(1, 2*d) if x not in j)
                for pairs in combinations(allowed, k):
                    w = [0]*(2*d+1)
                    w[0] = w[-1] = 1
                    for x in j:
                        w[x] = 1
                    for x in pairs:
                        w[x] = 2
                    words += 1
                    for h in targets.get(correlation(w), ()):
                        decode(tuple(w), n, h)
                        solutions += 1
        groups = defaultdict(list)
        for k in range(d):
            for inside in combinations(range(1, d), k):
                a = (0,)+inside+(d,)
                diff = positive(a)
                if len(set(diff)) == len(diff):
                    groups[diff].append(a)
        require(len(groups) > 0, ("groups", d))
        flips += sum(len(v) for v in groups.values())
    require(flips == solutions, ("exact converse", flips, solutions))
    return words, solutions


def homometric():
    cases = surviving = ambiguous = 0
    for d in range(1, 19):
        groups = defaultdict(list)
        for k in range(1, d+1):
            if k*(k+1)//2 > d:
                break
            for inside in combinations(range(1, d), k-1):
                b = (0,)+inside+(d,)
                diff = positive(b)
                if len(set(diff)) == len(diff):
                    groups[diff].append(b)
        for group in groups.values():
            for b in group:
                for c in group:
                    w = ordered_sum(b, c, d)
                    cases += 1
                    if b != c and c != tuple(d-x for x in reversed(b)):
                        ambiguous += 1
                    if check_factor(b, c, w):
                        surviving += 1
    require(ambiguous > 0, ("non-reflected test coverage", ambiguous))
    return cases, surviving, ambiguous


def main():
    if "--self-test" in sys.argv:
        for arg, code, word in [("--plant", 10, "VIOLATION:"), ("--control", 0, "CONTROL_OK")]:
            p = subprocess.run([sys.executable, __file__, arg], capture_output=True, text=True)
            print(p.stdout, end="")
            if p.returncode != code or word not in p.stdout:
                raise SystemExit("self-test failed: " + p.stderr)
        return
    if "--plant" in sys.argv or "--control" in sys.argv:
        decode((1, 2, 1), 2, (1,), "--plant" in sys.argv)
        print("CONTROL_OK")
        return
    words, solutions = exhaustive()
    cases, surviving, ambiguous = homometric()
    print(f"words={words} exact={solutions} ordered homometric pairs={cases}")
    print(f"surviving={surviving} noncongruent={ambiguous} variance factor=4 ({4.0:.1f})")
    path = Path(__file__)
    constants = dict(words=str(words), solutions=str(solutions), cases=str(cases),
                     surviving=str(surviving), ambiguous=str(ambiguous))
    path.with_name("constants.json").write_text(json.dumps({
        "script": path.name, "script_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "constants": constants}, indent=2)+"\n")


if __name__ == "__main__":
    main()
