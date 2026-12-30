"""Small integer tests of the short-difference, pruning and matching arguments."""
import hashlib
import itertools as it
import json
from math import comb, isqrt
from pathlib import Path
import subprocess
import sys
from collections import Counter


def require(ok, label):
    if not ok:
        print("VIOLATION:", label)
        raise SystemExit(10)


def diffs(a):
    return {y-x: (x, y) for x, y in it.combinations(a, 2)}


def test_shifts(parent, width, tighten=False):
    n = len(parent)
    w = Counter(a+u for a in parent for u in range(2*width))
    missing = sum(h not in diffs(parent) for h in range(1, width+1))
    norm = sum(x*x for x in w.values())
    top = 2*width*n+2*width*(2*width-1)-2*width*missing
    require(norm <= top-int(tighten), ("short differences", parent, width, norm, top))
    require((2*width*n)**2 <= len(w)*norm, ("support", parent, width))
    if parent[-1]-parent[0] <= n*n+width and n**3 <= width**2:
        require(missing*n*n <= 7*width**2, ("missing", parent, width))
        peak = max(sum(y-x <= width for y in parent if y >= x) for x in parent)
        require(n*peak <= 6*width, ("local count", parent, width))


def graph(parent, cluster, t):
    n, m = len(parent), len(cluster)
    blocks = [Counter(e+s*x for e in cluster for x in parent) for s in (-1, 1)]
    for counts in blocks:
        big = [k for k in counts.values() if k > t]
        inc = sum(big)
        require(inc**2 <= m*(inc+len(big)*(len(big)-1)), ("linear blocks", parent, cluster))
        if t*t >= 4*m:
            require(inc*3 <= 4*m, ("prune", parent, cluster))
    de, dp = diffs(cluster), diffs(parent)
    edges = []
    for h in sorted(de.keys() & dp.keys()):
        e, f = de[h]
        x, y = dp[h]
        if max(blocks[0][e-x], blocks[1][e+y]) <= t:
            edges.append(((x, y), (e, f)))
    if t*t >= 4*m:
        peak = max(max(b.values()) for b in blocks)
        require(len(de.keys() & dp.keys())-len(edges) <= 2*m*peak,
                ("pruning loss", parent, cluster))
    collisions = []
    for pair, label in edges:
        close = far = 0
        for other, indices in edges:
            if other != pair and not set(other).isdisjoint(pair):
                if set(label).isdisjoint(indices):
                    far += 1
                else:
                    close += 1
        require(close <= 8*t and far <= 2*n, ("incident pairs", parent, cluster, label))
        collisions.append((close, far))
    return edges, collisions


def test_seeds(parent, cluster, t):
    edges, collisions = graph(parent, cluster, t)
    m = len(cluster)
    total = 0
    for r in range(2, m+1):
        count = 0
        for seed in it.combinations(cluster, r):
            selected = [a for a, b in edges if set(b).issubset(seed)]
            deg = Counter(x for edge in selected for x in edge)
            isolated = [a for a in selected if deg[a[0]] == deg[a[1]] == 1]
            count += len(isolated)
            total += 1
        floor = sum(comb(m-2, r-2) - same*(comb(m-3, r-3) if r >= 3 else 0)
                    - sep*(comb(m-4, r-4) if r >= 4 else 0)
                    for same, sep in collisions)
        require(count >= floor, ("isolated matching", parent, cluster, r, count, floor))
    return total


def thresholds():
    count = 0
    for power in (16, 20, 32, 63, 100, 256, 512):
        for n in (2**power-1, 2**power, 2**power+1):
            for width in (isqrt(n**3)+1, n*n//256, n*n//512):
                if not n**3 <= width**2 or width*256 > n*n:
                    continue
                m = (128*width+n-1)//n
                r = isqrt(m*m//(4096*n))
                require(m <= n and r >= 2 and r*r <= n, ("seed", n, width))
                require(128**2*n*r*r >= m*m >= 64**2*n*r*r, ("sample", n, width))
                require(2*n*r*r*2048 <= m*m, ("far", n, width))
                require(4*16*16*4*n*r*r <= m*m, ("close", n, width))
                require((m*(m-1)*n*n-14*width**2-24*m*width*n)*2 >= m*m*n*n,
                        ("edges left", n, width))
                require(r*(r-1)*262144*n >= 8*m*(m-1), ("matching", n, width))
                require((m-1)*n+6*width <= 134*width, ("cap", n, width))
                count += 1
    return count


def main():
    if "--self-test" in sys.argv:
        for arg, code, word in [("--plant", 10, "VIOLATION:"), ("--control", 0, "CONTROL_OK")]:
            p = subprocess.run([sys.executable, __file__, arg], capture_output=True, text=True)
            print(p.stdout, end="")
            if p.returncode != code or word not in p.stdout:
                raise SystemExit("self-test failed: " + p.stderr)
        return
    if "--plant" in sys.argv or "--control" in sys.argv:
        test_shifts((0, 1), 1, "--plant" in sys.argv)
        print("CONTROL_OK")
        return
    sets = [a for k in range(2, 9) for a in it.combinations(range(8), k)
            if len(diffs(a)) == comb(k, 2)]
    pairs = seeds = 0
    for parent in sets:
        for width in range(1, 13):
            test_shifts(parent, width)
        for cluster in sets:
            for t in (1, 2, 3, 4):
                seeds += test_seeds(parent, cluster, t)
                pairs += 1
    scales = thresholds()
    print(f"Sidon parents={len(sets)} graph cases={pairs} seeds={seeds} scales={scales}")
    print(f"matching coefficient=1/262144 ({1/262144:.10f}), width loss=134")
    path = Path(__file__)
    constants = dict(parent=str(len(sets)), pairs=str(pairs), seeds=str(seeds),
                     scales=str(scales), match="262144", loss="134")
    path.with_name("constants.json").write_text(json.dumps({
        "script": path.name, "script_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "constants": constants}, indent=2)+"\n")


if __name__ == "__main__":
    main()
