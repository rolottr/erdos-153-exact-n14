"""Check the binning lemma and small mixed sums on deterministic finite inputs."""
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import sys


def require(ok, info):
    if not ok:
        print("VIOLATION:", info)
        raise SystemExit(10)


def add(s, t):
    return {i+j for i in s for j in t}


def subsets(s):
    for k in range(len(s)+1):
        for a in itertools.combinations(s, k):
            yield set(a)


def bins(a, d, k, v, b, fault=False):
    width = d//k
    cells = {}
    for z in v:
        r, u = divmod(z-2*a, width)
        require(0 <= r < 4*k+1 and 0 <= u < width,
                ("bin", z, a, d, width))
        cells.setdefault(r, set()).add(u)
    best = max(cells, key=lambda r: len(cells[r]))
    u = cells[best]
    require(len(u)*(4*k+1) >= len(v), ("pigeonhole", v, k))
    cap = len(add(b, v)) - int(fault)
    require(len(add(b, u)) <= cap, ("translated support", a, d, v, b, cap))


def parameters():
    count = 0
    for q in (0, 1, 2, 5, 10, 20, 40):
        k = 2**q
        for n in (8*k, 8*k+1, 32*k*(4*k+1), 2**40*k):
            for d in ((n*n-2+3)//4, n*n, 5*n*n+1):
                width = d//k
                m = 16*k*n
                r = n*n//(8*k)
                require(0 < width and width*k <= d <= 2*k*width and 2*d//width < 4*k+1,
                        ("width", n, d, k))
                require(r <= 2*width and n**3 <= m*width, ("support threshold", n, d, k))
                require((r+1)*8*k > n*n, ("cutoff", n, k))
                count += 1
    return count


def boxes():
    count = 0
    for x, y, d, e, r in itertools.product((1, 3, 5), (1, 2, 7), (1, 4), (2, 11), (1, 2, 4, 8)):
        p = {(i,j) for i in range(x) for j in range(y)}
        b = {i*d+j*e for i,j in p}
        cells = {}
        for i,j in p:
            cells.setdefault((i*r//x,j*r//y), set()).add(i*d+j*e)
        c = max(cells.values(), key=len)
        require(len(c)*r*r >= len(b), ("box cells", x, y, r))
        triple = add(b, add(c, c))
        require(len(triple)*r*r <= x*y*(r+2)**2, ("box expansion", x, y, d, e, r))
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
        bins(3, 6, 2, {9, 10}, {3, 5}, "--plant" in sys.argv)
        print("CONTROL_OK")
        return
    small = 0
    for a in subsets(range(8)):
        n = len(a)
        if n < 2 or len(add(a, a)) != n*(n+1)//2:
            continue
        lo, d = min(a), max(a)-min(a)
        require(n*n <= 4*d+2, ("span", a))
        for c in subsets(a):
            if not c:
                continue
            v = add(c, c)
            require(len(c)**2 <= 2*len(v), ("pair support", c))
            for k in (1, 2, 4):
                if k <= d:
                    bins(lo, d, k, v, a)
                    small += 1
    scale = parameters()
    grid = boxes()
    print(f"small bins={small} integer crossovers={scale} rank-two boxes={grid}")
    print(f"threshold factors=16,8; cost per scale=1/36 ({1/36:.8f})")
    script = Path(__file__)
    constants = dict(small=str(small), scale=str(scale), grid=str(grid))
    script.with_name("constants.json").write_text(json.dumps({
        "script": script.name, "script_sha256": hashlib.sha256(script.read_bytes()).hexdigest(),
        "constants": constants}, indent=2)+"\n")


if __name__ == "__main__":
    main()
