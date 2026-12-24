"""Check the finite reductions and the real 223 field protocol on the review commit."""
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import subprocess
import sys
import tempfile


def require(ok, label):
    if not ok:
        raise ValueError(label)


def check_local(k):
    universe = set(range(1, 2*k))
    survivors = set()
    sum_free = 0
    for items in combinations(sorted(universe), k-1):
        s = set(items)
        if any(x+y in s for x in items for y in items):
            continue
        sum_free += 1
        steps = s.intersection(2*k-x for x in s)
        if all((2*k//gcd(x, 2*k)) % 2 for x in steps):
            survivors.add(tuple(sorted(universe-s)))
    expected = {tuple(range(1, k+1))}
    if k % 2:
        expected.add(tuple(range(1, k-1))+(k, 2*k-2))
    if k == 5:
        expected.add((1, 4, 5, 6, 7))
    require(expected == survivors, ("local", k, survivors))
    print(f"k={k} sum-free complements={sum_free}, no even step order={len(survivors)}")


def check_odd(k, distances, extra, first):
    n = 2*k
    steps = [x for x in range(1, n) if x not in distances and n-x not in distances]
    require(len(steps) == 2 and gcd(n, steps[0]) == 2, "cycle decomposition")
    require(all(a in distances or b in distances or a+b in distances
                for a in range(1, n) for b in range(1, n-a)), "window packing")
    pairs = [(a, b) for a, b in combinations(range(n), 2)
             if b-a not in distances and (n+a >= first or n+a-b not in distances)]
    require(len(pairs) == n and all(b-a in steps for a, b in pairs), "sharp obstruction")
    sides = [[(x+j*steps[0]) % n for j in range(1, k)] for x in extra]
    matching = [extra] + [(v, w) for side in sides for v, w in zip(side[::2], side[1::2])]
    colours = {x: i for i, edge in enumerate(matching) for x in edge}
    require(len(colours) == n and len(matching) == k, "matching")
    require(all(colours[i % n] != colours[(i+d) % n] for d in distances
                for i in range(first-1-d)), "shorter interval colouring")


def check_clique(k, s, b):
    q = k*s+1
    p = k*b+(b+s-1)//s
    require((p-1)*s < q*b <= p*s, "ceiling")
    colours = [((p*((i*s) % q) + q-1)//q) % p for i in range(q)]
    for d in (*range(1, k), k*s):
        for i, c in enumerate(colours):
            gap = (colours[(i+d) % q] - c) % p
            require(b <= gap <= p-b, "clique rotation")


def independent_field(p):
    # Enumerate from a growing list of compatible speeds, using sets of
    # forbidden quotients in place of the producer's ratio matrix.
    speeds = range(1, p//2+1)
    def fold(x):
        return min(x % p, -x % p)
    good = {x: sum(1 << t for t in speeds if 6*fold(t*x) >= p) for x in speeds}
    higher = {x: sum(1 << y for y in speeds if y > x) for x in speeds}
    def bits(mask):
        while mask:
            i = mask.bit_length()-1
            mask ^= 1 << i
            yield i
    def grow(prefix, avail, times):
        if len(prefix) == 5:
            for t in bits(times):
                avail &= ~good[t]
                if not avail:
                    return
            for x in bits(avail):
                yield prefix+(x,)
        else:
            for x in bits(avail):
                yield from grow(prefix+(x,), avail & allowed[x], times & good[x])
    result = []
    allowed = higher.copy()
    for b in range(2, p//2+1):
        if allowed[1] & (1 << b):
            result.extend(grow((1, b), allowed[1] & allowed[b], good[1] & good[b]))
        for x in speeds:
            u, v = sorted((x, fold(b*x)))
            allowed[u] &= ~(1 << v)
    return "".join(" ".join(map(str, row))+" \n" for row in sorted(result))


def check_review():
    raw = independent_field(223)
    require(len(raw.splitlines()) == 789 and sha256(raw.encode()).hexdigest() ==
            "c2178d0c2b42896efb982ce14a16e9c17749c880f8b23721485b9f8fcc678450", "field digest")
    print("Independent 223 enumeration matches all 789 producer rows.", flush=True)
    repo = Path(__file__).resolve().parents[4] / "astra-w3o-solved-conjectures/repo"
    ref = "062b7b1651b99c23750cc604243d19ff3424c28a"
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for path in ("tight-six-speeds/modular.cpp", "six-speed-spectrum/check-fields.cpp",
                     "six-speed-spectrum/verify.py", "six-speed-spectrum/test_fields.py",
                     "six-speed-spectrum/primes.json", "six-speed-spectrum/covers.json"):
            dest = tmp / path
            dest.parent.mkdir(exist_ok=True)
            dest.write_bytes(subprocess.check_output(["git", "-C", repo, "show", ref+":results/"+path]))
        options = ["-I", "-B"] + ["-O"]*sys.flags.optimize
        for flag in sys.warnoptions:
            options.extend(["-W", flag])
        subprocess.run([sys.executable, *options, tmp/"six-speed-spectrum/test_fields.py"], check=True)


if __name__ == "__main__":
    for k in range(5, 11):
        check_local(k)
    for k in range(5, 52, 2):
        check_odd(k, set(range(1, k-1)) | {k, 2*k-2}, (k-3, 2*k-1), 3*k-2)
    check_odd(5, {1, 4, 5, 6, 7}, (6, 9), 17)
    for k in range(5, 17):
        for s in range(1, 12):
            for b in range(1, 14):
                check_clique(k, s, b)
    print("Sharp intervals for 25 exceptional sets and 1716 clique rotations passed.")
    check_review()
