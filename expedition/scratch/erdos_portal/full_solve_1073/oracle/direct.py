"""Erdos #1073 oracle B: modulus-major brute force (independent of census/).

Usage: python3 -I direct.py Y WORKERS > direct_Y.list
For every composite u < Y it iterates n = 1, 2, ... computing n! mod u and
stops at the first n with gcd(n! mod u, u) > 1.  Once some prime p | u divides
n!, it divides every later m! too, so u can never divide m!+1 afterwards; the
scan is therefore exhaustive.  Prints "u n" (least n with u | n!+1) for every
hit, sorted by u.  The test of compositeness is trial division.  Integer
arithmetic only; no shared code with the C sweep.
"""
import math
import sys
from multiprocessing import Pool


def is_composite(u):
    if u < 4:
        return False
    d = 2
    while d * d <= u:
        if u % d == 0:
            return True
        d += 1
    return False


def scan_one(u):
    r = 1
    n = 0
    while True:
        n += 1
        r = (r * n) % u
        if r == u - 1:
            return n
        if math.gcd(r, u) > 1:
            return 0


def work(bounds):
    lo, hi = bounds
    out = []
    # local smallest-factor sieve on [lo, hi) for the compositeness test
    size = hi - lo
    small = bytearray(size)  # 1 => composite
    d = 2
    while d * d < hi:
        start = max(d * d, ((lo + d - 1) // d) * d)
        for j in range(start, hi, d):
            small[j - lo] = 1
        d += 1
    for u in range(max(lo, 4), hi):
        if not small[u - lo]:
            continue
        n = scan_one(u)
        if n:
            out.append((u, n))
    return out


def main():
    if len(sys.argv) != 3:
        sys.stderr.write("usage: direct.py Y WORKERS\n")
        raise SystemExit(2)
    Y = int(sys.argv[1])
    W = int(sys.argv[2])
    step = 1 << 16
    chunks = [(lo, min(lo + step, Y)) for lo in range(0, Y, step)]
    with Pool(W) as pool:
        res = pool.map(work, chunks, chunksize=1)
    rows = [row for part in res for row in part]
    rows.sort()
    for u, n in rows:
        if not is_composite(u):
            sys.stderr.write("internal: non-composite %d\n" % u)
            raise SystemExit(1)
        sys.stdout.write("%d %d\n" % (u, n))


if __name__ == "__main__":
    main()
