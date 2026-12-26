"""Certificate verifier for the Erdos #1073 census (exact integers only).

Usage:
  python3 -I verify_cert.py LIST COUNTS X WORKERS [REF_LIST REF_BOUND]

LIST   lines "u n": the claimed set of composite u < X with u | n!+1 for some
       n, with n the least such witness, strictly increasing in u.
COUNTS lines "x c": claimed A(x) = #{u in LIST : u < x}, for x <= X.
REF_LIST/REF_BOUND: an independently produced list; the restriction of LIST
       to u < REF_BOUND must coincide with it line for line (u and n).

Soundness checks per row: format, 4 <= u < X, strict increase, a
Miller-Rabin compositeness witness (a valid proof of compositeness), and a
direct scan m = 1..n of m! mod u with m! != -1 for m < n and n! == -1.
Exit 0 iff every check passes.
"""
import re
import sys
from multiprocessing import Pool

ROW = re.compile(r"^([0-9]+) ([0-9]+)$")
BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


class Reject(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise Reject(msg)


def mr_composite_witness(u):
    """Return a base a proving u composite, or 0 if none found."""
    if u % 2 == 0:
        return 2 if u > 2 else 0
    d, s = u - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in BASES:
        if a % u == 0:
            continue
        x = pow(a, d, u)
        if x == 1 or x == u - 1:
            continue
        for _ in range(s - 1):
            x = x * x % u
            if x == u - 1:
                break
        else:
            return a
    return 0


def check_row(row):
    u, n = row
    if mr_composite_witness(u) == 0:
        return "no compositeness witness for u=%d" % u
    r = 1
    for m in range(1, n + 1):
        r = r * m % u
        if r == u - 1 and m < n:
            return "u=%d has smaller witness %d < %d" % (u, m, n)
    if r != u - 1:
        return "u=%d does not divide %d!+1" % (u, n)
    return ""


def read_rows(path):
    rows = []
    with open(path) as fh:
        for i, line in enumerate(fh, 1):
            m = ROW.match(line.rstrip("\n"))
            require(m is not None, "%s:%d malformed %r" % (path, i, line))
            rows.append((int(m.group(1)), int(m.group(2))))
    return rows


def verify(argv):
    require(len(argv) in (4, 6), "usage")
    rows = read_rows(argv[0])
    X = int(argv[2])
    W = int(argv[3])
    prev = 0
    for u, n in rows:
        require(4 <= u < X, "u=%d out of range" % u)
        require(u > prev, "not strictly increasing at u=%d" % u)
        require(n >= 1, "bad witness at u=%d" % u)
        prev = u
    # heavy rows last so the pool stays busy
    order = sorted(rows, key=lambda t: -t[1])
    with Pool(W) as pool:
        for msg in pool.imap_unordered(check_row, order, chunksize=8):
            require(msg == "", msg)
    counts = read_rows(argv[1])
    require(len(counts) > 0, "empty counts")
    us = [u for u, _ in rows]
    for x, c in counts:
        require(x <= X, "count point %d beyond X" % x)
        actual = sum(1 for u in us if u < x)
        require(actual == c, "A(%d): claimed %d, list gives %d" % (x, c, actual))
    if len(argv) == 6:
        ref = read_rows(argv[4])
        B = int(argv[5])
        mine = [r for r in rows if r[0] < B]
        require(all(r[0] < B for r in ref), "reference row beyond its bound")
        require(mine == ref, "list differs from reference below %d" % B)
    return len(rows)


def main():
    try:
        k = verify(sys.argv[1:])
    except Reject as e:
        sys.stdout.write("REJECT %s\n" % e)
        raise SystemExit(1)
    except (OSError, ValueError) as e:
        sys.stdout.write("REJECT io/parse %s\n" % e)
        raise SystemExit(1)
    sys.stdout.write("ACCEPT rows=%d\n" % k)


if __name__ == "__main__":
    main()
