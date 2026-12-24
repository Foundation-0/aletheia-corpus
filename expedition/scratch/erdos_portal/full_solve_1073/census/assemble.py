"""Assemble the composite moduli u < X from oracle-A hits.

Usage: python3 -I assemble.py X hits.txt out_prefix
Writes out_prefix.list ("u n" per line, n the least witness, sorted by u)
and out_prefix.counts ("x A(x)" at x = 10^k and 2*10^k up to X).
Integer arithmetic only.
"""
import sys


def fail(msg):
    sys.stderr.write("assemble: " + msg + "\n")
    raise SystemExit(1)


def products(primes, X):
    """All u < X that are products of q^e, 0<=e<=v, with Omega(u) >= 2."""
    out = []

    def rec(i, cur, om):
        if om >= 2:
            out.append(cur)
        for j in range(i, len(primes)):
            q, v = primes[j]
            if cur * q >= X:
                break
            val = cur
            for e in range(1, v + 1):
                val *= q
                if val >= X:
                    break
                rec(j + 1, val, om + e)

    rec(0, 1, 0)
    return out


def main():
    if len(sys.argv) != 4:
        fail("usage")
    X = int(sys.argv[1])
    by_n = {}
    with open(sys.argv[2]) as fh:
        for line in fh:
            parts = line.split()
            if len(parts) != 3:
                fail("bad line " + repr(line))
            n, q, v = (int(t) for t in parts)
            if not (1 <= n < q and v >= 1):
                fail("bad hit " + repr(line))
            by_n.setdefault(n, []).append((q, v))
    best = {}
    for n in sorted(by_n):
        ps = sorted(by_n[n])
        for u in products(ps, X):
            if u not in best:
                best[u] = n
    us = sorted(best)
    with open(sys.argv[3] + ".list", "w") as fh:
        for u in us:
            fh.write("%d %d\n" % (u, best[u]))
    marks = []
    t = 10
    while t <= X:
        marks.append(t)
        if 2 * t <= X:
            marks.append(2 * t)
        if 5 * t <= X:
            marks.append(5 * t)
        t *= 10
    if X not in marks:
        marks.append(X)
    marks.sort()
    with open(sys.argv[3] + ".counts", "w") as fh:
        i = 0
        for m in marks:
            while i < len(us) and us[i] < m:
                i += 1
            fh.write("%d %d\n" % (m, i))
    print("X=%d A=%d hits=%d" % (X, len(us), sum(len(v) for v in by_n.values())))


if __name__ == "__main__":
    main()
