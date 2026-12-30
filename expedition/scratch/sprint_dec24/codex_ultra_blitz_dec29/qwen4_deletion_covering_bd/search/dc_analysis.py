#!/usr/bin/env python3
"""Analysis toolkit (stdlib only, exact integers).  Not the final verifier;
used to explore structure, independently re-check C witnesses, and measure
construction constants.  Zero floats."""
import sys
from fractions import Fraction


def deletions(x, n):
    """set of (n-1)-bit ints obtained by deleting one position from n-bit x."""
    out = set()
    for d in range(n):
        y = 0
        for i in range(n):
            if i == d:
                continue
            y = (y << 1) | ((x >> (n - 1 - i)) & 1)
        out.add(y)
    return out


def insertion_ball(y, n):
    """set of n-bit supersequences of (n-1)-bit y (|.| = n+1)."""
    out = set()
    for p in range(n + 1):
        for b in (0, 1):
            # insert b at position p (0-indexed from left) into (n-1)-bit y
            x = 0
            for i in range(n):
                if i < p:
                    bit = (y >> (n - 2 - i)) & 1
                elif i == p:
                    bit = b
                else:
                    bit = (y >> (n - 1 - i)) & 1
                x = (x << 1) | bit
            out.add(x)
    return out


def windows(w, n):
    p = len(w)
    return [sum(w[(a + t) % p] << (n - 1 - t) for t in range(n)) for a in range(p)]


def covers(w, n):
    T = 1 << (n - 1)
    seen = set()
    for x in windows(w, n):
        seen |= deletions(x, n)
    return len(seen) == T, seen


def vt(x, n, mod=None):
    if mod is None:
        mod = n + 1
    return sum((i + 1) * ((x >> (n - 1 - i)) & 1) for i in range(n)) % mod


def runs(x, n):
    r = 1
    for i in range(n - 1):
        if ((x >> (n - 1 - i)) & 1) != ((x >> (n - 2 - i)) & 1):
            r += 1
    return r


def parse_word(s):
    return [int(c) for c in s.strip()]


def balance_defect(S, n):
    """S set of n-bit edges; return total |in-out| over (n-1)-vertices."""
    from collections import defaultdict
    indeg = defaultdict(int)
    outdeg = defaultdict(int)
    for x in S:
        u = x >> 1            # prefix n-1 bits
        v = x & ((1 << (n - 1)) - 1)  # suffix n-1 bits
        outdeg[u] += 1
        indeg[v] += 1
    verts = set(indeg) | set(outdeg)
    return sum(abs(indeg[v] - outdeg[v]) for v in verts)


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    witnesses = {
        2: "01", 3: "01", 4: "001101", 5: "0001101101",
        6: "0000101011110101", 7: "000010101100101110111001",
    }
    if n == 0:
        print("== independent re-check of C witnesses + ratio table ==")
        for k in sorted(witnesses):
            w = parse_word(witnesses[k])
            ok, seen = covers(w, k)
            p = len(w)
            ratio = Fraction(k * p, 1 << k)
            print(f"n={k} p={p} covers={ok} targets={len(seen)}/{1<<(k-1)} "
                  f"ratio={ratio}={float(ratio):.6f}")
        return
    if n in witnesses:
        w = parse_word(witnesses[n])
        ok, seen = covers(w, n)
        print(f"n={n} word={''.join(map(str,w))} covers={ok}")
        ws = windows(w, n)
        from collections import Counter
        rc = Counter(runs(x, n) for x in ws)
        print("window run-count histogram:", dict(sorted(rc.items())))
        # how many targets covered multiple times
        mult = Counter()
        for x in ws:
            for y in deletions(x, n):
                mult[y] += 1
        mc = Counter(mult.values())
        print("target coverage multiplicity histogram:", dict(sorted(mc.items())))
        S = set(ws)
        print("distinct windows:", len(S), "balance_defect:", balance_defect(S, n))
        return


if __name__ == "__main__":
    main()