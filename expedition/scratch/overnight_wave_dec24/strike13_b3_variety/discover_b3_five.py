#!/usr/bin/env python3
"""Five-variable companion to discover_b3_variety.py (exact integers only).

A five-variable function is a 32-bit truth table; x_k = bit k of the point index.
L2(5) = functions computable by at most two three-input gates.
"""
import itertools
import random
import sys
from collections import Counter

sys.path.insert(0, __import__("os").path.dirname(__file__))
import discover_b3_variety as d4

N5 = 32
X5 = [sum(1 << i for i in range(32) if (i >> k) & 1) for k in range(5)]


def bit(T, i):
    return (T >> i) & 1


def rows(T, A, B):
    """8 rows (indexed by x_A) of 4 entries (indexed by x_B), each row as a 4-bit int."""
    out = []
    for ra in range(8):
        r = 0
        for cb in range(4):
            i = 0
            for t in range(3):
                i |= ((ra >> t) & 1) << A[t]
            for t in range(2):
                i |= ((cb >> t) & 1) << B[t]
            r |= bit(T, i) << cb
        out.append(r)
    return out


PARTS = [(A, tuple(k for k in range(5) if k not in A)) for A in itertools.combinations(range(5), 3)]
POP4 = [bin(x).count("1") for x in range(16)]
PAIRS = [(r, s) for r in range(16) for s in range(r, 16)]


def two_median(rs, stop_at=-1):
    best = 99
    for r, s in PAIRS:
        c = 0
        for x in rs:
            a = POP4[x ^ r]
            b = POP4[x ^ s]
            c += a if a < b else b
            if c >= best:
                break
        if c < best:
            best = c
            if best <= stop_at:
                return best
    return best


def embed4(T4, e):
    """5-variable table of the 4-variable table T4 placed on the variables other than e."""
    oth = [k for k in range(5) if k != e]
    out = 0
    for i in range(32):
        j = sum(((i >> oth[t]) & 1) << t for t in range(4))
        if bit(T4, j):
            out |= 1 << i
    return out


def main():
    say = print
    # disjoint class for one partition
    A, B = PARTS[0]
    Dsize = 16 + 120 * 254
    say("|D_A| formula (<=2 distinct rows of 8x4) =", Dsize)
    D = set()
    for A, B in PARTS:
        for r in range(16):
            for s in range(r, 16):
                for sel in range(256):
                    if r == s and sel:
                        continue
                    T = 0
                    for ra in range(8):
                        row = s if (sel >> ra) & 1 else r
                        for cb in range(4):
                            if (row >> cb) & 1:
                                i = sum(((ra >> t) & 1) << A[t] for t in range(3)) | sum(((cb >> t) & 1) << B[t] for t in range(2))
                                T |= 1 << i
                    D.add(T)
    say("|union of D_A over 10 partitions| =", len(D))
    L2_4 = d4.brute_L2()
    E = set()
    for e in range(5):
        for T4 in L2_4:
            E.add(embed4(T4, e))
    say("|functions on <=4 variables lying in L2| =", len(E))
    L25 = D | E
    say("|L2(5)| =", len(L25), " (overlap D and E:", len(D & E), ")")
    # sphere-covering lower bound
    tot = 1 << 32
    vol = 0
    for r in range(33):
        vol += __import__("math").comb(32, r)
        if len(L25) * vol >= tot:
            say("sphere-covering lower bound on rho_2(5): r >=", r)
            break
    # worst-case 2-median for one partition: upper bound on rho_2(5)
    worst = 0
    arg = None
    for ms in itertools.combinations_with_replacement(range(16), 8):
        c = two_median(ms, stop_at=worst)
        if c > worst:
            worst, arg = c, ms
    say("max over 8-row multisets of the 2-median cost (single-partition upper bound) =", worst, "e.g.", arg)

    def dist5(T):
        best = min(two_median(rows(T, A, B)) for A, B in PARTS)
        return best

    def dist5_full(T):
        best = dist5(T)
        for e in range(5):
            oth = [k for k in range(5) if k != e]
            # cost of a 4-variable G: disagreeing pairs cost 1, agreeing cost 0 or 2
            base = 0
            agree_mask = 0
            agree_val = 0
            for y in range(16):
                i0 = sum(((y >> t) & 1) << oth[t] for t in range(4))
                i1 = i0 | (1 << e)
                if bit(T, i0) != bit(T, i1):
                    base += 1
                else:
                    agree_mask |= 1 << y
                    agree_val |= bit(T, i0) << y
            if base >= best:
                continue
            m = min(bin((G ^ agree_val) & agree_mask).count("1") for G in L2_4)
            best = min(best, base + 2 * m)
        return best

    def sym5(vec):
        return sum(1 << i for i in range(32) if vec[bin(i).count("1")])
    MAJ5 = sym5([0, 0, 0, 1, 1, 1])
    say("MAJ5 in L2(5):", MAJ5 in L25, " d(MAJ5, L2(5)) =", dist5_full(MAJ5))
    say("MAJ5 distinct rows per partition:", [len(set(rows(MAJ5, A, B))) for A, B in PARTS])
    PAR5 = sym5([0, 1, 0, 1, 0, 1])
    say("PARITY5 in L2(5):", PAR5 in L25)
    symd = {}
    for v in range(64):
        vec = [(v >> k) & 1 for k in range(6)]
        symd["".join(map(str, vec))] = dist5_full(sym5(vec))
    say("symmetric 5-variable functions (values at weights 0..5) -> distance to L2(5):", symd)
    say("symmetric in L2(5):", sum(1 for v in symd.values() if v == 0), "of 64; max distance", max(symd.values()))
    # local search for far functions
    rnd = random.Random(12345)
    best = 0
    bestT = None
    for trial in range(60):
        T = rnd.getrandbits(32)
        cur = dist5_full(T)
        improved = True
        while improved:
            improved = False
            for i in rnd.sample(range(32), 32):
                U = T ^ (1 << i)
                du = dist5_full(U)
                if du > cur:
                    T, cur, improved = U, du, True
                    break
        if cur > best:
            best, bestT = cur, T
            say("  search: new best distance", best, "witness", hex(T))
    say("best lower bound found by search: rho_2(5) >=", best, "witness", hex(bestT))
    rows_w = [sorted(Counter(rows(bestT, A, B)).values()) for A, B in PARTS]
    say("witness row multiplicities per partition:", rows_w)


if __name__ == "__main__":
    main()
