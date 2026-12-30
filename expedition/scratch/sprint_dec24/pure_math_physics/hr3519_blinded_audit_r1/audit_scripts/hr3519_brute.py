#!/usr/bin/env python3
"""Exact searches for boundary ranks (blinded, independent, zero-float).

Question at (k,n): is there an intersecting family of k-subsets of [n] in which
the k+2 points T={0..k+1} all have degree >= D+1, D=C(n-2,k-2)?
(WLOG T is the first k+2 points by symmetry.)

Engine A (plain): no normalisation at all; cover-style branching on the most
constrained deficient point of T, "first included candidate" splitting, and
degree-capacity pruning.  Complete.
Engine B (shifted): same, but restricted to families closed under the shifts
outside->T and later-outside->earlier-outside (valid WLOG by Section 1 of the
report: these shifts preserve size and intersection and never lower degrees in T).

Positive controls (3,7), (4,10) must be FEASIBLE; (3,8), (4,11) are the claims.
"""
import sys
from itertools import combinations
from math import comb

NODES = [0]


def popcount(x):
    return bin(x).count("1")


def setup(n, k):
    sets = list(combinations(range(n), k))
    ms = [sum(1 << x for x in s) for s in sets]
    N = len(sets)
    compat = []
    for i in range(N):
        b = 0
        for j in range(N):
            if ms[i] & ms[j]:
                b |= 1 << j
        compat.append(b)
    return sets, ms, compat


def closure_bits(n, k, sets, ms):
    """Down-closure under shifts j->i (j outside T, i in T or i<j outside)."""
    T = k + 2
    index = dict((m, i) for i, m in enumerate(ms))
    clo = []
    for i in range(len(sets)):
        seen = {ms[i]}
        stack = [ms[i]]
        while stack:
            m = stack.pop()
            for j in range(T, n):
                if m >> j & 1:
                    for t in range(0, j):
                        if not (m >> t & 1):
                            m2 = (m & ~(1 << j)) | (1 << t)
                            if m2 not in seen:
                                seen.add(m2)
                                stack.append(m2)
        b = 0
        for m in seen:
            b |= 1 << index[m]
        clo.append(b)
    return clo


def bits(x):
    while x:
        low = x & -x
        yield low.bit_length() - 1
        x ^= low


def search(n, k, shifted, node_cap):
    sets, ms, compat = setup(n, k)
    N = len(sets)
    T = k + 2
    need = comb(n - 2, k - 2) + 1
    contains = [0] * T
    for i in range(N):
        for v in range(T):
            if ms[i] >> v & 1:
                contains[v] |= 1 << i
    if shifted:
        clo = closure_bits(n, k, sets, ms)
        selfok = []
        for i in range(N):
            a = (1 << N) - 1
            for x in bits(clo[i]):
                a &= compat[x]
            selfok.append(clo[i] & ~a == 0)
    else:
        clo = [1 << i for i in range(N)]
        selfok = [True] * N
    full = (1 << N) - 1
    NODES[0] = 0
    found = []

    def rec(chosen, allowed, excluded):
        NODES[0] += 1
        if NODES[0] > node_cap:
            raise RuntimeError("node cap")
        # valid candidates: closure inside allowed, avoiding excluded, self-consistent
        cand = 0
        rem = allowed & ~chosen & ~excluded
        for i in bits(rem):
            c = clo[i]
            if selfok[i] and (c & ~allowed) == 0 and (c & excluded) == 0:
                cand |= 1 << i
        best = None
        for v in range(T):
            dv = popcount(chosen & contains[v])
            if dv >= need:
                continue
            cap = popcount(cand & contains[v])
            if dv + cap < need:
                return False
            if best is None or cap < best[0]:
                best = (cap, v)
        if best is None:
            found.append(chosen)
            return True
        v = best[1]
        excl = excluded
        for i in bits(cand & contains[v]):
            c = clo[i]
            if c & excl:
                excl |= 1 << i
                continue
            a = allowed
            for x in bits(c & ~chosen):
                a &= compat[x]
            if rec(chosen | c, a, excl):
                return True
            excl |= 1 << i
            # excluding i excludes everything whose closure contains i (handled by cand filter)
        return False

    res = rec(0, full, 0)
    fam = None
    if res:
        fam = [sets[i] for i in bits(found[0])]
    return res, NODES[0], fam


def verify_family(n, k, fam):
    ms = [sum(1 << x for x in s) for s in fam]
    inter = all(a & b for a in ms for b in ms)
    deg = [0] * n
    for s in fam:
        for x in s:
            deg[x] += 1
    return inter, min(deg[:k + 2])


def main():
    cap = int(sys.argv[1]) if len(sys.argv) > 1 else 20000000
    rc = 0
    plan = [((3, 7), "A", True), ((3, 8), "A", False), ((3, 7), "B", True), ((3, 8), "B", False),
            ((4, 10), "B", True), ((4, 11), "B", False)]
    if len(sys.argv) > 2 and sys.argv[2] == "plain4":
        plan.append(((4, 10), "A", True))
    for ((k, n), eng, expect) in plan:
        try:
            res, nodes, fam = search(n, k, eng == "B", cap)
        except RuntimeError:
            print("(k,n)=(%d,%d) engine %s: NODE CAP %d reached (inconclusive)" % (k, n, eng, cap))
            rc = 1
            continue
        msg = "FEASIBLE" if res else "INFEASIBLE"
        extra = ""
        if fam is not None:
            inter, mind = verify_family(n, k, fam)
            extra = " witness |F|=%d intersecting=%s min deg on T=%d (need %d)" % (
                len(fam), inter, mind, comb(n - 2, k - 2) + 1)
            if not (inter and mind > comb(n - 2, k - 2)):
                rc = 1
        ok = (res == expect)
        print("(k,n)=(%d,%d) engine %s: %s nodes=%d expected=%s -> %s%s" % (
            k, n, eng, msg, nodes, "FEASIBLE" if expect else "INFEASIBLE",
            "OK" if ok else "MISMATCH", extra))
        sys.stdout.flush()
        if not ok:
            rc = 1
    print("BRUTE_RESULT:", "ALL_AS_EXPECTED" if rc == 0 else "PROBLEM")
    return rc


if __name__ == "__main__":
    sys.exit(main())
