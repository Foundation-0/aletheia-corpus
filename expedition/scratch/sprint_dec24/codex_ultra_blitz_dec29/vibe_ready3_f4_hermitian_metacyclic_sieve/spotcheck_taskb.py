#!/usr/bin/env python3
"""Independent spot-check of metacyclic_sub200_shortlist.json entries.

Rebuilds each shortlisted group from its presentation parameters, rebuilds
L_A / L_B from the raw element encodings, and recomputes from scratch:
  - group axioms + non-abelianness
  - CSS multiset condition (both orientations)
  - rank r = rank_F2([L_A | L_B]) and k = 2|G| - 2r (orientation 1)
  - 4-cycle counts of H_X and H_Z
Stdlib only, exact integers, no floats, no bare asserts.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"SPOTCHECK_FAILURE: {msg}")


def build_metacyclic(b, m, u):
    """C_b ⋊_u C_m: elements (i,j), (i,j)*(i',j') = (i + u^j i' mod b, j+j' mod m)."""
    require(pow(u, m, b) == 1 % b or pow(u, m, b) == 1, "u^m != 1 mod b")
    elems = [(i, j) for i in range(b) for j in range(m)]

    def mul(p, q):
        i, j = p
        i2, j2 = q
        return ((i + pow(u, j, b) * i2) % b, (j + j2) % m)

    ident = (0, 0)

    def inv(p):
        i, j = p
        # solve (i,j)*(x,y) = (0,0): y = -j, x = -u^{-j} i... brute force (small groups)
        for q in elems:
            if mul(p, q) == ident:
                return q
        raise RuntimeError("no inverse")

    return elems, mul, inv, ident


def rank_f2(rows):
    """rows: list of ints (bitmasks). Returns rank over F2."""
    piv = {}
    r = 0
    for v in rows:
        x = v
        while x:
            b = x & -x
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                r += 1
                break
    return r


def spot_check(entry):
    pres = entry["presentation"]
    # parse "<x,y | x^b=1, y^m=1, y x y^-1 = x^u>"
    import re
    mm = re.match(r"<x,y \| x\^(\d+)=1, y\^(\d+)=1, y x y\^-1 = x\^(\d+)>", pres)
    require(mm is not None, f"unparseable presentation {pres}")
    b, m, u = int(mm.group(1)), int(mm.group(2)), int(mm.group(3))
    require(b * m == entry["order"], "order mismatch")
    elems, mul, inv, ident = build_metacyclic(b, m, u)
    require(len(elems) == entry["order"], "element count mismatch")
    # axioms
    for p in elems:
        require(mul(p, ident) == p and mul(ident, p) == p, "identity fail")
        require(mul(p, inv(p)) == ident, "inverse fail")
    import itertools
    for p, q, r in itertools.product(elems, repeat=3):
        require(mul(mul(p, q), r) == mul(p, mul(q, r)), "associativity fail")
    nonab = any(mul(p, q) != mul(q, p) for p in elems for q in elems)
    require(nonab, "group is abelian!")
    idx = {e: i for i, e in enumerate(elems)}
    N = len(elems)

    def L(S):
        rows = []
        for x in elems:
            mask = 0
            for y in elems:
                cnt = 0
                for s in S:
                    if mul(s, y) == x:
                        cnt += 1
                if cnt % 2 == 1:
                    mask |= 1 << idx[y]
            rows.append(mask)
        return rows

    A = [tuple(e) for e in entry["A_elements"]]
    B = [tuple(e) for e in entry["B_elements"]]
    require(all(a in idx for a in A) and all(b in idx for b in B), "A/B elements not in group")
    require(len(A) + len(B) == entry["w"], "w mismatch")
    require(len(A) + len(B) <= 6, "w > 6")
    LA, LB = L(A), L(B)
    Ainv = [inv(a) for a in A]
    Binv = [inv(b) for b in B]
    LAinv, LBinv = L(Ainv), L(Binv)
    # CSS condition orientation 1: multiset A*B == B*A mod 2
    def multiset_parity(P, Q):
        cnt = {}
        for p in P:
            for q in Q:
                g = mul(p, q)
                cnt[g] = cnt.get(g, 0) + 1
        return {g: c % 2 for g, c in cnt.items() if c % 2 == 1}
    css1 = multiset_parity(A, B) == multiset_parity(B, A)
    css2 = multiset_parity(A, Binv) == multiset_parity(B, Ainv)
    require(css1 or css2, "no CSS orientation holds")
    # rank and k (orientation 1: H_Z = [L_{B^-1} | L_{A^-1}], rank(H_Z)=rank(H_X))
    hx = [LA[i] | (LB[i] << N) for i in range(N)]
    r = rank_f2(hx)
    k = 2 * N - 2 * r
    require(r == entry["rank_r"], f"rank mismatch: {r} vs {entry['rank_r']}")
    require(k == entry["k_exact"], f"k mismatch: {k} vs {entry['k_exact']}")
    require(k >= 12, "k < 12")
    require(2 * N == entry["n_qubits"], "n_qubits mismatch")
    # 4-cycle counts: rows of H_X = [LA|LB]; row x support = {a^-1 x} ∪ {b^-1 x}
    def four_cycles(M1, M2):
        # rows given as lists of column-bitmasks over 2N columns
        tot = 0
        for i in range(N):
            for j in range(i + 1, N):
                shared = bin(M1[i] & M1[j]).count("1") + bin(M2[i] & M2[j]).count("1")
                # careful: blocks are separate column ranges; count per block
                tot += shared * (shared - 1) // 2
        return tot
    # build full-row masks for H_X and H_Z (orientation 1)
    HX = [LA[i] | (LB[i] << N) for i in range(N)]
    HZ = [LBinv[i] | (LAinv[i] << N) for i in range(N)]

    def fc(rows):
        tot = 0
        for i in range(N):
            for j in range(i + 1, N):
                s = bin(rows[i] & rows[j]).count("1")
                tot += s * (s - 1) // 2
        return tot
    fcX, fcZ = fc(HX), fc(HZ)
    require(fcX == entry["four_cycles_X"], f"fcX mismatch {fcX} vs {entry['four_cycles_X']}")
    require(fcZ == entry["four_cycles_Z"], f"fcZ mismatch {fcZ} vs {entry['four_cycles_Z']}")
    return {"group": entry["group"], "order": N, "css1": css1, "css2": css2,
            "r": r, "k": k, "w": entry["w"], "fcX": fcX, "fcZ": fcZ, "OK": True}


def main():
    with open(os.path.join(HERE, "metacyclic_sub200_shortlist.json")) as f:
        d = json.load(f)
    results = []
    for e in d["shortlist"]:
        if "C_" in e["group"] and "⋊" in e["group"]:
            results.append(spot_check(e))
        else:
            results.append({"group": e["group"], "SKIPPED": "non-metacyclic encoding (manual check needed)"})
    ok = [r for r in results if r.get("OK")]
    print(json.dumps({"checked": len(ok), "skipped": len(results) - len(ok),
                      "all_ok": len(ok) == len([r for r in results if "SKIPPED" not in r]),
                      "results": results}, indent=1, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
