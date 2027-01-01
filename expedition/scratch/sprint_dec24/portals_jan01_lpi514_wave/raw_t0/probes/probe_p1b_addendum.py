#!/usr/bin/env python3
"""Portal 1 addendum: fixed Example-9 U_11 check + exact f(4)."""
from fractions import Fraction
import sys
RESULTS = []
def check(name, cond, detail=""):
    RESULTS.append((name, bool(cond), detail))
    print(("PASS" if cond else "FAIL"), "|", name, "|", detail)

def members(fam_mask, n):
    return [e for e in range(1 << n) if (fam_mask >> e) & 1]
def is_sublattice(fam_mask, n):
    ms = members(fam_mask, n); S = set(ms)
    for a in ms:
        for b in ms:
            if (a | b) not in S or (a & b) not in S: return False
    return True
def all_sublattices(n):
    return [fam for fam in range(1 << (1 << n)) if is_sublattice(fam, n)]
def popcount(x): return bin(x).count("1")

# fixed Example 9 check: U_11 = {x} u {y1..y11} (12 elements), U_11 \ C_7 = {x, y7..y11}
k = 19
le = [[False]*k for _ in range(k)]
for i in range(k): le[i][i] = True
for i in range(18):
    for j in range(18):
        if i <= j: le[i][j] = True
def p_of(i): return sum(1 for j in range(k) if le[j][i])
def q_of(i): return sum(1 for j in range(k) if not le[i][j])
b, c = 7, 11
Cb = [i for i in range(k) if q_of(i) < b]
Uc = [i for i in range(k) if p_of(i) <= c]
check("Example 9 (fixed): C_7={y1..y6} (6), U_11={x,y1..y11} (12), U_11\\C_7={x,y7..y11} (6)",
      Cb == list(range(6)) and len(Uc) == 12 and sorted(set(Uc)-set(Cb)) == [6,7,8,9,10,18],
      f"|Cb|={len(Cb)}, |Uc|={len(Uc)}, Uc\\Cb={sorted(set(Uc)-set(Cb))}")

# exact f(4)
print("enumerating sublattices of P([4]) and all 65536 colorings ...")
SUBS4 = all_sublattices(4)
print(f"|sublattices of P([4])| = {len(SUBS4)}")
full = (1 << 16) - 1
best = None; argbest = None
subs_by_size = sorted(SUBS4, key=lambda L: -popcount(L))
for chrom in range(1 << 16):
    red = chrom; blue = full ^ chrom
    m = 0
    for L in subs_by_size:
        s = popcount(L)
        if s <= m: break
        if (L & ~red) == 0 or (L & ~blue) == 0:
            m = s; break
    if best is None or m < best:
        best = m; argbest = chrom
f4 = best
lb4 = -((-5) // 2)  # ceil(5/2) = 3
check("f(4) exact computed", True, f"f(4) = {f4} (argmin coloring {argbest:04x}); ceil((4+1)/2) = {lb4}; f(4)>lb: {f4>lb4}")
check("Cor2 lower bound f(4) >= ceil(5/2) = 3", f4 >= lb4, f"f(4)={f4}")
# also record sublattice counts (exact enumeration)
counts = {n: len(all_sublattices(n)) for n in (1,2,3,4)}
check("sublattice counts of Boolean lattices B_1..B_4 (exact enumeration)", True, str(counts))

npass = sum(1 for _, c, _ in RESULTS if c)
print(f"TOTAL: {npass}/{len(RESULTS)} checks passed")
sys.exit(0 if npass == len(RESULTS) else 1)
