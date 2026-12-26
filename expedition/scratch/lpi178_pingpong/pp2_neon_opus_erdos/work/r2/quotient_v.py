"""Quotient relaxation for the generalised 2-layer colouring C_{m,s1,v}: E00 x+x', E11 y+y'+s1, E01 x+v*y (v unit),
inf: 2x, 2y+s1.  Reports, for each (q, s1, v, d), the number of feasible residue-count patterns (0 = analytic kill)."""
import sys
from math import gcd
def comps(n, k):
    if k == 1:
        yield (n,); return
    for i in range(n + 1):
        for rest in comps(n - i, k - 1):
            yield (i,) + rest
def nfeas(q, m, s1, v, d, stop_at=1):
    cnt_sol = 0
    for eps in (0, 1):
        s = q - eps
        for a in range(s + 1):
            b = s - a
            for al in comps(a, d):
                base = [0] * d
                for j in range(d):
                    base[(2 * j) % d] += al[j] * (al[j] - 1) // 2 + eps * al[j]
                    for jj in range(j + 1, d):
                        base[(j + jj) % d] += al[j] * al[jj]
                if max(base) > m // d: continue
                for be in comps(b, d):
                    cnt = base[:]
                    for j in range(d):
                        cnt[(2 * j + s1) % d] += be[j] * (be[j] - 1) // 2 + eps * be[j]
                        for jj in range(j + 1, d):
                            cnt[(j + jj + s1) % d] += be[j] * be[jj]
                    for j in range(d):
                        if al[j]:
                            for jj in range(d):
                                cnt[(j + v * jj) % d] += al[j] * be[jj]
                    if all(c == m // d for c in cnt):
                        cnt_sol += 1
                        if cnt_sol >= stop_at: return cnt_sol
    return cnt_sol
for q in (8, 9):
    m = q * (q - 1) // 2
    for d in [x for x in range(2, 10) if m % x == 0]:
        res = {}
        for s1 in range(1, d, 2) if d % 2 == 0 else range(d):
            for v in range(1, d):
                if gcd(v, d) != 1: continue
                res[(s1, v)] = nfeas(q, m, s1, v, d)
        print(f"q={q} d={d}: (s1 mod d, v mod d) -> feasible?", {k: (r > 0) for k, r in res.items()})
