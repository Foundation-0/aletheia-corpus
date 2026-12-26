"""Quotient (residue-class counting) relaxation for rainbow K_q in C_{m,s1}: for d | m, count vectors
alpha_j = |A cap (j+dZ)|, beta_j = |B cap (j+dZ)| must put exactly m/d edge colours in each class mod d."""
import sys
from itertools import product

def comps(n, k):
    if k == 1:
        yield (n,); return
    for i in range(n + 1):
        for rest in comps(n - i, k - 1):
            yield (i,) + rest

def feasible(q, m, s1, d):
    sols = []
    for eps in (0, 1):
        s = q - eps
        for a in range(s + 1):
            b = s - a
            for al in comps(a, d):
                # E00 + Einf(A) contributions
                base = [0] * d
                for j in range(d):
                    base[(2 * j) % d] += al[j] * (al[j] - 1) // 2 + eps * al[j]
                    for jj in range(j + 1, d):
                        base[(j + jj) % d] += al[j] * al[jj]
                if max(base) > m // d:
                    continue
                for be in comps(b, d):
                    cnt = base[:]
                    for j in range(d):
                        cnt[(2 * j + s1) % d] += be[j] * (be[j] - 1) // 2 + eps * be[j]
                        for jj in range(j + 1, d):
                            cnt[(j + jj + s1) % d] += be[j] * be[jj]
                        for jj in range(d):
                            cnt[(j + jj) % d] += al[j] * be[jj]
                    if all(c == m // d for c in cnt):
                        sols.append((eps, al, be))
    return sols

if __name__ == "__main__":
    for (q, s1) in ((8, 7), (8, 1), (9, 9), (9, 1)):
        m = q * (q - 1) // 2
        for d in sorted(x for x in range(2, m + 1) if m % x == 0 and x <= 9):
            sols = feasible(q, m, s1, d)
            print(f"q={q} m={m} s1={s1} d={d}: {len(sols)} feasible count patterns")
