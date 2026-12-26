"""Round 2 (Opus): exhaustively enumerate rainbow K_q in C_{m,s1} (q=4,5 where they exist) and check, in exact
integers, the physical-space identity behind (star):
   (f*f)(c) + 2(f*g)(c) + (g*g)(c-s1) = 2 + sigma*D(c)   for all c in Z_m,
plus the antipodal bound sum D^2 <= s + 4(1-eps), D in {0,1} when eps=1, and record A cap B != {} cases."""
import sys
from itertools import combinations
FAIL = []

def colour(m, s1, u, v):
    if u == 2 * m or v == 2 * m:
        w = v if u == 2 * m else u
        return (2 * w) % m if w < m else (2 * (w - m) + s1) % m
    if u < m and v < m: return (u + v) % m
    if u >= m and v >= m: return (u + v - 2 * m + s1) % m
    return (u + v) % m

def run(q, s1):
    m = q * (q - 1) // 2
    N = 2 * m + 1
    stats = {"rainbow": 0, "AcapB": 0, "a<=1": 0, "eps1": 0}
    for S in combinations(range(N), q):
        cols = [colour(m, s1, u, v) for u, v in combinations(S, 2)]
        if len(set(cols)) != len(cols):
            continue
        stats["rainbow"] += 1
        A = [x for x in S if x < m]; B = [x - m for x in S if m <= x < 2 * m]; eps = 1 if 2 * m in S else 0
        sgn = 1 - 2 * eps; s = len(A) + len(B)
        if set(A) & set(B): stats["AcapB"] += 1
        if len(A) <= 1: stats["a<=1"] += 1
        stats["eps1"] += eps
        ff = [0] * m; fg = [0] * m; gg = [0] * m; D = [0] * m
        for x in A:
            for x2 in A: ff[(x + x2) % m] += 1
            for y in B: fg[(x + y) % m] += 1
            D[(2 * x) % m] += 1
        for y in B:
            for y2 in B: gg[(y + y2) % m] += 1
            D[(2 * y + s1) % m] += 1
        for c in range(m):
            if ff[c] + 2 * fg[c] + gg[(c - s1) % m] != 2 + sgn * D[c]:
                FAIL.append(("identity", q, s1, S, c))
        if sum(d * d for d in D) > s + 4 * (1 - eps): FAIL.append(("antipodal", q, s1, S))
        if eps == 1 and max(D) > 1: FAIL.append(("D01", q, s1, S))
    return stats

for q in (4, 5):
    m = q * (q - 1) // 2
    for s1 in range(1, m, 2):
        print(f"q={q} m={m} s1={s1}:", run(q, s1))
print("FAILURES:", FAIL[:5] if FAIL else "none")
sys.exit(1 if FAIL else 0)
