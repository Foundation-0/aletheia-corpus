import sys, json, time
sys.path.insert(0, '.')
from o2lib import *
from fastsnf import snf_invariants
from collections import Counter, defaultdict

NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 8
I24 = [[1 if i == j else 0 for j in range(24)] for i in range(24)]
def is_zero(M): return all(v == 0 for r in M for v in r)
def polyval(S, coeffs):  # coeffs low->high, monic implied by caller
    acc = [[0]*24 for _ in range(24)]; P = I24
    for c in coeffs:
        acc = mat_add_int(acc, P, c); P = mat_mul_int(P, S)
    return acc
MINPOLY = {  # (order, sign) -> coeffs low->high of monic minimal polynomial
    (3, 1): [0, 3, 1], (3, -1): [0, 3, 1],
    (4, 1): [0, 4, 1], (4, -1): [2, 1],
    (6, 1): [0, 3, 1], (6, -1): [4, 5, 1],
    (8, 1): [0, 8, 6, 1], (8, -1): [2, 4, 1],
}
def xpow_mod(n, mp):
    # x^n mod monic mp (low->high), returns coeff list of length deg
    k = len(mp) - 1
    r = [0]*k; r[0] = 1
    for _ in range(n):
        # multiply by x
        top = r[-1]; r = [0] + r[:-1]
        for j in range(k): r[j] -= top * mp[j]
    return r
def cop6(x):
    while x % 2 == 0: x //= 2
    while x % 3 == 0: x //= 3
    return x
# conjugacy classes
def conj(g, h): return MUL[MUL[h][g]][inv(h)]
classes = []
seen = set()
for g in range(N):
    if g in seen: continue
    cl = sorted({conj(g, h) for h in range(N)}); seen |= set(cl); classes.append(cl)
want = int(sys.argv[1])
reps = [cl[0] for cl in classes if order(cl[0]) == want]
nonid = [i for i in range(N) if i != IDX[E]]
out = {}
for b in reps:
    S = sym_lap(b)
    res = {}
    for sign in (1, -1):
        Ss = restrict(S, sign)
        mp = MINPOLY[(want, sign)]
        require(is_zero(polyval(Ss, mp)), f"minpoly fails ord{want} sign{sign}")
        k = len(mp) - 1
        Spows = [I24]
        for _ in range(k - 1): Spows.append(mat_mul_int(Spows[-1], Ss))
        Dsec = {a: restrict(diffm(a), sign) for a in nonid}
        SjDa = {a: [mat_mul_int(Sp, Dsec[a]) for Sp in Spows] for a in nonid}
        coeffs = {n: xpow_mod(n, mp) for n in range(1, NMAX + 1)}
        sig_count = Counter(); sig_example = {}
        t = time.time()
        for a in nonid:
            for c in nonid:
                X = [mat_mul_int(Dsec[c], SjDa[a][j]) for j in range(k)]
                sig = []
                for n in range(1, NMAX + 1):
                    M = [[sum(coeffs[n][j] * X[j][r][q] for j in range(k)) for q in range(24)] for r in range(24)]
                    d = snf_invariants(M)
                    sig.append(tuple(sorted(y for y in (cop6(x) for x in d) if y > 1)))
                sig = tuple(sig)
                sig_count[sig] += 1
                sig_example.setdefault(sig, (a, c))
        res[sign] = [(cnt, sig_example[s], [list(x) for x in s]) for s, cnt in sig_count.most_common()]
        print(f"b={b} ord={want} sign={sign} distinct={len(sig_count)} time={time.time()-t:.1f}", flush=True)
    out[b] = res
json.dump({str(k): v for k, v in out.items()}, open(f'explore_ord{want}.json', 'w'))
