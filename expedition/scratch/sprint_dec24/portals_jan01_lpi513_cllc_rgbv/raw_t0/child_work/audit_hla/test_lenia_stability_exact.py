#!/usr/bin/env python3
"""INDEPENDENT exact-rational audit of life/lenia-stability claims.

Re-verifies with my own code (Fraction arithmetic, exact binary64 kernel
values via Fraction(float)):
  1. kernel properties (625 entries, >=0, K[312]==0 self-weight zero, sum<1.00001)
  2. 52 full + 8 partial cell structure and the exact field symmetry
     (all 8 partial cells see identical convolution sums (a,b))
  3. growth-root bracket g(H0) > 0 > g(H1) for
     H = [0.16675287209682110, 0.16675287209682112]
  4. NO rational root lemma: g(x)=0 requires w^4=1/2 with w rational,
     impossible (parity argument) => no rational-valued state with interior
     cells can be an EXACT fixed point; the 'fixed point' is necessarily
     bracketed/approximate (the repo's certificate indeed uses brackets)
  5. headline threshold bracket: min pivot of the 8x8 matrix B(d) is < 0 at
     d=0.00919011758237 and > 0 at d=0.00919011758238 (my own elimination)
  6. contraction factor at d=0.01: 1 - 9.03*0.00081 + 0.02*0.034 == 0.9933657
     exactly, < 0.994, and B(0.01) - 0.00081*I has all pivots > 0
  7. empirical CSV claims (sweep.csv gain crossing 1 between d=0.00919 and
     0.0092; actual_100 at d=0.01 == 0.47650669; repeat.csv decoded bits)
Every check prints PASS/FAIL; exit nonzero on failure. No bare asserts.
"""
import csv, json, sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi513_cllc_rgbv/raw_t0/hla/life/lenia-stability')
FAILS = []

def check(name, ok, detail=''):
    print(('PASS' if ok else 'FAIL'), name, detail)
    if not ok:
        FAILS.append(name)

spec = json.loads((ROOT / 'spec.json').read_text())
K = [F(x) for x in spec['kernel']]          # exact binary64 values
ONES = [tuple(p) for p in spec['ones']]     # 52 full cells (value 1)
PART = [tuple(p) for p in spec['partial']]  # 8 interior cells

def rows(name):
    with (ROOT / name).open(encoding='utf-8', newline='') as s:
        return list(csv.DictReader(s))

# ---- 1. kernel ----
check('1a kernel has 625 entries', len(K) == 625, f'got {len(K)}')
check('1b all kernel entries >= 0', min(K) >= 0)
check('1c self-weight K[312] == 0 exactly', K[312] == 0, f'got {K[312]}')
check('1d sum(kernel) < 1.00001', sum(K) < F('1.00001'), f'exact sum = {float(sum(K)):.17f}')
check('1e max(kernel)*0.99 < 0.0046', max(K) * F('0.99') < F('0.0046'),
      f'max*K = {float(max(K)):.6e}')

# ---- 2. structure + field symmetry ----
check('2a 52 full + 8 partial, disjoint, 60 distinct',
      len(ONES) == 52 and len(PART) == 8 and not (set(ONES) & set(PART))
      and len(set(ONES) | set(PART)) == 60)
check('2b all cell coords within |.|<=5',
      max(max(abs(c) for c in p) for p in ONES + PART) <= 5)

def kvec(dy, dx):
    return K[25 * (12 + dy) + 12 + dx] if max(abs(dy), abs(dx)) <= 12 else F(0)

points = [(y, x) for y in range(-17, 18) for x in range(-17, 18)]
A = {p: sum(kvec(p[0] - q[0], p[1] - q[1]) for q in ONES) for p in points}
V = {p: sum(kvec(p[0] - q[0], p[1] - q[1]) for q in PART) for p in points}
svals = {(A[p], V[p]) for p in PART}
check('2c all 8 partial cells see identical exact convolution sums (a,b)',
      len(svals) == 1, f'distinct (A,V) pairs over partial cells: {len(svals)}')
a, b = next(iter(svals))
print(f'   exact a = {float(a):.12f}, b = {float(b):.12f}')

# ---- 3/4. growth function and root bracket ----
MU = F(3, 20)       # 0.15
SIG = F(21, 500)    # 0.042

def g(x):
    w = 1 - ((x - MU) / SIG) ** 2
    if w < 0:
        w = F(0)
    return 2 * w ** 4 - 1

H0 = F('0.16675287209682110')
H1 = F('0.16675287209682112')
check('3a g(H0) > 0 > g(H1) exactly (root bracketed)',
      g(H0) > 0 > g(H1), f'g(H0)={float(g(H0)):.3e} g(H1)={float(g(H1)):.3e}')

# No-rational-root lemma, verified on the actual rational arguments arising:
# g(x) = 2*w^4 - 1 with w = max(0, 1-((x-mu)/sig)^2) rational for rational x.
# g(x)=0 (with w>0) iff w^4 = 1/2. If w = p/q in lowest terms then 2p^4 = q^4,
# so q even, then p even -- contradiction. Hence g(x) != 0 for every rational x.
def no_rational_root(x):
    w = 1 - ((x - MU) / SIG) ** 2
    if w <= 0:
        return True  # g = -1 there, not zero
    return w ** 4 != F(1, 2)

test_xs = [H0, H1, a, b, F(3, 20), F('0.16675287209682111')]
check('4a g(x) != 0 exactly at all rational test points (no exact dyadic root)',
      all(no_rational_root(x) for x in test_xs),
      '=> no rational-valued state with interior cells is an EXACT fixed point; '
      'the equilibrium is necessarily approximate/bracketed')

# ---- 5. headline threshold bracket via my own exact elimination ----
IDX = {p: i for i, p in enumerate(PART)}

def matrix(d, offset=F(0)):
    return [[(1 - d) * kvec(PART[i][0] - PART[j][0], PART[i][1] - PART[j][1])
             + d * (1 if i == j else 0) - offset * (1 if i == j else 0)
             for j in range(8)] for i in range(8)]

def pivots(M):
    """My own Gaussian elimination (no pivoting), yielding diagonal pivots."""
    M = [row[:] for row in M]
    n = len(M)
    out = []
    for i in range(n):
        u = M[i][i]
        out.append(u)
        if u == 0:
            continue
        for j in range(i + 1, n):
            if M[j][i] == 0:
                continue
            factor = M[j][i] / u
            for l in range(i, n):
                M[j][l] -= M[i][l] * factor
    return out

lo = F('0.00919011758237')
hi = F('0.00919011758238')
plo = pivots(matrix(lo))
phi = pivots(matrix(hi))
check('5a min pivot at d=0.00919011758237 is < 0', min(plo) < 0,
      f'min pivot = {float(min(plo)):.6e}')
check('5b min pivot at d=0.00919011758238 is > 0', min(phi) > 0,
      f'min pivot = {float(min(phi)):.6e}')
check('5c => stability threshold bracketed in [0.00919011758237, 0.00919011758238]',
      min(plo) < 0 < min(phi))
# symmetry of B
M = matrix(F('0.01'))
check('5d B(d) symmetric exactly',
      all(M[i][j] == M[j][i] for i in range(8) for j in range(8)))

# ---- 6. contraction factor at d = 0.01 ----
d01 = F('0.01')
factor = 1 - F('9.03') * F('0.00081') + F('0.02') * F('0.034')
check('6a factor == 0.9933657 exactly', factor == F('0.9933657'),
      f'exact factor = {factor} = {float(factor)}')
check('6b factor < 0.994 (claimed certified bound)', factor < F('0.994'))
pdiv = pivots(matrix(d01, F('0.00081')))
check('6c B(0.01) - 0.00081*I positive definite (all 8 pivots > 0)',
      min(pdiv) > 0, f'min pivot = {float(min(pdiv)):.6e}')
check('6d d + (1-d)*b < 0.034 at d=0.01', d01 + (1 - d01) * b < F('0.034'),
      f'exact value = {float(d01 + (1 - d01) * b):.6f}')
# bracket sanity used by the certificate: 0 < h-(1-d)*a < d+(1-d)*b
ok_bracket = all(0 < h - (1 - dd) * a < dd + (1 - dd) * b
                 for h in (H0, H1) for dd in (F(0), F('0.01039')))
check('6e 0 < h-(1-d)*a < d+(1-d)*b for h in H, d in {0, 0.01039}', ok_bracket)

# ---- 7. empirical CSV claims ----
s = {F(r['d']): F(r['actual_100']) for r in rows('sweep.csv')}
check('7a sweep.csv: actual_100 > 1 at d=0.00919 and < 1 at d=0.0092',
      s[F('0.00919')] > 1 > s[F('0.0092')],
      f"got {float(s[F('0.00919')]):.6f} and {float(s[F('0.0092')]):.6f}")
check('7b sweep.csv: actual_100 at d=0.01 == 0.47650669 (1e-6)',
      abs(s[F('0.01')] - F('0.47650669')) < F(1, 10**6),
      f"got {float(s[F('0.01')]):.8f}")
rep = rows('repeat.csv')
ok_bits = all(int(r['bits'][int(r['round']) - 1]) == int(r['decoded']) for r in rep)
check('7c repeat.csv: decoded bit matches stored bit string at every round',
      ok_bits and len(rep) == 9, f'rows={len(rep)}')

print()
if FAILS:
    print(f'RESULT: FAIL ({len(FAILS)} failed: {FAILS})')
    sys.exit(1)
print('RESULT: ALL CHECKS PASS (exact rational arithmetic, independent implementation)')
sys.exit(0)
