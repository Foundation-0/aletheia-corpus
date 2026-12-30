"""Find sparse exact Farkas certificates for the Hermitian-rank trichotomy LPs.
Certificate (y, z_1..z_J >= 0, p, q):  for all x in S: y - sum_j z_j K_j(x) + p[x even] + q[x odd] >= 0
and  y(M-1) + sum_j z_j K_j(0) + p*B0 + q*B1 < 0.
Branch R2: p,q >= 0, B0 = 5M/8 - 1 (nonzero even words), B1 = 5M/8 (odd words).  S = [d..n]
Branch R1: p,q free, B0 = M/4 - 1, B1 = 3M/4 (equalities).                   S = [d..n]
Branch R0: p = q = 0, S = even x in [d..n] (odd weights absent).
"""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from xlp import solve, kraw
from fractions import Fraction as F
from math import lcm
q4 = 4
def find(n, k, d, branch, Jmax):
    M = q4**k; K = kraw(q4, n)
    S = list(range(d, n+1)) if branch != 'R0' else [x for x in range(d, n+1) if x % 2 == 0]
    if branch == 'R2': B0, B1 = 5*M//8 - 1, 5*M//8
    elif branch == 'R1': B0, B1 = M//4 - 1, 3*M//4
    else: B0, B1 = 0, 0
    for J in list(range(2, 13)) + [16, 20, 30, n]:
        if J > n: continue
        # variables: y+, y-, z1..zJ, p+, p-, q+, q-   (all >= 0)
        nv = 2 + J + 4
        rows = []
        for x in S:
            a = {0: 1, 1: -1}
            for j in range(1, J+1): a[1+j] = -K[j][x]
            if branch != 'R0':
                if x % 2 == 0: a[2+J] = 1; a[3+J] = -1
                else: a[4+J] = 1; a[5+J] = -1
            rows.append((a, '>=', 0))
        obj = {0: M-1, 1: -(M-1)}
        for j in range(1, J+1): obj[1+j] = K[j][0]
        if branch != 'R0':
            obj[2+J] = B0; obj[3+J] = -B0; obj[4+J] = B1; obj[5+J] = -B1
        rows.append((obj, '<=', -1))
        if branch == 'R2':   # p,q >= 0 : force p-,q- = 0
            rows.append(({3+J: 1}, '=', 0)); rows.append(({5+J: 1}, '=', 0))
        if branch == 'R0':
            for t in range(2+J, 6+J): rows.append(({t: 1}, '=', 0))
        st, sol = solve(nv, rows)
        if st == 'feasible':
            y = sol[0]-sol[1]; z = sol[2:2+J]; p = sol[2+J]-sol[3+J]; qq = sol[4+J]-sol[5+J]
            den = lcm(*[v.denominator for v in [y, p, qq] + z])
            Y, Z, P, Q = int(y*den), [int(v*den) for v in z], int(p*den), int(qq*den)
            # exact recheck
            for x in S:
                col = Y - sum(Z[j-1]*K[j][x] for j in range(1, J+1)) + (P if x % 2 == 0 else Q)*(branch != 'R0')
                if col < 0: raise RuntimeError("bad column")
            objv = Y*(M-1) + sum(Z[j-1]*K[j][0] for j in range(1, J+1)) + (P*B0 + Q*B1)*(branch != 'R0')
            if not objv < 0: raise RuntimeError("bad objective")
            if branch == 'R2' and (P < 0 or Q < 0): raise RuntimeError("sign")
            if any(v < 0 for v in Z): raise RuntimeError("z sign")
            return dict(n=n, k=k, d=d, branch=branch, J=J, y=Y, z=Z, p=P, q=Q, obj=objv, B0=B0, B1=B1)
    return None
out = []
for (n, k, d) in [(116, 7, 83), (98, 16, 61), (116, 7, 82), (98, 16, 60)]:
    for br in ['R2', 'R1', 'R0']:
        c = find(n, k, d, br, n)
        print(n, k, d, br, 'CERT J=%d obj=%d' % (c['J'], c['obj']) if c else 'NO CERT (feasible)', flush=True)
        out.append(c if c else dict(n=n, k=k, d=d, branch=br, cert=None))
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'trichotomy_certs.json'), 'w'), indent=1)
