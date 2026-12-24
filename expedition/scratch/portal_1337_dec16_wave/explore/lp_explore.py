from fractions import Fraction as F
from math import comb
def kraw(n, q, k, i):
    return sum((-1) ** j * (q - 1) ** (k - j) * comb(i, j) * comb(n - i, k - j) for j in range(k + 1))
def simplex_max(c, Arows, b):
    """max c.x s.t. A x <= b, x>=0, b>=0. Bland. returns value, x, y(dual)."""
    m, n = len(Arows), len(c)
    T = [list(map(F, Arows[i])) + [F(int(i == j)) for j in range(m)] + [F(b[i])] for i in range(m)]
    z = [-F(v) for v in c] + [F(0)] * m + [F(0)]
    basis = [n + i for i in range(m)]
    while True:
        e = next((j for j in range(n + m) if z[j] < 0), None)
        if e is None: break
        best = None
        for i in range(m):
            if T[i][e] > 0:
                r = T[i][-1] / T[i][e]
                if best is None or r < best[0] or (r == best[0] and basis[i] < basis[best[1]]): best = (r, i)
        if best is None: raise ValueError("unbounded")
        p = best[1]; pv = T[p][e]; T[p] = [v / pv for v in T[p]]
        for i in range(m):
            if i != p and T[i][e] != 0:
                f = T[i][e]; T[i] = [a - f * bb for a, bb in zip(T[i], T[p])]
        f = z[e]; z = [a - f * bb for a, bb in zip(z, T[p])]
        basis[p] = e
    x = [F(0)] * n
    for i, bv in enumerate(basis):
        if bv < n: x[bv] = T[i][-1]
    y = z[n:n + m]
    return z[-1], x, y
def hyp_avg_half(n, j, i):
    # E over random j-subset J of (1/2)^{|D cap J|}, |D|=i
    return sum(F(comb(i, s) * comb(n - i, j - s), comb(n, j)) * F(1, 2 ** s) for s in range(0, min(i, j) + 1))
T_known = {0: 2, 1: 3, 2: 4, 3: 6}  # T(0) treated as 2 (S<=2 when no free coords)
for n in range(1, 13):
    # variables A_1..A_n ; objective 1 + sum A_i
    rows, rhs = [], []
    for k in range(1, n + 1):
        rows.append([-kraw(n, 3, k, i) for i in range(1, n + 1)]); rhs.append(kraw(n, 3, k, 0))
    rows.append([F(1, 2 ** i) for i in range(1, n + 1)]); rhs.append(1)
    v1, x1, _ = simplex_max([1] * n, rows, rhs)
    rows2, rhs2 = list(rows), list(rhs)
    for j in range(max(0, n - 3), n):
        Tm = T_known[n - j]
        rows2.append([hyp_avg_half(n, j, i) for i in range(1, n + 1)]); rhs2.append(Tm - 1)
    v2, x2, _ = simplex_max([1] * n, rows2, rhs2)
    box = 2 * F(3, 2) ** n
    rbox = min(T_known[n - j] * F(3, 2) ** j for j in range(max(0, n - 3), n + 1) if n - j in T_known and n-j>=1) if n>=1 else None
    print(n, "Delsarte+box", 1 + v1, float(1 + v1), "| +recursive", 1 + v2, float(1 + v2), "| box", float(box), "| rec.box", float(rbox))
print("---- LP / (3/2)^n trend q=3")
for n in (14, 16, 20, 24):
    rows=[[-kraw(n,3,k,i) for i in range(1,n+1)] for k in range(1,n+1)]; rhs=[kraw(n,3,k,0) for k in range(1,n+1)]
    rows.append([F(1,2**i) for i in range(1,n+1)]); rhs.append(1)
    v,_,_=simplex_max([1]*n,rows,rhs); print(n, float(1+v), float((1+v)/F(3,2)**n))
print("---- q-hash: Delsarte H(n,q) + averaged box sum A_i pi^i <= q-2, pi=(q-2)/(q-1)")
for q in (4,5,7):
    pi=F(q-2,q-1)
    for n in range(1,11):
        rows=[[-kraw(n,q,k,i) for i in range(1,n+1)] for k in range(1,n+1)]; rhs=[kraw(n,q,k,0) for k in range(1,n+1)]
        rows.append([pi**i for i in range(1,n+1)]); rhs.append(q-2)
        v,_,_=simplex_max([1]*n,rows,rhs)
        box=(q-1)*F(q,q-1)**n
        print(" q",q,"n",n,"LP",1+v,round(float(1+v),3),"box",round(float(box),3),"LP/(q/(q-1))^n",round(float((1+v)/F(q,q-1)**n),4))
