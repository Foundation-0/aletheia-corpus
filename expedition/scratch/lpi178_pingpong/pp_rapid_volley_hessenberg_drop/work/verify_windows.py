"""Exact, independent finite checks for the packing, lattice and trace proofs."""
import ast
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import gcd
from pathlib import Path

def check(ok, reason):
    if not ok:
        raise ArithmeticError(str(reason))

def norm(x, n):
    return min(x % n, (-x) % n)

def minor(A, i, j):
    return [row[:j] + row[j+1:] for row in A[:i] + A[i+1:]]

def det(A):
    if not A:
        return 1
    return sum((-1)**j * v * det(minor(A, 0, j))
               for j, v in enumerate(A[0]) if v)

def dot(a, b):
    return sum(u*v for u, v in zip(a, b, strict=True))

def lattice(R, m):
    d, q, n = R+1, m**R, m**(R+1)+1
    N = n**R
    ids = range(d)
    M = [[(-1)**(i-j) * m**(R-i+j) if j <= i else int(j == i+1)
          for j in ids] for i in ids]
    D = det(M)
    check(D == N and q**d <= N < q**(d+1), ("volume", R, m))
    for i in ids:
        check(det([r[:i+1] for r in M[:i+1]]) == m**(R-i)*n**i, "block")
        if i:
            check([M[i-1][j]+m*M[i][j] for j in ids] ==
                  [n*(i==j) + m*(j==i+1) for j in ids], "row reduction")
        for j in range(R):
            check(m*M[i][j]+M[i][j+1] == m*(i+1==j)+n*(i==j), "columns")
    cols = [[(-1)**(i+j)*det(minor(M, j, i)) for i in ids] for j in ids]
    for j, col in enumerate(cols):
        check(all(dot(row, col) == D*(i==j) for i, row in enumerate(M)), "adj")
        check((q-1)*sum(map(abs, col)) < 2*D, "coefficient certificate")
    check(cols[0][0] == m*n**(R-1), "cofactor 00")
    g = [(-1)**R * u for u in cols[R]]
    check(g == [1]+[(-1)**j * m**(d-j)*n**(j-1) for j in range(1,d)], "map")
    check([N//gcd(x,N) for x in g] == [N]+[n**k for k in range(R,0,-1)], "axes")
    check(Q(n*cols[R][0], D) == Q((-1)**R, n**(R-1)), "exponent")
    check(max(map(abs,M[0])) == q, "attainment")
    columns = list(zip(*M))
    for c in product((-1,0,1), repeat=d):
        if any(c):
            check(any(abs(dot(c,col)) >= q for col in columns), ("minimum",R,m,c))

def packing(R,m):
    q = m**R
    n, p = m*q+1, m**(R-1)
    cap = 1
    for k in range(1, R+2):
        cap = (n*cap)//q
        check(cap == (m**k if k <= R else n), ("slice",R,m,k))
    check(n*p-q*q == p and p*m == q and 2*q < n, "deficit")
    powers = [m**r for r in range(R+1)]
    check(all(any(norm(scale*x,n) == 1 for x in powers) for scale in powers), "orbit")
    if R == 1:
        check(min(max(norm(t,n),norm(t*m,n)) for t in range(1,n)) == m, "rank one")
    else:
        J = q-m+1
        v = [norm(x*J,n) for x in powers]
        check(max(v) == J < q, ("forced multiple", R, m, v))
        check(v == [J]+[m**k*(m*m-m+1) for k in range(R-1)]+[q-p+1], "residues")

def pair_sweep(R,m):
    q = m**R
    p, n = q//m, m*q+1
    tested = passed = 0
    for a in range(1,n):
        if gcd(a,n) != 1:
            continue
        tested += 1
        S = [int((a*x)%n < q) for x in range(n)]
        data = S+S[:q]
        counts = [sum(S[:q])]
        for y in range(n-1):
            counts.append(counts[-1]+data[y+q]-data[y])
        check(sum(counts) == q*q and sum(S)==q, "window mass")
        lost = [y for y in range(n) if S[y] and not data[y+q]]
        check(len(lost) == min(q,norm(q*a,n)), "overlap")
        if max(counts) <= p:
            passed += 1
            check(all(counts[(x+1)%n]<p for x in lost), "distinct deficits")
            check(len(lost)<=p and norm(a,n)<=q, ("ratio",R,m,a))
    return tested, passed

def brute(n,d):
    best = 0
    for c in combinations_with_replacement(range(n//2+1),d):
        if gcd(n,*c) != 1:
            continue
        value = min(max(norm(j*x,n) for x in c) for j in range(1,n//2+1))
        best = max(best,value)
    return best

def controls():
    H = [[1,1,9],[0,2,158],[0,0,392]]
    check(det(H)==28**2 and gcd(*(det(minor(H,i,j)) for i,j in product(range(3),repeat=2)))==2,
          "rigidity control")
    minima = [min(norm(79*y-70*x,392) for y in range(-8,9)
                  if (x or y) and (y-x)%2==0) for x in range(9)]
    check(minima == [76,9,12,21,30,37,28,19,10], "counterexample minimum")
    triples = [(x,y) for x,y in combinations_with_replacement(range(15),2)
               if min(max(j,norm(x*j,28),norm(y*j,28)) for j in range(1,15))>=8]
    check(triples == [(3,10),(6,9)], "congruence control")
    for (n,d), expected in [((9,3),3),((28,3),8),((65,3),14),((17,4),7)]:
        check(brute(n,d)==expected, ("direct search",n,d))

def trace_checks():
    def mul(A,B):
        return [[dot(row,col) for col in zip(*B)] for row in A]
    def H(s):
        return [[1,0],[s,1]]
    A,B,C = [[1,1],[0,1]],[[-2,1],[-1,0]],[[-1,2],[0,-1]]
    check(all(det(D)==1 for D in (A,B,C)), "unimodular")
    for i in range(201):
        s = Q(i,100)
        t,x = s/2,s-1
        M = H(s)
        for D in (A,H(-s),B,H(s),C):
            M = mul(M,D)
        T = M[0][0]+M[1][1]
        check(T == 1-5*s+6*s*s-2*s**3 == x*(1-2*x*x), "trace")
        check(T == (1-t)**3-7*t*(1-t)**2+7*t*t*(1-t)-t**3 and abs(T)<=1, "Bernstein")
        for e in [-1,1]:
            P,der,L,K = 2-e*T,e*(6*x*x-1),e*x-3,-53*e
            check(3*P == x*der-2*L and der == (6*x+18*e)*L-K, "Sturm division")
            if abs(x)==1:
                check(sum(a*b<0 for a,b in [(P,der),(der,L),(L,K)]) ==
                      (1 if e==1 else 2), "variations")
    check(abs(Q(7,3))>2, "coefficient failure")

def main():
    for node in ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8"))):
        check(not isinstance(node,ast.Assert), "bare assertion")
        if isinstance(node,ast.Constant):
            check(not isinstance(node.value,float), "literal")
        if isinstance(node,ast.Call) and isinstance(node.func,ast.Name):
            check(node.func.id != "float", "conversion")
    for R,m in product(range(1,6),range(2,26)):
        lattice(R,m)
        packing(R,m)
    print("PASS lattice and packing identities 120 pairs, including 96 drop cases")
    rows = [pair_sweep(R,m) for R in range(1,6) for m in range(2,26)
            if m**(R+1)+1 <= 1100]
    print("PASS windows",len(rows),"moduli with multiplicity, units",sum(x for x,y in rows),
          "meeting cap",sum(y for x,y in rows))
    controls()
    print("PASS 4 unrestricted small searches up to signs and order, 2 counterexamples")
    trace_checks()
    print("PASS trace, Bernstein and both Sturm chains")

if __name__ == "__main__":
    main()
