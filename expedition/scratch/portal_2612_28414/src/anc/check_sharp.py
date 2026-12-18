"""Finite ancillary checks for the lower-bound constructions (Appendix C). Uses exact rational arithmetic."""
from fractions import Fraction as F
from math import gcd
if not __debug__: raise RuntimeError("Enable assertions (do not run with -O).")

def in_U(k, x, n):
    # x/n in U_k iff some integer j has k x < j n < (k+1) x
    j = (k*x)//n + 1
    return j*n < (k+1)*x
def avoids(T,b):
    bits = 1
    for t in T: bits |= bits << t
    return (bits >> b) & 1 == 0
pc=0
# m = p - 1 and E is the index set of Table C.1 (Appendix C, Case 1).
for p in [2,3,5,7,11,13]:
    m=p-1
    for A in range(1,p):
        E=()
        if A>2:
            if p==5: E=(2,)
            if p==7: E=(1,2)
            if p==11: E=range(1,min(A,4)) if A<=6 else (1,2,5,6)
            if p==13: E=range(1,min(A,5)) if A<=8 else (1,2,6,7,8)
        assert all(0<j<A for j in E) and avoids(E,m)
        assert A-F(A*(A-1),2*p)-len(E)<2
        pc+=1
print('prime endpoint cases',pc)
for t in (F(37,84),):
    assert sum(max(t-F(j,12),0) for j in range(13))/13==F(3,28)<t/4
# Case 2, strict comparison P_k > S_k on (0,1): at the right endpoints j/k,
# S_k(j/k) = P_{k+1}(j/k) < P_k(j/k), and P_k(1) = S_k(1) = 1/2.
def P(m, t):
    return sum(max(F(0), t-F(i, m-1)) for i in range(m))/m
def S(k, t):
    return sum(max(F(0), min(t, F(j, k))-F(j, k+1)) for j in range(1, k+1))
for k in (5, 7, 10):
    for j in range(1, k):
        t = F(j, k)
        assert S(k, t) == F(j*(j+1), 2*k*(k+1)) == P(k+1, t) < P(k, t)
        # regression: the kink j/k lies strictly between consecutive breakpoints of P_k
        assert F(j-1, k-1) < t < F(j, k-1) and 0 < F(j, k) < 1
    assert P(k, F(1)) == S(k, F(1)) == F(1, 2)
print('strict comparison P_k > S_k at right endpoints: passed')
# Restored right endpoints: index sums 3, 6, 6 < k; q <= h+2 where used.
for k, h in ((5, 2), (7, 3), (10, 3)):
    assert sum(range(1, h+1)) < k and avoids(range(1, h+1), k)
# k = 10, c > 1/2: d in [2/7, 1/3], c in [2/3, 5/7], q = ceil(11c)-1 = 7 (the band count N of Appendix C).
for c in (F(2, 3), F(5, 7)):
    assert -((-11*c.numerator)//c.denominator)-1 == 7
assert avoids((1, 2), 11)
# 11 does not divide n: the seven fractional parts {jn/11} save at least 28/11.
for res in range(1, 11):
    save = sum(F((j*res) % 11, 11) for j in range(1, 8))
    assert save >= F(28, 11)
    assert 7-3-save <= F(16, 11) < 2
print('k = 10 rounding: all residues of n mod 11 passed')
# Regression test of the interval-staircase construction of Case 2 on finite n.
ic=0
for k,h in [(5,2),(7,3),(10,3)]:
    for n in range(k,241,k):
        for M in range(1,2*n):
            c=F(M,2*n)
            d=min(c,1-c)
            if d<=F(1,4): continue
            if k==10 and not (F(2,7)<=d<=F(1,3)): continue
            if k in (5,7) and d>F(1,2): continue
            q=-((-(k+1)*c.numerator)//c.denominator)-1
            right=list(range(1,min(q-1,h)+1))
            left=[1,2] if (k==10 and c>F(1,2) and n%11==0) else []
            band={x for x in range(1,M//2+1) if in_U(k,x,n)}
            ends={n*j//k for j in right}|{n*j//(k+1) for j in left}
            assert all((n*j)%k==0 and F(j,k)<c for j in right)
            assert all((n*j)%(k+1)==0 and F(j,k+1)<c for j in left)
            A=band|ends
            assert len(A)==len(band)+len(ends) and all(1<=x<=M//2 for x in A) and avoids(A,n)
            u=S(k,d)+max(0,c-F(1,2))
            assert n*u-len(A)<=2
            ic+=1
print('interval configurations', ic)
