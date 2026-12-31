"""Exact checks for the additions of Sections 11 and 15 that need no search:
the constants of Proposition (flag product bound), Corollary (five speeds, 7,290), Corollary (seven speeds, 5,145,525),
the seven- and eight-speed gaps, the value 9/65, the values of U_i u {8}, and the envelope inequality for the
three seven-speed bases on [0,1/2]."""
from fractions import Fraction as F
from math import factorial, isqrt
def ml(V):
    best=F(0)
    for i,u in enumerate(V):
        for w in V[i:]:
            s=u+w
            for m in range(1,s//2+1):
                d=min(min((v*m)%s, s-(v*m)%s) for v in V)
                if F(d,s)>best: best=F(d,s)
    return best
def flag_diffs(n,first):
    B=[F(0)]+[first]+[2*(F(1,n-j+1)-F(1,n)) for j in range(2,n)]
    return [B[j]-B[j-1] for j in range(1,n)]
def prod(L):
    p=F(1)
    for x in L: p*=x
    return p
# general constant n!(n-1)!/2^n
for n in range(4,9):
    mu=F(0)  # symbolic check of the product formula with 1/n - mu replaced by a parameter eps
    eps=F(1,1000)
    d=[2*eps]+[F(2,(n-j+1)*(n-j+2)) for j in range(2,n)]
    assert prod(d)==2**n*eps/(factorial(n)*factorial(n-1)), n
    print("n=%d constant n!(n-1)!/2^n = %s"%(n, F(factorial(n)*factorial(n-1),2**n)))
d5=flag_diffs(5,2*(F(2,9)-F(1,5))); print("five speeds:",d5,"1/prod =",1/prod(d5)); assert 1/prod(d5)==7290
d7=flag_diffs(7,2*(F(5,33)-F(1,7))); print("seven speeds:",d7,"1/prod =",1/prod(d7)); assert 1/prod(d7)==5145525
print("sqrt(2)*5145525 floor:", isqrt(2*5145525**2))
# seven-speed gap Q = 1,900,000
Q=1900000; Delta=F(1,8*Q)
L=[F(53,1000)]*3+[F(1,11),F(1,6),F(1,3)]
assert F(53,1000) < 2*(F(5,33)-F(1,8)-Delta)
pre=[sum(L[:j]) for j in range(1,7)]
need=[None,None,None,2*(F(1,4)-F(1,8))-2*Delta,2*(F(1,3)-F(1,8))-2*Delta,2*(F(1,2)-F(1,8))-2*Delta]
for j in (3,4,5): assert pre[j] <= need[j], j
vb=1/prod(L); print("seven-speed gap: |v| <=",vb,"=",float(vb),"; sqrt(2)|v| < Q:", 2*vb*vb < Q*Q)
# eight speeds
a=F(1,4*Q); L8=[a,F(1,28)-a,F(1,21),F(1,15),F(1,10),F(1,6),F(1,3)]
B8=[2*a]+[2*(F(1,9-j)-F(1,8)) for j in range(2,8)]
assert all(sum(L8[:j])<=B8[j-1]+(a if j==1 else 0) for j in range(1,8))
r8=1/prod(L8); print("eight speeds: 1/prod =",r8,"=",float(r8), "< 12,065,804,452,964:", r8<12065804452964)
# 9/65
V=[2,7,9,11,13,20,54]; x=ml(V); t=F(11,65)
print("ML",V,"=",x,"; distances at 11/65 (units 1/65):",[min((v*11)%65,65-(v*11)%65) for v in V])
assert x==F(9,65)
# U_i u {8}
U=[[1,2,3,4,5,6,7],[1,2,3,4,5,7,12],[1,4,5,6,7,11,13]]
print("ML(U_i u {8}):",[ml(sorted(u+[8])) for u in U])
# envelope: g_i(t) <= max(2/17, 1/8 - D(t)) on [0,1/2]
def dist(x): x=x-(x.numerator//x.denominator); return min(x,1-x)
for u in U:
    pts=set()
    for v in u:
        for k in range(0,v+1): pts.add(F(k,2*v))
        for w in u:
            if w!=v:
                for den in (v+w,abs(v-w)):
                    for k in range(0,den+1): pts.add(F(k,den))
    for k in range(0,9): pts.add(F(k,16))
    for k in range(0,5):
        for e in (F(-1,136),F(1,136)): pts.add(F(k,8)+e)
    pts=sorted(p for p in pts if 0<=p<=F(1,2))
    ok=all(min(dist(v*p) for v in u) <= max(F(2,17),F(1,8)-dist(8*p)/8) for p in pts)
    print("envelope",u,"points",len(pts),"holds",ok)
