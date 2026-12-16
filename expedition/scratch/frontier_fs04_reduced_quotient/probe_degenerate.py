# search asymmetric convex quadrilateral equilibria whose S has rational eigenvalues
from fractions import Fraction as Fr
from math import isqrt
A=[(0,0),(5,0),(4,3),(1,4)]
def issq(q):
    if q<0: return None
    n,d=q.numerator,q.denominator
    a,b=isqrt(n),isqrt(d)
    return Fr(a,b) if a*a==n and b*b==d else None
hits=[]
D=24
for i in range(1,D):
  for j in range(1,D-i):
    for k in range(1,D-i-j):
      l=D-i-j-k
      lam=[Fr(i,D),Fr(j,D),Fr(k,D),Fr(l,D)]
      p=(sum(L*a[0] for L,a in zip(lam,A)),sum(L*a[1] for L,a in zip(lam,A)))
      S=[[Fr(0)]*2 for _ in range(2)]
      for L,a in zip(lam,A):
        b=(p[0]-a[0],p[1]-a[1]); R=b[0]**2+b[1]**2
        for r in range(2):
          for c in range(2): S[r][c]+=L*b[r]*b[c]/R
      det=S[0][0]*S[1][1]-S[0][1]**2
      s=issq(1-4*det)
      if s is not None and s>0:
        mu1=(1-s)/2; d=1/(2*mu1)
        hits.append((d.denominator, str(d), [str(x) for x in lam], str(mu1)))
hits.sort()
print(len(hits)); print(hits[:10])
