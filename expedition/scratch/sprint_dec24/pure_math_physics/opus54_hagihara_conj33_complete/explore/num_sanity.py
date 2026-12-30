# UNTRUSTED float exploration only
import math
def run(P,Q,N=200000,init=(1.0,1.3,1.7),scale=None):
    f=list(init); sc=0; last=1; changes=[]
    for n in range(N):
        x=f[-1]+P(n)*f[-2]+Q(n)*f[-3]
        f=[f[1],f[2],x]
        m=max(abs(v) for v in f)
        f=[v/m for v in f]
        s=1 if f[-1]>0 else -1
        if s!=last: changes.append(n)
        last=s
    return len(changes), changes[-5:]
# (II-3) Euler failure p2=1/9: P=-1/3+1/(9x^2), choose alpha3=-3 => C=-2
P=lambda n:-1/3+1/(9*(n+1)**2)
Q=lambda n:1/27-1/(27*(n+1)**2)-1/(9*(n+1)**3)
print("II-3 Euler fail", run(P,Q))
Q2=lambda n:1/27-1/(27*(n+1)**2)+1/(9*(n+1)**3)
print("II-3 Euler hold", run(P,Q2))
# p2=-1/9 boundary, C<0 : alpha3 = C - 9p2 = C+1 ; take C=-1 -> alpha3=0 -> q3 = -p3/3
P=lambda n:-1/3-1/(9*(n+1)**2)
Q=lambda n:1/27+1/(27*(n+1)**2) - 0.5/(27*(n+1)**3)
print("II-3 p2=-1/9", run(P,Q))
# (II-1) p0=1 a=1 p1=-3, e=-1 failure: Q = -1 +3/x ... q1 < -p1=3
P=lambda n:1-3/(n+1)
Q=lambda n:-1+2/(n+1)
print("II-1 p0=1 e=-1", run(P,Q))
Q=lambda n:-1+4/(n+1)
print("II-1 p0=1 hold?", run(P,Q))
