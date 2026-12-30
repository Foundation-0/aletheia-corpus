import math
from fractions import Fraction as F
from asym import coeffs,closed
from a0_test import I0num
def I0_closed(Q):
    q=Q*Q; d=math.sqrt(1-q); p,R=1-d,1+d; r0=(3+math.sqrt(1+8*d*d))/4
    e=[-4*(1-q)**2/q**3,6+5/q-3/q**2,-(22+2/q),19+7*q,-12*q,2*q*q]; g=d*(3*d-1)/(4*p**3); gR=d*(3*d+1)/(4*R**3)
    T=lambda r: e[0]*math.log(r)-sum(e[k]/(k*r**k) for k in range(1,6))
    top=-d*d/(4*p*p*(r0-p))+d*d/(4*R*R*(R-r0))+g*math.log(r0-p)+gR*math.log(R-r0)+T(r0)
    low=d*d/(4*p*p)*(2/p-3/(2*d))+d/(8*R*R)+g*math.log(d/(2*p*p))+gR*math.log(2*d)+T(p)
    return top-low
for Q in (.3,.5,.9,.99): print(Q,I0_closed(Q),I0num(Q))
def split(p,rho,a2):
    """<Laurent in Sigma> = U + V*B1, B1=<1/Sigma>, exact"""
    A=rho*rho+a2; I={0:(F(1),F(0)),-1:(F(0),F(1))}; lo=min(p); hi=max(max(p),1)
    for k in range(1,-lo): I[-k-1]=tuple((x+(2*k-1)*y)/(2*k*rho*rho) for x,y in zip((1/A**k,0),I[-k]))
    for k in range(1,hi+1): I[k]=tuple((x+2*k*rho*rho*y)/(2*k+1) for x,y in zip((A**k,0),I[k-1]))
    return tuple(sum((v*I[k][j] for k,v in p.items()),F(0)) for j in (0,1))
if __name__=="__main__":
    for rho,Q2 in ((F(1,5),F(0)),(F(1,5),F(1,7)),(F(1,3),F(1,4)),(F(2,5),F(1,3))):
        a2=rho*(2-rho)-Q2; d=1-rho; A=rho*rho+a2; c1,h1,A2=coeffs(rho,a2)
        u=split(c1,rho,a2); print("c1",u==(-d*d/(2*A*A)-1/(8*A)-1/(16*rho**2),(1-rho**2)/(2*A)+F(1,4)-A/(16*rho**2)),end=" ")
        u=split(h1,rho,a2); print("h1",u==(d*(Q2-4*rho**2)/(4*rho**2*A),d*Q2/(4*rho**2)),end=" ")
        print("c2 powers",sorted(A2),"A2 split",split(A2,rho,a2))
