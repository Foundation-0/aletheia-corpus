"""Exact real-volume model check. First common threshold; not an AP verification. Standard library only."""
import hashlib,json
from fractions import Fraction as F
from bisect import bisect_right
def need(test):
    if not test:raise ArithmeticError("check failed")
raw=open('table.json','rb').read()
print('table sha256',hashlib.sha256(raw).hexdigest())
data=json.loads(raw)
need(all(len(row)==3 and all(type(k)==int for k in row) for row in data))
x=[F(a,b) for a,b,_ in data]; V=[F(y,10**11) for _,_,y in data]
g=F(-1,6); B=F(19,16); half=F(1,2); c=F(2,3); J=F(1,3)
P=(half+F(1,125))/B; j=half/(B-g)
rate=F(580640,10**6)
# (2.505)^2/8=251001/320000. Strict comparison, integer only.
need(F(2505,1000)**2/8==F(251001,320000))
need((rate.numerator**320000<<251001)>rate.denominator**320000)
need(x[0]==F(-11,20) and x[-1]==P and len(x)>1)
need(min(V)>0 and max(V)<=1)
III=[F(0)]; sl=[]; I=[F(0)]; II=[F(0)]
for i in range(1,len(x)):
    w=x[i]-x[i-1]
    need(0<w<=F(1,3600))
    slope=(V[i]-V[i-1])/w
    need(abs(slope)<=2);sl.append(slope)
    III.append(III[-1]+II[-1]*w+I[-1]*w*w/2+V[i-1]*w**3/6+slope*w**4/24)
    II.append(II[-1]+I[-1]*w+V[i-1]*w*w/2+slope*w**3/6)
    I.append(I[-1]+(V[i-1]+V[i])*w/2)
def at(y,second=False):
    need(x[0]<=y<=1)
    i=bisect_right(x,y)-1
    h=y-x[i]
    v=V[i] if y<P else F(1)
    s=sl[i] if y<P else F(0)
    if second==2:return III[i]+II[i]*h+I[i]*h*h/2+v*h**3/6+s*h**4/24
    if second:return II[i]+I[i]*h+v*h*h/2+s*h**3/6
    return I[i]+v*h+s*h*h/2
def C(a,b):
    need(a<=b)
    return at(b)-at(a)
def limits(y):
    m=max(g*y/2,min(B*y/2-F(1,4),F(0)))
    u=min(m+F(3,4),half+B*y/2)
    seam=min(m+half,u)
    need(m<seam<=u)
    return 2*m-J,2*seam-J,8*J-4*u if y>=0 else c,8*J-4*seam if y>=0 else c
# For x<0 reflected interval is empty; represent this by [2/3,2/3].
need(all(z in x for z in [F(0),half/B,j,(P-c)/B,(c-P)/(2*B)]))
eps=F(0)
previous=None; minimum=10
for i,y in enumerate(x):
    z=limits(y)
    val=C(z[0],z[1])/2+C(z[2],z[3])/4
    minimum=min(minimum,val-rate*V[i])
    if i:
        dx=y-x[i-1]
        mid=limits((y+x[i-1])/2)
        for a,b,m in zip(previous,z,mid):
            need(a+b==2*m and (a-P)*(b-P)>=0)
        # Each endpoint term has derivative Lipschitz <=2 times slope squared.
        err=sum((b-a)**2*(half if k<2 else F(1,4)) for k,(a,b) in enumerate(zip(previous,z)))/4
        eps=max(eps,err)
    previous=z
need(minimum-eps>F(1,10**6))
print("off-plateau intervals",len(x)-1,"certified residual > 1/10^6, positive test function")
# Exact marked return, first common lower edge.
from itertools import combinations
from dataclasses import dataclass
from functools import lru_cache
d1=F(14,1000);d2=F(4,1000);jj=F(95,1000);H=F(195,1000)
a=F(-293,1000);ap=F(-257,1000);k=2
A=-g/6; BB=half-B/6; L0=1-2*(BB-A);c0=3*half-2*BB
CUT=2*L0-2*(H-jj);x0=c-2*(A+jj)-L0
need(P==max((half+2*d2)/B,-2*d1/g))
need(3*d1+4*d2<F(1,6) and A<=jj<H<=BB)
need(0<L0-2*(B-g)*(d1+2*d2)<=L0+2*(B-g)*d1<=half)
need(CUT>=L0+2*(B-g)*d1)
for rr in [-d1,d2]:
 need(A-2*g*rr<=jj-2*g*rr<H-2*B*rr<=BB-2*B*rr<half)
@dataclass(frozen=True)
class Aff:
 r:F=F(0)
 u:F=F(0)
 c:F=F(0)
 def __add__(self,z):
    z=lin(z);return Aff(self.r+z.r,self.u+z.u,self.c+z.c)
 __radd__=__add__
 def __mul__(self,z):
    return Aff(self.r*z,self.u*z,self.c*z)
 __rmul__=__mul__
 def __neg__(self):return self*(-1)
 def __sub__(self,z):return self+(-z)
 def __rsub__(self,z):return (-self)+z
 def __call__(self,p):return self.r*p[0]+self.u*p[1]+self.c
def lin(q):return q if isinstance(q,Aff) else Aff(c=F(q))
r=Aff(r=F(1));u=Aff(u=F(1));zero=Aff()
L=L0-r*(2*(B-g));U=(1+L)*half
def det(p,q):return p[0]*q[1]-p[1]*q[0]
def area2(S):return sum(det(p,q) for p,q in zip(S,S[1:]+S[:1]))
def clip(S,f):
 V=[]
 for p,q in zip(S,S[1:]+S[:1]):
    h=f(p);t=f(q)
    if h>=0:V.append(p)
    if h*t<0:V.append(tuple((h*v-t*w)/(h-t) for w,v in zip(p,q)))
 return V if len(V)>=3 and area2(V)>0 else []
def split(S,f):
 vals=[f(p) for p in S]
 if min(vals)>=0:return [(S,True)]
 if max(vals)<=0:return [(S,False)]
 l=clip(S,f);h=clip(S,-f)
 need(l and h and area2(l)+area2(h)==area2(S))
 return [(l,True),(h,False)]
def lower(S,s,t):
 for R,sgn in split(S,s-t):
    yield R,t if sgn else s
def upper(S,s,t):
 for R,sgn in split(S,s-t):
    yield R,s if sgn else t
def floor(S,v):
 for R,mn in lower(S,v*(B/2)-F(1,4),zero):
    yield from upper(R,v*(g/2),mn)
def cap(S,v):
 yield from lower(S,half+v*(B/2),lin(F(3,4)))
@lru_cache(None)
def G(y):return at(y,2)
def div1(y,z):
 return (G(z)-G(y))/(z-y) if z!=y else at(y,1)
def div2(s,t,v):
 z0,z1,z2=sorted((s,t,v))
 if z0==z2:return at(z0)/2
 return (div1(z1,z2)-div1(z0,z1))/(z2-z0)
def tri(S,f):
 values=[f(p) for p in S]
 need(min(values)>=x[0] and max(values)<=1)
 total=F(0)
 for i in range(1,len(S)-1):
    mass=area2([S[0],S[i],S[i+1]])
    need(mass>=0)
    total+=mass*div2(values[0],values[i],values[i+1])
 return total
pieces=0
def D(S,m,v):
 global pieces
 ans=F(0)
 for T,b in cap(S,v):
    need(all(b(p)>=m(p) and b(p)-m(p)<=F(3,4) and m(p)>=g*v(p)/2 for p in T))
    for W,hi in split(T,b-m-half):
        pieces+=1
        end=m+half if hi else b
        ans+=(tri(W,2*end-J)-tri(W,2*m-J))/2
        if hi:ans+=(tri(W,8*J-4*end)-tri(W,8*J-4*b))/4
 return ans
r1=-d1;r2=d1+2*d2
box=[(r1,F(0)),(r2,F(0)),(r2,F(1)),(r1,F(1))]
low=clip(box,L-u);high=clip(clip(box,u-L),U-u)
need(area2(low)+area2(high)==area2(clip(box,U-u)))
sl0=sl1=sh=ml=mh=F(0)
for S,X in lower(low,a+k*u,x0+u+2*B*r):
 Y=ap+k*u
 for R,m0 in floor(S,X):
  for T,m1 in floor(R,Y):
   for W,M in upper(T,m0,m1):
    ml+=area2(W)
    sl0+=D(W,M,X);sl1+=D(W,M,Y)
for S,VH in lower(high,-a-ap-k*(2*u-1),2*(c0-2*B*r-u)-J):
 for R,mh0 in floor(S,VH):
  for T,twice in split(R,CUT-u):
    mh+=area2(T)
    sh+=(2 if twice else 1)*D(T,mh0,VH)
need(ml==area2(low) and mh==area2(high))
def rowint(b0,f):
 return (at(2*(b0+f*d2)-J,1)-at(2*(b0-f*d1)-J,1))/(2*f)
one=C(-J-2*d1,c-2*d1)/2
two=C(-J+4*d1,c-4*d1-8*d2)/4
three=(rowint(H,-2*B)-rowint(jj,-2*g))/(2*rate)
four=(sl0+sl1+sh)/(2*rate**2)
res=one+two+three+four-rate
print('parameters',B,g,jj,H,a,ap,k,d1,d2,'rate',rate,'cut',CUT,'activation',P)
print('pieces',pieces,'contributions (display only)',*[float(t) for t in (one,two,three,four)])
print('residual (display only)',float(res))
need(res>F(7,100000))
print('PASS exact marked return > rate + 7/100000')

