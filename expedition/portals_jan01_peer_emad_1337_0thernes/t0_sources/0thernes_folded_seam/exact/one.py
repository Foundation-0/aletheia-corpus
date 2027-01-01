"""Independent one-dimensional reduction. No imports from polygon verifier."""
from fractions import Fraction as Q
from bisect import bisect_right
from pathlib import Path
from math import lcm
import json,hashlib
def ok(c):
 if not c:raise ArithmeticError
raw=Path('table.json').read_bytes()
ok(hashlib.sha256(raw).hexdigest()=='a43102976c228c5353f3b962e025f13030a212af5052f6bf866de40eca2ce2b2')
table=json.loads(raw)
x=[Q(a,b) for a,b,v in table];z=[v for a,b,v in table]
E=lcm(*(t.denominator for t in x));V=10**11
p=Q(1016,2375);knot=Q(24,65);plat=Q(8,19);m=Q(-1,2);c=Q(2,3);half=Q(1,2);b=Q(19,16)
ok(x[-1]==p);ok(all(0<y<=V for y in z))
ok(all(y<=t for y,t in zip(z,z[1:])))
x.extend([p,Q(1)]);z.extend([V,V])
def jump(old,w,y,z):
 s1,s2,s3=old
 return (s1+w*(y+z),s2+3*w*s1+w*w*(2*y+z),s3+4*w*s2+6*w*w*s1+w**3*(3*y+z))
ss=[(0,0,0)]
for i in range(1,len(x)):
 d=E*(x[i]-x[i-1]);ok(d.denominator==1 and d>=0)
 ss.append(jump(ss[-1],int(d),z[i-1],z[i]))
def Uraw(t,n=1):
 ok(x[0]<=t<=1)
 i=bisect_right(x,t)-1
 a=t-x[i];w=a*E
 rv=z[i] if a==0 else z[i]+(z[i+1]-z[i])*a/(x[i+1]-x[i])
 if n==0:return Q(rv,V)
 return Q(jump(ss[i],w,z[i],rv)[n-1],(2*E*V,6*E**2*V,24*E**3*V)[n-1])
def U(t,n=1):
 if n==0:return Uraw(t,0)
 res=Uraw(t,n)-Uraw(m,n)
 if n>=2:res-=(t-m)*Uraw(m,n-1)
 if n==3:res-=(t-m)**2*Uraw(m,1)/2
 return res
v=U(c)
# On each branch an expression is f(t) = a + h U(r*t+s).
R=[(m,Q(0),0,half,b,c),(Q(0),plat,3*v/4,-Q(1,4),-2*b,c),(plat,Q(1),(3*v-U(-Q(1,3)))/4,0,1,Q(0))]
W=[(m,knot,0,half,-Q(1,6),-Q(1,3)),(knot,plat,0,half,b,-Q(5,6)),(plat,Q(1),U(-Q(1,3))/2,0,1,Q(0))]
def piece(t,pieces):
 for a,z,g,h,r,s in pieces:
    if a<=t<=z or (t<m and a==m):return g+(h*U(r*t+s) if h else 0)
 raise ArithmeticError(t)
# Integrals first and second from m, branchwise by parts.
def P(t,branches,n):
 ok(m<=t<=1 and n in [1,2]);I=J=Q(0)
 for l,u,g,h,r,s in branches:
    if l>=t:break
    upper=min(t,u);q=upper-l
    J+=q*I+g*q*q/2;I+=g*q
    if h:
        X=r*l+s;Y=r*upper+s
        I+=h*(U(Y,2)-U(X,2))/r
        J+=h*((U(Y,3)-U(X,3))/r**2-q*U(X,2)/r)
 return I if n==1 else J
def affine(f,x1,x2):
 if f=='K':return affine('R',x1,x2)-affine('W',x1,x2)
 v=R if f=='R' else W
 return (P(x2,v,2)-P(x1,v,2))/(x2-x1) if x1!=x2 else P(x1,v,1)
rate=Q(3629,6250)
# Recheck all ordinary intervals. Positive intervals: TP concave on each regime.
# Negative: tangent of R, secant of W, both convex. Treat jump by one-sided slopes.
ok(all(t in x for t in [Q(0),knot,plat,(p-c)/b,(c-p)/(2*b)]))
minr=Q(1)
for i,(t,t1) in enumerate(zip(x,x[1:])):
 if t==p:break
 ok(t<t1)
 if t<0:
    mid=(t+t1)/2; slope=b*U(c+b*mid,0)/2
    for t0,y0 in [(t,z[i]),(t1,z[i+1])]:
        minr=min(minr,piece(mid,R)+slope*(t0-mid)-piece(t0,W)-rate*Q(y0,V))
 else:
    # From knot to plat, R concave and W convex; from zero to knot likewise.
    for t0,y0 in [(t,z[i]),(t1,z[i+1])]:
        minr=min(minr,piece(t0,R)-piece(t0,W)-rate*Q(y0,V))
ok(minr>0)
print("E",E,"min ordinary independent residual",float(minr))
l=-Q(7,500);r=Q(11,500);h=Q(1,250);rs=Q(11,650)
L=lambda x:Q(65,144)-Q(65,24)*x
Upp=lambda x:(1+L(x))/2
cut=Q(253,360)
d=lambda r:Q(4729,18000)+2*b*r
t=lambda r:(24+Q(109,450)+Q(14649,1000)-19*r)/122
sw=lambda r:Q(131,240)+2*b*r
e=lambda u:Q(-257,1000)+2*u
X=lambda r,u:Q(-109,3600)+u+2*b*r
Xd=lambda r:X(r,d(r));Xt=lambda r:X(r,t(r));XL=lambda r:X(r,L(r))
yl=lambda r:Q(5,9)+2*r/3
yo=lambda r:Q(11,30)-Q(19,2)*r
yu=lambda r:Q(11,20)-2*L(r)
yc=Q(-47,180)
for rr in (l,r):
 ok(0<d(rr)<t(rr)<L(rr)<sw(rr)<min(cut,Upp(rr)))
 ok(8*Xt(rr)+57*e(t(rr))==24)
 ok(Xd(rr)==Q(-293,1000)+2*d(rr))
 ok(Xd(rr)<Xt(rr)<knot<e(t(rr))<e(L(rr)))
 ok(yl(rr)==Q(35,24)-4*b*rr-2*L(rr))
 ok(yo(rr)==Q(51,20)-4*sw(rr)==Q(35,24)-4*b*rr-2*sw(rr))
 ok(yu(rr)==Q(51,20)-4*Upp(rr))
ok(yu(l)<yc==yu(rs)<yu(r) and yc==Q(51,20)-4*cut)
def A(fn):return affine('R',fn(l),fn(r))
def B(fn):return affine('W',fn(l),fn(r))
def K(fn):return affine('K',fn(l),fn(r))
aa=lambda r:Q(-293,1000)
ee=lambda r:Q(-257,1000)
low=A(XL)-(A(Xd)+A(aa))/2+(A(lambda r:e(L(r)))-A(ee))/2-2*B(Xt)+B(Xd)+B(aa)-B(lambda r:e(L(r)))+B(lambda r:e(t(r)))
extra=((rs-l)*affine('K',yc,yc)+(r-rs)*affine('K',yu(rs),yu(r)))/(r-l)
high=K(yl)-K(yo)/2-K(yu)/4-extra/4
first=(U(c+2*l)-U(-Q(1,3)+2*l))/2
second=(U(c-4*r)-U(-Q(1,3)-4*l))/4
def Gavg(v,g):
 lo=2*(v+g*l)-Q(1,3);hi=2*(v+g*h)-Q(1,3)
 return (U(hi,2)-U(lo,2))/(hi-lo)/2
third=(h-l)*(Gavg(Q(39,200),-2*b)-Gavg(Q(19,200),Q(1,3)))/rate
fourth=(r-l)*(low+high)/2/rate**2
res=first+second+third+fourth-rate
print("four terms",*[float(v) for v in [first,second,third,fourth]])
print("low and high before discount",(float(low*(r-l)),float(high*(r-l))))
print("surplus",float(res))
ok(res>Q(7,100000))
def digest(t):return hashlib.sha256(str(t).encode("ascii")).hexdigest()
result=[digest(y) for y in (first,second,third,fourth,res)]
print("exact fraction hashes",*result)

