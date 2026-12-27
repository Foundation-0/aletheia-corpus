# independent recheck, exact ints/Fractions only; pi by a different series (Euler: atan(1/2)+atan(1/3))
from fractions import Fraction as F
from math import isqrt
def atan(m,n):
    s=F(0);p=m
    for k in range(n):
        s+=F((-1)**k,(2*k+1)*p);p*=m*m
    return s
pi=4*(atan(2,120)+atan(3,80))            # err < 1e-70
S=10**60
r5=F(isqrt(5*S*S),S); r2=F(isqrt(2*S*S),S)
ph=(r5-1)/2
fr=lambda x:x-(x.numerator//x.denominator)
def d(x):
    f=fr(x);return min(f,1-f)
def dec(q,n=8):
    v=(q.numerator*10**n*2+q.denominator)//(2*q.denominator);return f"{v//10**n}.{v%10**n:0{n}d}"
def fl(a,lo,hi):
    return min((q*d(q*a),q) for q in range(lo,hi+1))
fp,f2=fl(ph,1,113),fl(r2,1,113)
print("phi",dec(fp[0]),fp[1],"sqrt2",dec(f2[0]),f2[1])
for lo,hi in((1,6),(1,7),(1,112),(1,113),(1,2000)):
    p=fl(pi,lo,hi);a=fl(ph,lo,hi);b=fl(r2,lo,hi)
    print(lo,hi,"pi",dec(p[0]),p[1],"phi/pi",dec(a[0]/p[0],4),"s2/pi",dec(b[0]/p[0],4),"phi/s2",dec(a[0]/b[0],4))
print("jump",dec(fl(pi,1,112)[0]/fl(pi,1,113)[0],4))
# where does phi/pi ratio move, by Q
prev=None
for Q in range(1,1000):
    r=dec(fl(ph,1,Q)[0]/fl(pi,1,Q)[0],2)
    if r!=prev: print(" Q>=",Q,r)
    prev=r
print("1/phi^2",dec((3-r5)/2),"1/sqrt5",dec(1/r5), "min q>=2 phi",dec(fl(ph,2,113)[0]),fl(ph,2,113)[1])
def D(p):
    p=sorted(p);n=len(p);return max(max(x-F(i,n),F(i+1,n)-x) for i,x in enumerate(p))
for N in(21,34,55,89,113):
    a=D([fr(k*ph) for k in range(N)]);u=D([F(k,N) for k in range(N)]);p=D([fr(k*pi) for k in range(N)]);s=D([fr(k*r2) for k in range(N)])
    print(N,"phi",dec(a),"unif",dec(u),"tie" if a==u else("unif<phi" if u<a else "phi<unif"),"pi",dec(p),"sqrt2",dec(s),"1/16",dec(D([fr(F(k,16)) for k in range(N)])))
w=[N for N in range(2,201) if D([fr(k*pi) for k in range(N)])<D([fr(k*ph) for k in range(N)])]
print("N in 2..200 where pi beats phi:",len(w),w)
# exact median over alpha uniform of min_{q<=113} q||q a||: measure of union of |a-p/q|<c/q^2
def meas(c,Q=113):
    iv=sorted((F(p,q)-c/(q*q),F(p,q)+c/(q*q)) for q in range(1,Q+1) for p in range(q+1))
    t=F(0);e=F(0)
    for a,b in iv:
        a=max(a,e);b=min(b,F(1))
        if b>a:t+=b-a;e=b
    return t
lo,hi=F(0),F(1,2)
for _ in range(22):
    m=(lo+hi)/2
    if meas(m)<F(1,2):lo=m
    else:hi=m
print("median floor",dec(lo),"phi/median",dec(fp[0]/lo,4),"P(floor<=pi's)",dec(meas(fl(pi,1,113)[0])))
