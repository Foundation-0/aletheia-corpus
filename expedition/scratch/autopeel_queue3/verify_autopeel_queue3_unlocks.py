"""Exact finite certificates accompanying the three proofs. Python standard library."""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, isqrt
from pathlib import Path
import json

def check(test, evidence):
    if not test:
        raise ArithmeticError(evidence)


def polygon():
    # Sparse Laurent arithmetic at z^k=-1. D=2i sin, C=2 cos.
    phi={}
    def divide(a,b):
        a=a[:]
        q=[0]*(len(a)-len(b)+1)
        for i in reversed(range(len(q))):
            q[i]=a[i+len(b)-1]
            for j,x in enumerate(b):
                a[i+j]-=x*q[i]
        return q,a
    for n in range(1,81):
        a=[-1]+[0]*(n-1)+[1]
        for d in range(1,n):
            if n%d==0:
                a,rem=divide(a,phi[d])
                check(not any(rem),n)
        phi[n]=a
    for k in range(3, 41):
        def poly(*terms):
            a = [0]*k
            for j, v in terms:
                h, i = divmod(j, k)
                a[i] += -v if h % 2 else v
            return a

        def add(*rows):
            return list(map(sum, zip(*rows)))

        def mul(a, b):
            return poly(*((i+j, x*y) for i,x in enumerate(a) if x
                          for j,y in enumerate(b) if y))

        def D(j):
            return poly((j,1),(-j,-1))

        def C(j):
            return poly((j,1),(-j,1))

        for j in range(k):
            row = add(D((j-1)%k), D((j+1)%k), [-v for v in mul(C(1),D(j))])
            check(row == (add(D(1),D(1)) if not j else [0]*k), (k,j))
            check(D(j)==D(k-j), "KMS reflection")
            check(mul(D(j),D(j))==add(C(2*j),poly((0,-2))), "square")
        for r in range(k):
            def ft(power):
                a = [0]*k
                for j in range(k):
                    u = poly((2*r*j,1))
                    for _ in range(power):
                        u = mul(u,D(j))
                    a = add(a,u)
                return a
            check(mul(ft(1),add(C(2*r),[-x for x in C(1)]))==add(D(1),D(1)),(k,r))
            diff=ft(2)
            diff[0]-=k*((r in (1,k-1))-2*(r==0))
            check(not any(divide(diff,phi[2*k])[1]),(k,r,2))
            check(ft(3)==add(mul(poly((0,-2)),ft(1)),
                             *[mul(poly((2*r*j,1)),mul(C(2*j),D(j))) for j in range(k)]), "cube")
        d = k//2
        check([r for r in range(1,k) if min(r,k-r)==d]==sorted({d,k-d}),k)
    # Q[sqrt(5)]
    def prod(x,y):
        a,b=x
        c,d=y
        return a*c+5*b*d,a*d+b*c
    u2=(5,2)
    t=(-2,1)
    check(prod(u2,prod(t,t))==(5,-2),"tan")
    check(prod((Q(5,200),Q(1,200)),(2,1))==(Q(15,200),Q(7,200)),"alpha")
    check(prod(t,(2,1))==(1,0),"cot ratio")
    for x,b,c in [((Q(5,4),Q(-1,2)),40,5),(prod(u2,(Q(5,4),0)),200,125)]:
        a,d=prod(x,x)
        check((16*a-b*x[0]+c,16*d-b*x[1])==(0,0),"quartic")
    # chord nulls on square, alternating vector, sign of 1-2*(sqrt2/2)^p
    check([2**p-4 for p in (1,2,3)]==[-2,0,4],"power signs")
    # Second derivative numerator 2-x^2-c*x = (1-x^2)+(1-c*x).
    # coefficients in (1,x^2,c*x), from 2(1-x^2)-x(c-x)
    check(add([2,-2,0],[0,1,-1])==add([1,-1,0],[1,0,-1]),"convexity")
    # Gap = u*(1+t/2)
    check((1+Q(t[0],2),Q(t[1],2))==(0,Q(1,2)),"gap ratio")
    # Change just edge {0,1} by one unit. Its row sums cease to agree.
    check([sum({i,j}=={0,1} for j in range(4)) for i in range(4)]==[1,1,0,0],"edge")
    return dict(k=[3,40], powers=[1,2,3], quartics=[[16,-40,5],[16,-200,125]])


def sieve(n):
    a=bytearray([1])*(n+1)
    a[:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if a[p]:
            a[p*p::p]=bytes((n-p*p)//p+1)
    return a


S=10**12
def log_bounds(x):
    h=x.bit_length()-1
    def core(a,b):
        # 2 atanh(a/b), 0 <= a/b <= 1/3
        return sum(2*S*a**j//(j*b**j) for j in range(1,31,2))
    lo=h*core(1,3)+core(x-2**h,x+2**h)
    return lo,lo+16*(h+1)


def missing():
    prime=sieve(10**6+10)
    hits=[n for n in range(12,10**6+1) if all((n+d)%b==0 and prime[(n+d)//b]
          for d,b in [(3,2),(5,4),(4,3)])]
    check([n for n in range(24) if (n+3)%4==2 and (n+5)%8==4 and (n+4)%6==3]==[23],"CRT")
    check(hits[:2]==[119,839] and sum(n<=100000 for n in hits)==49,"baseline")
    check(6*(Q(365,3)-119)==16 and (143+4)//3==7**2,"geometry")
    # Count prime factors with multiplicity independently of CRT.
    omega=bytearray(len(prime))
    for p in range(2,len(prime)):
        if prime[p]:
            q=p
            while q<len(prime):
                for i in range(q,len(prime),q):
                    omega[i]+=1
                q*=p
    def gap(n):
        if n%4!=3 or omega[n+3]>=3 or omega[n+4]>=3:
            return False
        w=(n+5)//2
        return not any(w%d==0 for d in range(3,isqrt(w)+1))
    check([n for n in range(12,1000001) if gap(n)]==hits,"m16")
    check([next(a*t+1 for a in (12,6,8) if not prime[a*t+1]) for t in range(1,5)]==[9,25,25,49],"minimality")
    A=(12,6,8)
    B=Q(1)
    for p in range(2,998):
        if prime[p]:
            nu=sum(any((a*t+1)%p==0 for a in A) for t in range(p))
            check(nu==(0 if p==2 else 1 if p==3 else 3),p)
            B*=Q(p*p*(p-nu),(p-1)**3)
    def rate(t,upper):
        v=Q(S**3)
        for a in A:
            v/=log_bounds(a*t+1)[0 if upper else 1]
        return v
    check(Q(3,997)+Q(1,997**2)<Q(1,330),"tail")
    results=[]
    for x in (100000,1000000):
        T=(x+1)//24
        actual=[n for n in hits if n<=x]
        check(actual==[24*t-1 for t in range(1,T+1) if all(prime[a*t+1] for a in A)],x)
        lo=hi=0
        t=1
        while t<T:
            u=min(T,t+max(1,t//100))
            lo+=int((u-t)*B*rate(u,False)*S)
            hi+=int((u-t)*B*rate(t,True)*S)+1
            t=u
        results.append([x,len(actual),lo*1000//S,hi*1000//S+1])
    return dict(hits=hits,cutoff=997,B_millionths=int(B*10**6),integral_milli=results)


def V(N,s,m=1):
    return sum(comb(N,j)*(-4)**(N-j)*comb(2*j,j)*comb(m*N+s*j,s*j) for j in range(N+1))


def order(x,p):
    if not x:
        return "infinity"
    v=0
    while x%p==0:
        x//=p
        v+=1
    return v


def inert():
    Hhits=[]
    Whits=[]
    rows=[]
    prime=sieve(997)
    for s in range(3,7):
        for p in range(5,998):
            if not prime[p]:
                continue
            H=W=Q(0)
            for j in range(1,(p+1)//2):
                c=s*j//p
                if c:
                    u=-Q(comb(2*j,j),j*4**j)
                    H+=u
                    W+=c*u
            h,w=order(H.numerator,p),order(W.numerator,p)
            check(H.denominator%p and W.denominator%p,(s,p))
            if h:
                Hhits.append([s,p,h])
            if w:
                Whits.append([s,p,w])
            if p<=43 or w or h:
                delta=V(p,s)-V(1,s)
                check((delta*W.denominator+4*p*W.numerator)%p**2==0,(s,p))
                if w or h:
                    rows.append([s,p,str(H),str(W),order(delta,p)])
            if (s,p)==(4,7):
                check(H==W==Q(-7,24),"seven")
    check(Hhits==[[4,7,1],[5,7,1],[5,83,1],[6,7,1]],"H")
    check(Whits==[[4,7,1],[5,23,1],[5,743,1],[6,13,1]],"W")
    check(all(v==(2 if [s,p,1] in Whits else 1) for s,p,h,w,v in rows),"lifts")
    for s in range(3,151):
        b=2*s//5
        M=5
        while M<=b:
            M*=5
        check((V(5,s,M-1)-V(1,s,M-1))%25==(15 if s<5 else 5),s)
    for s in range(1,7):
        for m in range(4):
            for p in (5,7):
                for r in (1,2):
                    if m==0 or s<=2:
                        check((V(p**r,s,m)-V(p**(r-1),s,m))%p**(3*r)==0,(s,m,p,r))
    check(V(5,3)==18464 and V(1,3)==4 and (18464-4)//5%25==17,"CT")
    check((V(10,5,3)-V(2,5,3))%125==0,"pointwise exception")
    data=[]
    for s,p in [(3,5),(4,7)]:
        check(sum(1 if y%p==0 else 2 if pow(y,(p-1)//2,p)==1 else 0
                  for x in range(p) for y in [x**3+(1 if s==3 else -x)])==p,"trace")
        v=[V(p**r,s) for r in range(5)]
        d=[0]+[b-a for a,b in zip(v,v[1:])]
        f=[0,0]+[d[i]+p**3*d[i-2] for i in range(2,5)]
        raw=[order(x,p) for x in d[1:]]
        filt=[order(x,p) for x in f[2:]]
        g=order(f[4]+p**5*f[2],p)
        check(raw==[1+(p==7),3,4+(p==7),6] and filt==[3,5,8] and g>=8,(raw,filt,g))
        data.append([s,p,raw,filt,g,[f[r]//p**(5*r//2-2)%p for r in (3,4)]])
    for r in range(4,500):
        b=5*r//2-2
        check(b==5*(r-2)//2-2+5==2*r-1+r//2-1 and 3*r-4-b==(r-3)//2,r)
        if r>=5 and r%2:
            check(b>3*(r//2)+2,"raw odd")
    for p in (5,7):
        check(order(p**6+p**5,p)==5,"tie null")
        # Abstract forcing of exact lower order, with arbitrary unit seeds.
        for start in (3,4):
            seq=[p**(5*start//2-2)]
            for r in range(start+2,65,2):
                seq.append(p**(3*r-4)-p**5*seq[-1])
                check(order(seq[-1],p)==5*r//2-2,"sharp propagation")
            for j,f in enumerate(seq):
                u=f//p**(5*(start+2*j)//2-2)
                for i in range(j):
                    r=start+2*i
                    old=seq[i]//p**(5*r//2-2)
                    check(((-1)**(j-i)*u-old)%p**((r-1)//2)==0,"stabilization")
    return dict(H=Hhits,W=Whits,details=rows,seeds=data)

if __name__=="__main__":
    cert=dict(polygon=polygon(),missing=missing(),inert=inert())
    payload=(json.dumps(cert,sort_keys=True,indent=2)+"\n").encode()
    Path(__file__).with_name("AUTOPEEL_QUEUE3_CERT.json").write_bytes(payload)
    print("PASS",sha256(payload).hexdigest())
    print(cert["missing"]["integral_milli"],cert["inert"]["W"])
