"""Independent coefficient envelopes and marked-rank audit. All constants rational."""
from fractions import Fraction as F
from math import comb, isqrt
from functools import cache
from itertools import combinations

def need(condition, witness):
    if not condition:
        raise ArithmeticError(witness)

def up(x):
    x=F(x)
    scale=10**6
    t=isqrt((x*scale**2).numerator//(x*scale**2).denominator)
    need(t*t<=x*scale**2<(t+1)**2,x)
    return F(t+1,scale)

@cache
def pole(n,tight):
    r=F(2*n-3,2*n+1)
    parseval=1+4*r*r/3+4*r**4/(1-r*r)
    if tight:
        R=(1+r)/(1-r)
        parseval=2*(R**2+R+1)/(3*(R+1))
    return r**(3-2*n)*parseval/(2*(1-r*r)*(1-r)**2)

@cache
def data(N):
    U=0
    V=0
    for j in range(1,N):
        U+=F(((N-j)*(N-j+1))**2,(N*N)*(2*j-1))
    for s in range(3,N+1):
        V+=cube(s)*(N+1-s)**2
    return U,V

@cache
def cube(s):
    return sum(F(1,2*i-1)*square(s-i) for i in range(1,s-1))
@cache
def square(s):
    return sum(F(1,2*i-1) for i in range(1,s))/(s-1)

def err(N,D,eps,exact=True,tight=False):
    C=up(pole(N,tight))
    if exact:
        U,V=data(N)
    else:
        S=sum(F(1,2*i-1) for i in range(1,N+1))
        U,V=N*N*S,N*N*S**3
    return 2*N-1+C+2*up(U/(2*N-1))+2/(eps*N*(2*N-1))+3*up(N-1)+up(V*D)

def split(m,l,eps,exact=True,tight=False):
    W=comb(m+1,3)
    D=4*m/(l*W)
    a=1-D/2
    c=3+eps
    t=max(F(1,3),c-2*l*a)
    L=8*l*a if m!=8 else 4*l*a
    need(a>0 and c*t<=3+4*l*a*a and L>t and c-t<=2*l*a,m)
    need(c>=t,m)
    loss=F(9,2)*t*(m-4)*L/(L-t)
    cost=err(m-1,D,eps,exact,tight)+t*err(m-2,D,eps,exact,tight)+loss
    return cost/(l*(W*F(1,2)+2*a*(m-2)))

def compare_constants():
    ratios=[]
    for m in range(5,20):
        D=F(1,10) if m==5 else F(12,m*m-1)
        a=1-D/2
        L=(6 if m==6 else 12)*a
        T=F(4*(m-3),3)*L/(L-1)+(m==5)
        v=(err(m-1,D,4*a-3)+T)/(comb(m+1,3)+4*a*(m-2))
        need(v<1,m)
        ratios.append((v,m))
    print("Quadratic",len(ratios),"worst ppm upper bound and m",ppm(ratios))
    for tight in [False,True]:
        ratios=[]
        for m in (range(9,160) if tight else range(11,128)):
            lam=F(3,5)+F(53,5*(m-1)) if tight else F(2,3)+F(12,m-1)
            eps=F(1,m*m) if tight else F(1,10)
            v=split(m,lam,eps,tight,tight)
            need(v<1,(m,v))
            ratios.append((v,m))
        print("Linear, improved",tight,len(ratios),"worst ppm upper bound and m",ppm(ratios))
    for n in (6,7):
        D=F(20,n*n-4)
        N=n-1
        Un,Vn=data(n)
        vn=data(N)[1]
        E=(2*N-1+up(pole(N,False))+2*up(Un/(2*N-1))+
           F(4,n*(2*N-1))+3*up(N-1)+up(D*vn))
        left=F(n-1,2)+12*(n-2)+E/3
        right=comb(n+2,5)-F(comb(n+1,3)-n+1,2)
        if n==6:
            a=1-D/2
            right+=16*a+9+2*(1+a+a*a)
        need(left<right,(n,E))
        print("Cubic",n,"E≤",E,"budget",right)
    for n in range(2,500):
        j=n-1
        N=(60*n*j+4*n+5)//(4*n+6)
        need(j*(3*(2*N-n)+53*n)<=10*n*(N-j),n)
        need(N<=15*j,n)

def ppm(R):
    v,m=max(R)
    return 1+int(v*10**6),m

def marked():
    cols=[1,2,4,1,8]
    def rank(indices):
        span={0}
        for i in indices:
            span |= {v^cols[i] for v in span}
        return len(span).bit_length()-1
    U=(0,1,2)
    r=3
    k=rank(range(5))-r
    need(k==1 and rank(U)>=r and rank((3,4))<=k+1,cols)
    for T in ((),(3,),(4,),(3,4)):
        q=len(T)
        d=rank(U+T)-q
        H=[0]*(r-q+1)
        for i in range(r-q+1):
            count=sum(rank(T+I)==q+i for I in combinations(U,i))
            for a in range(r-q-i+1):
                H[a+i]+=count*(-1)**a*comb(r-q-i,a)
        print("T",T,"d_T",d,"slice",H)
        if 3 in T:
            need(d==2 and H==([1,0,0] if q==1 else [1,1]),T)
    # In the two-mark stratum d_T=2, cutoff 1. Thus H=1+t.

def arithmetic():
    # Rational bracket for the root of 3a²−a−1.
    a,b=F(3,4),F(4,5)
    need(3*a*a-a-1<0<3*b*b-b-1 and b/2<F(5,12) and 3*b<F(5,2),b)
    h=F(456,1000)
    s=F(46,100)
    C=4*h*h/(1-h)-1
    need(C>0 and C*C>(1-h)/2 and (h+s*s)/(1-s*s)<F(86,100),C)
    for k in range(1,9):
        N=4**k
        qden=1<<(k-1).bit_length()
        need((N*N*qden).bit_length()-1<=N,N)
        partial=0
        loss=0
        for mul in (1,-2,1):
            for j in range(N):
                partial+=mul
                loss+=abs(partial)
        need(partial==0 and loss>=N*N//2,N)
    print("Worker 10 dyadic blocks 1..8, worker 19 angle, worker 33 powers passed")

if __name__=="__main__":
    compare_constants()
    marked()
    arithmetic()

def affine():
    # AG(6,2) before adding coalescing points. Remove three independent marks.
    from math import factorial
    def available(j):
        return 64-(2**(j-1) if j else 0)
    def extend(t,i):
        num=1
        for j in range(t,t+i):
            num*=available(j)
        need(num%factorial(i)==0,i)
        return num//factorial(i)
    def hvec(fs):
        r=len(fs)-1
        return [sum(fs[i]*comb(r-i,j-i)*(-1)**(j-i) for i in range(j+1)) for j in range(r+1)]
    whole=hvec([extend(0,i) for i in range(6)])
    joined=[0]*6
    for q in range(4):
        fs=[sum((-1)**l*comb(3-q,l)*extend(q+l,i-l) for l in range(min(i,3-q)+1)) for i in range(6-q)]
        h=hvec(fs)
        for i,v in enumerate(h):
            joined[q+i]+=comb(3,q)*v
        print("AG(6,2) q",q,h)
    need(joined==whole,joined)
    print("Full rank-5 truncation h",whole)

if __name__=="__main__":
    affine()
