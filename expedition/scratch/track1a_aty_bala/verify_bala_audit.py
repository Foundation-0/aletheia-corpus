"""Local adversarial checks using falling products and rational arithmetic."""
from fractions import Fraction as Q
from math import factorial, prod

def check(ok, info):
    if not ok:
        raise ArithmeticError(info)

def binom(x, k):
    return Q(prod(x-i for i in range(k)), factorial(k))

def central(k):
    return binom(2*k,k)

def term(N,L,s,j):
    l=N-j
    last=(-1)**l*central(l) if s==1 else 4**l*binom(-L-j-Q(1,2),l)
    return binom(-L,s*j)*central(j)*last

def valuation(x,p):
    check(x!=0,'infinite valuation')
    u,v=x.numerator,x.denominator
    t=0
    while u%p==0:
        u//=p
        t+=1
    while v%p==0:
        v//=p
        t-=1
    return t

def base(N,c):
    return sum(binom(N,k)*central(k)*c**(N-k) for k in range(N+1))

def run():
    counts=[0]*4
    for p,r,n,w in [(5,1,1,1),(5,2,5,2),(5,3,1,5),(7,2,2,1),(11,1,3,4)]:
        N,L=n*p**r,w*p**r
        for s in (1,2):
            values=[term(N,L,s,j) for j in range(N+1)]
            for j,A in enumerate(values):
                t=min(r,valuation(j,p)) if j else r
                check(valuation(A,p)>=2*(r-t),'carries')
                if j>=2:
                    ratio=(1+Q(L,s*(j-1)))*(1-Q(N,j-1))
                    ratio*=Q(2*j-1,2*j-1-2*N) if s==1 else Q(2*j-1+L,2*j-1+2*L)
                    actual=j*j*A/((j-1)**2*values[j-1])
                    check(actual==ratio,('ratio',N,L,s,j))
                    if N==5 and s==2 and j==2:
                        wrong=ratio*Q(2*j-1,2*j-1+L)
                        check(wrong!=actual,'negative control')
                        print('N=L=5 s=j=2 old, actual',wrong,actual)
                    counts[0]+=1
                if j%p==0:
                    rat=A/term(N//p,L//p,s,j//p)
                    check(rat==1 or valuation(rat-1,p)>=r+2*t,('relative',j))
                    counts[1]+=1
        for a in range(1,r+1):
            q=p**a
            for block in range(N//q):
                for half in (0,1):
                    total=sum(Q(1,j*j) for j in range(block*q+1,(block+1)*q)
                              if j%p and 2*j//q%2==half)
                    check(valuation(total,p)>=a,'half')
                    counts[2]+=1
    for s in (1,2):
        coef=[binom(5,k)*central(k)*(binom(5+s*k,s*k)-1) for k in range(1,6)]
        coef[-1]-=2*s
        check(all(t%25==0 for t in coef),'digit divisibility')
        roots=[x for x in range(5) if sum(t*x**(4-i) for i,t in enumerate(coef))%125==0]
        check(roots==[0,1],'roots')
        print('s',s,'E_1 descending',list(map(int,coef)),'roots',roots)
    for p in (5,7):
        for b in (0,-4):
            for r in (1,2,3):
                for d in (p**r,-2*p**r,Q(p**r,3)):
                    hi,lo=[base(N,b+d)-base(N,b) for N in (p**r,p**(r-1))]
                    check(valuation(hi,p)==3*r and valuation(lo,p)==3*r-2
                          and valuation(hi-lo,p)==3*r-2,'perturbation')
                    counts[3]+=1
    print('ratios, scaled, halves, perturbations',counts,'PASS')

if __name__=='__main__':
    run()
