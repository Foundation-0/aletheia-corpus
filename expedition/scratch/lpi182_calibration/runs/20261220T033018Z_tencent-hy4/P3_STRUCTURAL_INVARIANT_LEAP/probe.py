from fractions import Fraction

# polynomials as lists of ints, ascending powers of n
def padd(A,B):
    L=[0]*max(len(A),len(B))
    for i,x in enumerate(A): L[i]+=x
    for i,x in enumerate(B): L[i]+=x
    return L
def pmul(A,B):
    R=[0]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B):
            R[i+j]+=x*y
    return R
def pscale(A,k): return [k*x for x in A]
def ppow(A,e):
    R=[1]
    for _ in range(e): R=pmul(R,A)
    return R
def peval(A,n):
    return sum(x*n**i for i,x in enumerate(A))

n=[0,1]
a=[2]
b=padd(ppow(n,2),pscale(n,2))
b=padd(b,[-1])
c=padd(pscale(n,-1),[-1])

det_un = padd(padd(ppow(a,3),ppow(b,3)),ppow(c,3))
det_un = padd(det_un, pscale(pmul(pmul(a,b),c),-3))
print('b =',b,'c =',c)
print('det_un =',det_un)

den = ppow(pmul(n,padd(n,[3])),3)
print('den =',den)

def pmulfr(A,B): return pmul(A,B)
# factor det_un over rationals: find integer roots by testing divisors of constant/leading
# use simple trial: Newton-like factorization via rational roots
def roots_int(A):
    # A ascending; find integer roots r s.t. peval(A,r)==0
    if not A: return []
    lead=A[-1]; const=A[0]
    cand=set()
    if const==0: cand.add(0)
    for d in range(1,abs(lead)+1):
        if abs(lead)%d==0:
            for s in (1,-1):
                cand.add(s*d)
    # also try rational roots p/q with p|const, q|lead
    if const!=0:
        for q in range(1,abs(lead)+1):
            if abs(lead)%q: continue
            for p in range(1,abs(const)+1):
                if abs(const)%p: continue
                for s in (1,-1):
                    cand.add(Fraction(s*p,q))
    return [r for r in sorted(cand,key=lambda z:float(z)) if peval(A,r)==0]
print('roots of det_un:',roots_int(det_un))

# exact determinant check via Fraction for several n
def detM_exact(k):
    M=[[Fraction(2,k*(k+3)),Fraction(k*k+2*k-1,k*(k+3)),Fraction(-(k+1),k*(k+3))],
       [Fraction(-(k+1),k*(k+3)),Fraction(2,k*(k+3)),Fraction(k*k+2*k-1,k*(k+3))],
       [Fraction(k*k+2*k-1,k*(k+3)),Fraction(-(k+1),k*(k+3)),Fraction(2,k*(k+3))]]
    # 3x3 det
    return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])
           -M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
           +M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
for k in [1,2,3,50,77,123,500]:
    d=detM_exact(k)
    f=Fraction(peval(det_un,k),peval(den,k))
    tr=Fraction(6,k*(k+3))
    print(k,'det=',d,'formula=',f,'ok=',d==f,'tr=',tr)
