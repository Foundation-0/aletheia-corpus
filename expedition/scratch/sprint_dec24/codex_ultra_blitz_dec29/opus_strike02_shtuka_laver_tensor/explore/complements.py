import itertools, sys
sys.path.insert(0,'explore')
from laver import laver
n=3; N=8; L=laver(n)
P=2
# B-slices: Nq[p][r] = [p*q=r], index 0..7 for labels 1..8
Nq=[[[1 if L[p+1][q+1]==r+1 else 0 for r in range(N)] for p in range(N)] for q in range(N)]
def matmul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(N))%P for j in range(N)] for i in range(N)]
def madd(A,B): return [[(a+b)%P for a,b in zip(r,s)] for r,s in zip(A,B)]
def comb(y): 
    M=[[0]*N for _ in range(N)]
    for q in range(N):
        if y[q]%P: M=madd(M,[[ (y[q]*x)%P for x in r] for r in Nq[q]])
    return M
def inv(A):
    M=[A[i][:]+[1 if i==j else 0 for j in range(N)] for i in range(N)]
    for c in range(N):
        piv=next((i for i in range(c,N) if M[i][c]%P),None)
        if piv is None: return None
        M[c],M[piv]=M[piv],M[c]
        iv=pow(M[c][c],P-2,P); M[c]=[(x*iv)%P for x in M[c]]
        for i in range(N):
            if i!=c and M[i][c]%P:
                f=M[i][c]; M[i]=[(a-f*b)%P for a,b in zip(M[i],M[c])]
    return [r[N:] for r in M]
# U basis: kernel of D. D conditions: y1=0, y1+y5=0, y1+y3+y5+y7=0, sum=0 (labels 1-based)
def inU(y):
    return y[0]%P==0 and (y[0]+y[4])%P==0 and (y[0]+y[2]+y[4]+y[6])%P==0 and sum(y)%P==0
# a fixed complement W0 spanned by e1, e5, e3, e2 (0-based 0,4,2,1)? check D restricted is iso
W0=[[1 if i==k else 0 for i in range(N)] for k in (0,4,2,1)]
Ubasis=[]
for y in itertools.product(range(P),repeat=N):
    if any(y) and inU(y): Ubasis.append(list(y))
# extract basis of U
def rank_rows(R):
    R=[r[:] for r in R]; rk=0
    for c in range(N):
        piv=next((i for i in range(rk,len(R)) if R[i][c]%P),None)
        if piv is None: continue
        R[rk],R[piv]=R[piv],R[rk]
        for i in range(len(R)):
            if i!=rk and R[i][c]%P:
                f=R[i][c]*pow(R[rk][c],P-2,P); R[i]=[(a-f*b)%P for a,b in zip(R[i],R[rk])]
        rk+=1
    return rk
B=[]
for y in Ubasis:
    if rank_rows(B+[y])>len(B): B.append(y)
    if len(B)==4: break
Ubasis=B
assert rank_rows(W0+Ubasis)==8
def simdiag(mats):
    # mats: list of 4 matrices spanning T(X); find invertible combo
    for co in itertools.product(range(P),repeat=len(mats)):
        A=[[0]*N for _ in range(N)]
        for c,M in zip(co,mats):
            if c: A=madd(A,[[ (c*x)%P for x in r] for r in M])
        Ai=inv(A)
        if Ai is not None: break
    else:
        return None
    Cs=[matmul(Ai,M) for M in mats]
    for C in Cs:
        if matmul(C,C)!=C: return False  # over F2 diagonalizable iff idempotent
    for C in Cs:
        for D in Cs:
            if matmul(C,D)!=matmul(D,C): return False
    return True
count=0; bad=[]
for phi in []:
    X=[]
    for k in range(4):
        y=W0[k][:]
        for j in range(4):
            if phi[4*k+j]: y=[(a+phi[4*k+j]*b)%P for a,b in zip(y,Ubasis[j])]
        X.append(y)
    mats=[comb(y) for y in X]
    r=simdiag(mats)
    if r: bad.append(phi)
    count+=1
print("complements",count,"simultaneously diagonalizable:",len(bad))
print(bad[:5])

def mrank(M):
    return rank_rows([r[:] for r in M])
print("U basis",Ubasis)
for co in itertools.product(range(P),repeat=4):
    if not any(co): continue
    y=[0]*N
    for c,b in zip(co,Ubasis):
        if c: y=[(a+c*x)%P for a,x in zip(y,b)]
    print(co,y,"rank",mrank(comb(y)))
