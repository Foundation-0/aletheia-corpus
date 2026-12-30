import itertools, sys
sys.path.insert(0,'explore')
from laver import laver
def rank_mod(M, p):
    M=[row[:] for row in M]; r=0; rows=len(M); cols=len(M[0]) if M else 0
    for c in range(cols):
        piv=None
        for i in range(r,rows):
            if M[i][c]%p: piv=i;break
        if piv is None: continue
        M[r],M[piv]=M[piv],M[r]
        inv=pow(M[r][c],p-2,p)
        M[r]=[(x*inv)%p for x in M[r]]
        for i in range(rows):
            if i!=r and M[i][c]%p:
                f=M[i][c]; M[i]=[(a-f*b)%p for a,b in zip(M[i],M[r])]
        r+=1
    return r
n=int(sys.argv[1]) if len(sys.argv)>1 else 3
N=1<<n; L=laver(n)
T=[[[1 if L[p+1][q+1]==r+1 else 0 for r in range(N)] for q in range(N)] for p in range(N)]
def slices(d):
    out=[]
    for i in range(N):
        if d==0: out.append([[T[i][q][r] for r in range(N)] for q in range(N)])
        if d==1: out.append([[T[p][i][r] for r in range(N)] for p in range(N)])
        if d==2: out.append([[T[p][q][i] for q in range(N)] for p in range(N)])
    return out
for P in (2,3):
  for d in range(3):
    S=slices(d)
    flat=[[x for row in s for x in row] for s in S]
    dimspan=rank_mod(flat,P)
    # enumerate span elements (coeff vectors), compute ranks; greedy min basis
    elems=[]
    for coeffs in itertools.product(range(P), repeat=N):
        if not any(coeffs): continue
        # normalize: first nonzero =1 to avoid scalar multiples
        fnz=next(c for c in coeffs if c)
        if fnz!=1: continue
        M=[[sum(c*s[i][j] for c,s in zip(coeffs,S))%P for j in range(N)] for i in range(N)]
        elems.append((rank_mod(M,P),coeffs,M))
    elems.sort(key=lambda e:e[0])
    basis=[];tot=0
    for rk,co,M in elems:
        if rank_mod([list(b) for b in basis]+[list(co)],P)>len(basis):
            basis.append(co); tot+=rk
            if len(basis)==dimspan: break
    from collections import Counter
    print("p=%d dir=%d spandim=%d minsum=%d rankdist=%s"%(P,d,dimspan,tot,sorted(Counter(e[0] for e in elems).items())))
