import sys, itertools
sys.path.insert(0,'.')
from laver import laver
def rank2(rows):
    rows=[r for r in rows if r]; rk=0
    piv={}
    for r in rows:
        while r:
            h=r.bit_length()-1
            if h in piv: r^=piv[h]
            else: piv[h]=r; rk+=1; break
    return rk
n=int(sys.argv[1]); N=1<<n; L=laver(n)
T=[[[1 if L[p+1][q+1]==r+1 else 0 for r in range(N)] for q in range(N)] for p in range(N)]
def slicebits(d,i):
    rows=[]
    for a in range(N):
        v=0
        for b in range(N):
            if d==0: e=T[i][a][b]
            elif d==1: e=T[a][i][b]
            else: e=T[a][b][i]
            if e: v|=1<<b
        rows.append(v)
    return rows
for d in range(3):
    S=[slicebits(d,i) for i in range(N)]
    elems=[]
    for mask in range(1,1<<N):
        M=[0]*N
        for i in range(N):
            if mask>>i&1:
                for a in range(N): M[a]^=S[i][a]
        elems.append((rank2(M),mask))
    elems.sort()
    basis=[];tot=0
    for rk,mask in elems:
        if rank2(basis+[mask])>len(basis):
            basis.append(mask); tot+=rk
            if len(basis)==N: break
    print("m=%d dir=%d F2 slice-basis min-sum=%d (META03 lower %d)"%(n,d,tot,2*N-n-1),flush=True)
