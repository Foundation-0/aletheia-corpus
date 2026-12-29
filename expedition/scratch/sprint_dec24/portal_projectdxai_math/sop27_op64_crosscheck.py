#!/usr/bin/env python3
"""Independent re-derivation for the witnesses: W_{<=k} = span of ker(S|_A) over ALL |A|=k+1
(no circuit test), claw number via flats enumeration (closure of every subset). Exact F_p."""
import itertools, json, sys
def rref_rank(rows, p):
    rows=[r[:] for r in rows]; rk=0; n=len(rows[0]) if rows else 0
    for c in range(n):
        piv=next((i for i in range(rk,len(rows)) if rows[i][c]%p),None)
        if piv is None: continue
        rows[rk],rows[piv]=rows[piv],rows[rk]; inv=pow(rows[rk][c],p-2,p); rows[rk]=[x*inv%p for x in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]%p:
                f=rows[i][c]; rows[i]=[(a-f*b)%p for a,b in zip(rows[i],rows[rk])]
        rk+=1
    return rk
def kernel_basis(cols, p):
    n=len(cols); R=len(cols[0]); M=[[cols[j][i]%p for j in range(n)] for i in range(R)]
    piv=[]; rk=0
    for c in range(n):
        q=next((i for i in range(rk,R) if M[i][c]),None)
        if q is None: continue
        M[rk],M[q]=M[q],M[rk]; inv=pow(M[rk][c],p-2,p); M[rk]=[x*inv%p for x in M[rk]]
        for i in range(R):
            if i!=rk and M[i][c]: f=M[i][c]; M[i]=[(a-f*b)%p for a,b in zip(M[i],M[rk])]
        piv.append(c); rk+=1
    out=[]
    for f in [c for c in range(n) if c not in piv]:
        v=[0]*n; v[f]=1
        for i,c in enumerate(piv): v[c]=(-M[i][f])%p
        out.append(v)
    return out
def check(S,p,r):
    m=len(S); R=rref_rank(S,p); b={}
    for k in range(1,R+1):
        W=[]
        for A in itertools.combinations(range(m),k+1):
            for v in kernel_basis([S[i] for i in A],p):
                full=[0]*m
                for j,i in enumerate(A): full[i]=v[j]
                W.append(full)
        b[k]=m-(rref_rank(W,p) if W else 0)
    rk=lambda A: rref_rank([S[i] for i in A],p) if A else 0
    dcl=0
    for size in range(1,R+1):
        for A in itertools.combinations(range(m),size):
            if rk(A)==size and all(rk(A+(e,))>size for e in range(m) if e not in A): dcl=size; break
    phi=sum(max(0,2*r-b[k]) for k in range(1,R))
    return dict(R=R,m=m,bstar=[b[k] for k in range(1,R+1)],dcl=dcl,phi=phi,margin_s1_eq_dcl=phi-r*max(0,r-dcl),margin_s1_eq_dcl_plus1=phi-r*max(0,r-dcl-1))
W={}
# r=2: U_{2,6} over F_7
W["U26_F7"]=(7,2,[[1,i] for i in range(6)])
# r=3: AG(2,3) = affine plane points (1,x,y) over F_3
W["AG23_F3"]=(3,3,[[1,x,y] for x in range(3) for y in range(3)])
for f in sys.argv[1:]:
    line=[l for l in open(f) if l.startswith("FINAL")]
    if line:
        d=json.loads(line[-1][6:]); W[f]=(d["p"],d["r"],d["witness"])
for name,(p,r,S) in W.items():
    print(name, "F_%d r=%d"%(p,r), json.dumps(check(S,p,r)), "S=",S if len(S)<=12 else "...")
