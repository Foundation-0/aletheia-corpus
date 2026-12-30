"""Exact rational Phase-1 simplex (Bland) for feasibility of
   x>=0, rows (coeffs, sense in {'<=','>=','='}, rhs). Returns ('feasible', x) or ('infeasible', duals)."""
from fractions import Fraction as F
from math import comb
def kraw(q,n):
    K=[[0]*(n+1) for _ in range(n+1)]
    for j in range(n+1):
        for x in range(n+1):
            K[j][x]=sum((-1)**i*(q-1)**(j-i)*comb(x,i)*comb(n-x,j-i) for i in range(j+1))
    return K
def solve(nv, rows):
    m=len(rows)
    # standardize: each row -> a.x + s*slack = b with b>=0, artificial
    ncols=nv
    slack_idx=[]
    for (a,s,b) in rows:
        if s=='=': slack_idx.append(None)
        else: slack_idx.append(ncols); ncols+=1
    art0=ncols; ncols+=m
    T=[]; sign=[]
    for i,(a,s,b) in enumerate(rows):
        r=[F(0)]*(ncols+1)
        for j,v in a.items(): r[j]=F(v)
        if s=='<=': r[slack_idx[i]]=F(1)
        elif s=='>=': r[slack_idx[i]]=F(-1)
        r[ncols]=F(b)
        g=1
        if r[ncols]<0:
            r=[-v for v in r]; g=-1
        r[art0+i]=F(1)
        T.append(r); sign.append(g)
    basis=[art0+i for i in range(m)]
    cost=[F(0)]*ncols
    for i in range(m): cost[art0+i]=F(1)   # minimize sum art
    while True:
        # reduced costs
        cb=[cost[b] for b in basis]
        ent=-1
        for j in range(ncols):
            if j in basis: continue
            rc=cost[j]-sum(cb[i]*T[i][j] for i in range(m) if T[i][j]!=0)
            if rc<0: ent=j; break
        if ent<0: break
        best=None; lv=-1
        for i in range(m):
            a=T[i][ent]
            if a>0:
                ratio=T[i][ncols]/a
                if best is None or ratio<best or (ratio==best and basis[i]<basis[lv]):
                    best=ratio; lv=i
        piv=T[lv][ent]
        T[lv]=[v/piv for v in T[lv]]
        for i in range(m):
            if i!=lv and T[i][ent]!=0:
                f=T[i][ent]; Ti=T[i]; Tl=T[lv]
                T[i]=[Ti[j]-f*Tl[j] for j in range(ncols+1)]
        basis[lv]=ent
    val=sum(cost[basis[i]]*T[i][ncols] for i in range(m))
    if val==0:
        x=[F(0)]*nv
        for i,b in enumerate(basis):
            if b<nv: x[b]=T[i][ncols]
        return 'feasible',x
    # duals: y_i = cb B^-1 e_i ; B^-1 column i = T[:,art0+i]
    cb=[cost[b] for b in basis]
    y=[sum(cb[r]*T[r][art0+i] for r in range(m))*sign[i] for i in range(m)]
    return 'infeasible',y
