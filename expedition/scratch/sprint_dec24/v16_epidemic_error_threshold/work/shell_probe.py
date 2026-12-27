from math import comb
def M(L,q):
    # M[t][s]
    out=[[0.0]*(L+1) for _ in range(L+1)]
    for s in range(L+1):
        for t in range(L+1):
            v=0
            for a in range(max(0,t-(L-s)),min(s,t)+1):
                b=t-a
                v+=comb(s,a)*q**a*(1-q)**(s-a)*comb(L-s,b)*(1-q)**b*q**(L-s-b)
            out[t][s]=v
    return out
def eq(L,q,A0,A1,n=4000):
    m=M(L,q); x=[1.0]+[0]*L
    for _ in range(n):
        y=[sum(m[k][s]*(A0 if s==0 else A1)*x[s] for s in range(L+1)) for k in range(L+1)]
        S=sum(y); x=[v/S for v in y]
    return x
def env(L,q,A0,A1,m):
    mm=M(L,q); P=[[mm[k][s]*(A0/A1 if s==0 else 1) for s in range(m)] for k in range(m)]
    beta=[max(mm[k][s] for s in range(m,L+1)) for k in range(m)]
    X=[0.0]*m
    for _ in range(20000):
        X=[sum(P[k][s]*X[s] for s in range(m))+beta[k] for k in range(m)]
        if X[0]>10: return None
    return X
for L,A0,A1,es in [(20,10,1,[.10,.11,.12,.13,.15]),(12,4,1,[.10,.11,.12,.13,.15]),(30,8,1,[.06,.07,.08]),(40,10,1,[.05,.055,.06,.07])]:
    for e in es:
        q=1-e; x=eq(L,q,A0,A1,1500)
        print(L,A0,e,'Qs',q**L*A0/A1,'x*',(q**L*A0-A1)/(A0-A1),'x0',x[0],'env',[ (lambda X: None if X is None else X[0])(env(L,q,A0,A1,m)) for m in (1,2,3,4,5,6)], 2.0**-L)
