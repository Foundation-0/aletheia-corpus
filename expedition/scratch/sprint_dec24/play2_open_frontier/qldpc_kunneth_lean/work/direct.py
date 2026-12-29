# Independent elimination over GF(2): no gcd formula and no Lean.
# Conventions copied from the Lean definitions: circ(a)[i][j] = a_{i-j}, lpX, lpZ, adjoint.
import sys
def rank(rows):          # rows are integers
    piv={}
    for x in rows:
        while x:
            h=x.bit_length()
            if h in piv: x^=piv[h]
            else: piv[h]=x; break
    return len(piv)
def expand(M,L):         # M[i][j] = exponent set
    out=[]
    for row in M:
        for r in range(L):
            x=0
            for c,s in enumerate(row):
                for e in s: x^=1<<(c*L+(r-e)%L)
            out.append(x)
    return out
def adj(M,L): return [[{(-e)%L for e in M[i][j]} for i in range(len(M))] for j in range(len(M[0]))]
def tr(M): return [list(c) for c in zip(*M)]
def lp(A,B,L):           # rows (i,k); columns inl (j,k), inr (i,l)
    m,n,mb,nb=len(A),len(A[0]),len(B),len(B[0]); As,Bs=adj(A,L),adj(B,L); off=n*mb
    def mk(ents):
        row=[set() for _ in range(n*mb+m*nb)]
        for c,s in ents: row[c]=s
        return row
    X=[mk([(j*mb+k,A[i][j]) for j in range(n)]+[(off+i*nb+l,B[k][l]) for l in range(nb)]) for i in range(m) for k in range(mb)]
    Z=[mk([(j*mb+k,Bs[l][k]) for k in range(mb)]+[(off+i*nb+l,As[j][i]) for i in range(m)]) for j in range(n) for l in range(nb)]
    return expand(X,L),expand(Z,L)
def orth(X,Z): return all((x&z).bit_count()%2==0 for x in X for z in Z)
def two_block(L,a,b): return lp([[a]],[[b]],L)
def layer(w,m=20,p=41):
    F=[[set() for _ in range(m)] for _ in range(m)]
    for i in range(m):
        a=pow(13,i,p); F[i][i]={a,p-a}|({0} if w==8 else set()); F[i][(i+1)%m]=F[i][(i+1)%m]^{0}
    return F
def check(P):
    for t,L,a,b in(('gb127',127,{0,15,20,28,66},{0,58,59,100,121}),('gb63',63,{0,1,14,16,22},{0,3,13,20,42}),
                   ('gb12',12,{0,1,2,3},{0,2}),('gb7',7,{0,1,3},{0,2,3})):
        X,Z=two_block(L,a,b); x,z=rank(X),rank(Z); assert orth(X,Z) and 2*L-x-z==P[t,'k'],t
        if (t,'rank_X') in P: assert (x,z)==(P[t,'rank_X'],P[t,'rank_Z']),t
        print(t,'direct elimination: ranks',x,z,'k',2*L-x-z)
    for q,a in(('Ka',{0,1,3}),('Kb',{0,2,3})): assert 7-rank(expand([[a]],7))==P['gb7',q]==3
    D=[[{0,1},set()],[set(),{0,1}]]; assert 6-rank(expand(D,3))==P['d3','K']
    X,Z=lp(D,D,3); k=24-rank(X)-rank(Z); assert orth(X,Z) and k==P['d3','k']; print('d3 direct elimination: k',k)
    for w in(6,8):
        n=820; K=n-rank(expand(layer(w),41)); assert K==P[f'w{w}','K']
        assert 2*K*K==P[f'w{w}','k'] and 2*K==P[f'l{w}','k']
        assert n*n-K*K==P[f'w{w}','rank_X']==P[f'w{w}','rank_Z']
        assert 16400-K==P[f'l{w}','rank_X']==P[f'l{w}','rank_Z']
        print(f'w{w} factor direct elimination: K',K)
if __name__=='__main__':
    w,side=int(sys.argv[1]),sys.argv[2]; F=layer(w)
    M=lp(F,tr(F),41)['XZ'.index(side)]; print('lifted',w,side,'size',len(M),'rank',rank(M),flush=True)
