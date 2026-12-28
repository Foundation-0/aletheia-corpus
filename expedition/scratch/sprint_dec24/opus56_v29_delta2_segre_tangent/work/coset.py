import sys, time
def load(path):
    toks=open(path).read().split()
    M,K,N,sym,kind,R,den=map(int,toks[:7]); pos=7
    A,B,C=M*K,K*N,M*N
    U=[];V=[];W=[]
    for r in range(R):
        U.append([int(x)%2 for x in toks[pos:pos+A]]); pos+=A
        V.append([int(x)%2 for x in toks[pos:pos+B]]); pos+=B
        W.append([int(x)%2 for x in toks[pos:pos+C]]); pos+=C
    return M,K,N,A,B,C,U,V,W
class Coset:
    def __init__(s,path):
        s.M,s.K,s.N,s.A,s.B,s.C,s.U,s.V,s.W=load(path)
        A,B,C=s.A,s.B,s.C
        s.idx=lambda i,j,k:(i*B+j)*C+k
        T=[0]*(A*B*C); F=[0]*(A*B*C)
        for i in range(s.M):
            for j in range(s.K):
                for l in range(s.N):
                    T[s.idx(i*s.K+j,j*s.N+l,i*s.N+l)]+=1
        for r in range(len(s.U)):
            for i in range(A):
                if s.U[r][i]:
                    for j in range(B):
                        if s.V[r][j]:
                            for k in range(C):
                                if s.W[r][k]: F[s.idx(i,j,k)]+=1
        b=0
        for x in range(A*B*C):
            if (F[x]-T[x])%2: raise SystemExit('not mod 2 decomposition')
            if ((F[x]-T[x])//2)%2: b|=1<<x
        s.b=b
        gens=[]
        for r in range(len(s.U)):
            u,v,w=s.U[r],s.V[r],s.W[r]
            for i in range(A): gens.append(s.ten([int(x==i) for x in range(A)],v,w))
            for j in range(B): gens.append(s.ten(u,[int(x==j) for x in range(B)],w))
            for k in range(C): gens.append(s.ten(u,v,[int(x==k) for x in range(C)]))
        s.piv={}  # RREF: pivot bit -> vector
        s.pivmask=0
        for g in gens: s.insert(g)
    def ten(s,u,v,w):
        x=0
        for i in range(s.A):
            if u[i]:
                for j in range(s.B):
                    if v[j]:
                        for k in range(s.C):
                            if w[k]: x|=1<<s.idx(i,j,k)
        return x
    def canon(s,x):
        y=x; m=x&s.pivmask
        while m:
            p=m.bit_length()-1; m&=~(1<<p)
            y^=s.piv[p]
        return y
    def insert(s,g):
        g=s.canon(g)
        if not g: return False
        p=g.bit_length()-1
        # eliminate p from existing basis vectors
        for q in list(s.piv):
            if (s.piv[q]>>p)&1: s.piv[q]^=g
        s.piv[p]=g
        # g may contain other pivot bits? canon cleared them, fine
        s.pivmask|=(1<<p)
        return True
def solve(vecs,target):
    """solve sum x_m vecs[m] = target over F2. returns (particular, kernel list) as int bitmasks over m, or None"""
    piv={}  # pivot -> (vec, comb)
    kern=[]
    for m,v in enumerate(vecs):
        c=1<<m
        while v:
            p=v.bit_length()-1
            if p in piv:
                pv,pc=piv[p]; v^=pv; c^=pc
            else:
                piv[p]=(v,c); break
        if not v: kern.append(c)
    t=target; c=0
    while t:
        p=t.bit_length()-1
        if p not in piv: return None
        pv,pc=piv[p]; t^=pv; c^=pc
    return c,kern
if __name__=='__main__':
    t0=time.time()
    S=Coset(sys.argv[1])
    print('rank W',len(S.piv),'quotient dim',S.A*S.B*S.C-len(S.piv),'time',round(time.time()-t0,1))
