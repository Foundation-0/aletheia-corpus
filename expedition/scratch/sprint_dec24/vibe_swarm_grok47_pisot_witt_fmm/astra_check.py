"""Independent contraction of AlphaTensor dual certificates, Strassen-square ghost."""
from astra_walsh import *

def dual(full):
    terms=alpha(4)
    path=root/('astra_alpha4_'+('full' if full else 'sign')+'_4.cert')
    indices=list(map(int,path.read_text().split()))
    # Direct contraction on all permitted coefficients, no gauge or elimination.
    count=Counter();rhs=0
    for k in indices:
        assert 0<=k<4096
        p=(k//256,k//16%16,k%16)
        a,b,c=p
        target=int(a%4==b//4 and c==a//4*4+b%4)
        val=0
        for h,term in enumerate(terms):
            active=[i in v for i,v in zip(p,term)]
            val+=all(active)
            for t in range(3):
                if (full or active[t]) and active[t-1] and active[t-2]:
                    count[h,t,p[t]]+=1
        assert (val-target)%2==0
        rhs+=(val-target)//2
    assert rhs%2 and all(x%2==0 for x in count.values())
    print('dual verified',path.name,len(indices),'rhs sum',rhs)

def extract():
    terms=next(A for name,n,A in cases() if name=='strassen2')
    T=[int(a%4==b//4 and c==a//4*4+b%4) for a,b,c in product(range(16),repeat=3)]
    M=[];S=[[] for _ in T];J=[0]*4096;num=0
    for h,term in enumerate(terms):
        B=[]
        for t,d in enumerate(term):
            R={}
            for i in sorted(d):
                if t==2 or i!=min(d):
                    num+=1;R[i]=1<<num
                else:R[i]=0
            B.append(R)
            for a,b,c in product(*(range(16) if j==t else v for j,v in enumerate(term))):
                J[256*a+16*b+c]^=1<<(1+48*h+16*t+(a,b,c)[t])
        M.append(B)
        for a,b,c in product(*term):
            S[256*a+16*b+c].append(B[0][a]^B[1][b]^B[2][c])
    rows=[reduce(xor,v,(len(v)//2)&1) for v in S]
    rank,X,_=solve(rows,num)
    assert (num,rank)==(334,289)
    for idx,(v,t) in enumerate(zip(S,T)):
        F=Counter({0:-t})
        for u in v:
            a=reduce(xor,(X[i] for i in bits(u)),0)
            F[a>>1]+=1-2*(a&1)
        if any(F.values()):break
    assert any(F.values())
    y=0
    for i in range(num):
        for b in (0,1):
            G=Counter()
            for k,w in F.items():G[k>>1]+=w*(-1)**(b*(k&1))
            if any(G.values()):F=G;y|=b<<i;break
    x=sum((((u&((y<<1)|1)).bit_count()&1)<<j) for j,u in enumerate(X))
    assert all((u&x).bit_count()%2==0 for u in rows)
    V=[[[(-1)**bool(x&vec[i]) if i in vec else 0 for i in range(16)] for vec in term] for term in M]
    def errors():
        E=[-t for t in T]
        for U,B,W in V:
            for a,b,c in product(*([i for i,w in enumerate(vec) if w] for vec in (U,B,W))):
                E[256*a+16*b+c]+=U[a]*B[b]*W[c]
        return E
    E=errors()
    assert E[idx]==F[0]!=0 and all(e%4==0 for e in E)
    print('rank49 signed ghost',hex(x>>1),dict(Counter(E)),'cell',(idx//256,idx//16%16,idx%16),E[idx])
    (root/'astra_rank49_ghost.json').write_text(str(V)+'\n')
    rank,Y,z=solve([j^((e//4)&1) for j,e in zip(J,E)],2352)
    if z:
        print('mod8 impossible from this signing',rank,z.bit_count())
        (root/'astra_rank49_mod8.cert').write_text(' '.join(str(i) for i in bits(z))+'\n')
    else:
        for i,u in enumerate(Y[1:]):
            if u&1:V[i//48][i//16%3][i%16]+=4
        E=errors()
        assert all(e%8==0 for e in E)
        print('mod8 possible from this signing',rank,dict(Counter(E)))
        (root/'astra_rank49_mod8.json').write_text(str(V)+'\n')

if __name__=='__main__':
    dual(False);dual(True);extract()
