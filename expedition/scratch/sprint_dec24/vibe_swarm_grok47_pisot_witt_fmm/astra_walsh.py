"""Fixed signs, Walsh test and unrestricted 2-adic lifting, Python standard library.
Input astra_f2.npz from https://raw.githubusercontent.com/google-deepmind/alphatensor/main/algorithms/factorizations_f2.npz
Only numeric arrays read, no pickle. Coordinates of the output are transposed.
"""
import ast,zipfile,struct,runpy
from itertools import product
from collections import Counter
from functools import reduce
from operator import xor
from pathlib import Path
import astra_ghost as g
root=Path(__file__).resolve().parent

def alpha(n):
    with zipfile.ZipFile(root/'astra_f2.npz') as z:b=z.read(f'{n},{n},{n}.npy')
    offset=10+int.from_bytes(b[8:10],'little')
    info=ast.literal_eval(b[10:offset].decode())
    m=n*n
    assert info['descr']=='<i8' and not info['fortran_order'] and info['shape'][:2]==(3,m)
    r=info['shape'][2]
    X=struct.unpack('<'+'q'*(3*m*r),b[offset:])
    assert set(X)=={0,1}
    return [tuple({i if t<2 else i%n*n+i//n:1 for i in range(m) if X[(t*m+i)*r+h]} for t in range(3)) for h in range(r)]

def bits(u):
    while u:
        b=u&-u;yield b.bit_length()-1;u^=b

def solve(rows,N):
    # rhs bit zero. Keep row combinations to certify any obstruction.
    P={};Z=[]
    for k,u in enumerate(rows):
        v=1<<k
        while u>1 and (h:=u.bit_length()-1) in P:
            a,b=P[h];u^=a;v^=b
        if u>1:P[u.bit_length()-1]=u,v
        if u==1:Z.append(v)
    if Z:
        v=min(Z,key=int.bit_count)
        assert reduce(xor,(rows[i] for i in bits(v)))==1
        return len(P),None,v
    X=[1]+[1<<i for i in range(1,N+1)]
    for h in sorted(P):
        X[h]=reduce(xor,(X[j] for j in bits(P[h][0]^(1<<h))),0)
    return len(P),X,None

def test(name,n,terms,full):
    m=n*n;cells=list(product(range(m),repeat=3))
    T=[int(a%n==b//n and c==a//n*n+b%n) for a,b,c in cells]
    masks=[];R=[0]*len(T);S=[[] for _ in T];coords=[]
    for h,term in enumerate(terms):
        M=[]
        for t in range(3):
            row=[]
            for i in range(m):
                if full or i in term[t] and (t==2 or i!=min(term[t])):
                    coords.append((h,t,i));row.append(1<<len(coords))
                else:row.append(0)
            M.append(row)
        masks.append(M)
        for pos in product(*term):
            a,b,c=pos;S[(a*m+b)*m+c].append(M[0][a]^M[1][b]^M[2][c])
        for t in range(3):
            indices=[range(m) if i==t else term[i] for i in range(3)]
            for a,b,c in product(*indices):R[(a*m+b)*m+c]^=M[t][(a,b,c)[t]]
    N=len(coords)
    F=[[[int(i in vec) for i in range(m)] for vec in term] for term in terms]
    def residual():
        E=[-t for t in T]
        for term in F:
            U,V,W=term
            for a,b,c in product(*([i for i,v in enumerate(vec) if v] for vec in term)):
                E[(a*m+b)*m+c]+=U[a]*V[b]*W[c]
        return E
    E=residual()
    assert all(e==len(s)-t and e%2==0 for e,s,t in zip(E,S,T))
    for step in ([2,4] if full else [2]):
        rows=[a^((e//step)&1) for a,e in zip(R,E)]
        rank,X,z=solve(rows,N)
        print(name,len(terms),'full' if full else 'sign','mod',2*step,'N rank null',N,rank,N-rank,end=' ')
        if X is None:
            print('impossible, certificate size',z.bit_count())
            (root/f'astra_{name}_{"full" if full else "sign"}_{2*step}.cert').write_text(' '.join(str(i) for i in bits(z))+'\n')
            return
        if not full:
            bad=[]
            for cell,v,t in zip(cells,S,T):
                if len(v)<3: continue
                freq=Counter({0:-t})
                for u in v:
                    a=reduce(xor,(X[i] for i in bits(u)),0)
                    freq[a>>1]+=1-2*(a&1)
                if any(freq.values()):bad.append(cell)
            print('ghost-capable cells',len(bad),end=' ')
        x=sum((a&1)<<i for i,a in enumerate(X))
        assert all((r&x).bit_count()%2==0 for r in rows)
        for i,(h,t,j) in enumerate(coords,1):
            if x>>i&1:F[h][t][j]+=step if F[h][t][j]<=0 else -step
        E=residual()
        assert all(e%(step*2)==0 for e in E)
        print('residual histogram',dict(Counter(E)))
        if full and name.startswith('alpha'):
            (root/f'astra_{name}_mod{2*step}.json').write_text(str(F)+'\n')
def cases():
    yield 'alpha4',4,alpha(4)
    yield 'alpha3',3,alpha(3)
    yield 'strassen',2,g.S
    L=runpy.run_path(str(root.parent/'unseen_path_ring_lpi481/skeptic_counter_round3.py'))['laderman_23']()
    yield 'laderman',3,g.sparse(*zip(*L))
    def join(i,j):return 4*(2*(i//2)+j//2)+2*(i%2)+j%2
    yield 'strassen2',4,[tuple({join(i,j):1 for i in u for j in v} for u,v in zip(a,b)) for a,b in product(g.S,repeat=2)]
    yield 'ghost26',3,g.three(True)
    yield 'ghost50',4,g.four(True)
if __name__=='__main__':
    for name,n,terms in cases():
        for full in (False,True):test(name,n,terms,full)
