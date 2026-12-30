"""Exploration: does ground-state positivity w(A+[K,A])>=0, K=H-mu N, help?  Built on the prior run's python code."""
import sys,os;sys.path.insert(0,'search/prior');
which=sys.argv[1];sys.argv=['t1',which]
import build as Bd
from t1 import *
import run as Rn, ipm
from multiprocessing import Pool
MU=float(os.environ.get('MU','3.87'));gs=os.environ.get('GS','')
_L=None;_K=None
def Kcomm(o,mu,U=8):
    out=dict(comm(o,U));q=len(o[0])-len(o[1])
    if q: out[o]=out.get(o,0)-mu*q
    return out
def _r(i):
    di,s=dag(_L[i]);out=[]
    for j in range(len(_L)):
        acc={}
        for k,v in _K[j].items():
            for a,b in mul(di,k).items(): acc[a]=acc.get(a,0)+s*v*b
        for k,v in reduce_(acc).items(): out.append((i,j,k,v))
    return out
def pairsG(L):
    global _L,_K
    _L=L;_K=[Kcomm(o,MU) for o in L]
    with Pool(8) as p: res=p.map(_r,range(len(L)),chunksize=2)
    return [r for rr in res for r in rr]
def go2(spec,gspec,U=8):
    ix={ID:0};raw=[]
    for tag,sp_ in((0,spec),(1,gspec)):
        for name,L in sp_:
            T=spin_split(L,symm(L));n=len(L);r=[];c=[];v=[]
            if tag==0:
                for i,j,k,x in pairs(L):
                    a=ix.setdefault(k,len(ix));r.append(i*n+j);c.append(a);v.append(x)
                    if i!=j: r.append(j*n+i);c.append(a);v.append(x)
            else:
                for i,j,k,x in pairsG(L):
                    a=ix.setdefault(k,len(ix));r+= [i*n+j,j*n+i];c+=[a,a];v+=[x/2,x/2]
            raw.append((('G' if tag else '')+name,L,T,(np.array(r),np.array(c),np.array(v,float))))
            print(raw[-1][0],n,{k:t.shape[1] for k,t in T.items()},'classes',len(ix),flush=True)
    m=len(ix);out=[]
    for name,L,T,(r,c,v) in raw:
        n=len(L);B=sp.csr_matrix((v,(r,c)),shape=(n*n,m))
        for ir,t in T.items():
            nn=np.sqrt(np.asarray(t.multiply(t).sum(0)).ravel());tn=t@sp.diags(1/nn)
            out.append((name,ir,tn.shape[1],(sp.kron(tn,tn).T@B).tocsr()))
    rows=[];seen=set()
    for k in list(ix):
        if k==ID: continue
        for X in lower_preimages(k):
            q=reduce_(raise_(X))
            if not q or any(z not in ix for z in q): continue
            key=tuple(sorted(q.items()))
            if key not in seen: seen.add(key);rows.append(('S',X,q))
        q=reduce_(comm(k,U))
        if q and all(z in ix for z in q):
            key=tuple(sorted(q.items()))
            if key not in seen: seen.add(key);rows.append(('H',k,q))
    print('m',m,'rows',len(rows),'blocks',max(b[2] for b in out),sum(b[2] for b in out),flush=True)
    c,nd=objective(ix,U)
    fixed=bool(gspec)
    if fixed: c[nd]-=2*MU
    E,f=rows_to_E(ix,rows,nd,7/8)
    if fixed: E=sp.vstack([E[:1],E[2:]]).tocsr();f=np.r_[f[:1],f[2:]]
    keep,y0,N=eliminate(E,f)
    rb=[(a,b,k,(B@N).tocsr(),(B@y0).reshape(k,k)) for a,b,k,B in out]
    print('reduced',N.shape[1],flush=True)
    X,z=ipm.solve2(rb,N.T@c,c@y0,verbose=False)
    y=y0+N@z;val=c@y+(MU*7/8 if fixed else 0)
    print('RESULT',which,'GS',gs,'mu',MU if fixed else 'free','bound %.6f'%val,'density',2*y[nd],flush=True)
    return val,y,ix
if __name__=='__main__':
    spec=S[which]();sm=dict(spec)
    g=[]
    if gs:
        for tok in gs.split(','):       # e.g. m1:d5  sector:r2-of-one-body or  m1:full
            a,b=tok.split(':')
            if b=='full': g.append((a,sm[a]))
            elif a=='z0': g.append((a,basis('z0',star,star,disk(int(b)))[1:]))
            elif b.startswith('t'): g.append((a,small(disk(1),star1(0),disk(int(b[1:])),[])[0 if a=='m1' else 1][1]))
            else: g.append((a,[o for o in sm[a] if len(o[0])+len(o[1])==1 and max(sum(z*z for z in un(q)[:2]) for q in o[0]+o[1])<=int(b)]))
    go2(spec,g)
