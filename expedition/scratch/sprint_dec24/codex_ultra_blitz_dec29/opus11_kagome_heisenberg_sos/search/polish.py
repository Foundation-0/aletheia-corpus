import sys;sys.path.insert(0,'search')
from ent3 import *
nm,tm,fl=sys.argv[1],float(sys.argv[2]),float(sys.argv[3])
W=pickle.load(open(f'search/w_{nm}.pkl','rb'));s=Ent2(W['C'],0);s.w=W['w'];b=W['b']
for (p,q),z in zip(W['ov'],W['Z']):s.ov.append(s.mk(dict(zip(p,q))));s.Z.append(z)
K=None;L=W['L'];s.L={r:np.zeros_like(L[r]) for r in L};Q0=s.expo(b);t0=time.time();best=-9;kap=0.
while time.time()-t0<tm:
    LL=s.emb(s.n-1,L);ev={S:sl.eigh(Q0[S]+LL[S],check_finite=False) for S in s.S};R={S:(v*np.exp(w))@v.T for S,(w,v) in ev.items()};M=s.ptr(s.n-1,R);lam=0
    for r in M:E=fun(L[r],lambda w:np.exp(-w/2));lam=max(lam,sl.eigvalsh(E@M[r]@E)[-1])
    bd=-np.log(lam)/b;tr=sum((r+1)*np.trace(M[r]) for r in M);print('t %.0f bound %.7f'%(time.time()-t0,bd),flush=True)
    if bd>best:best=bd;pickle.dump(dict(W,L={r:L[r].copy() for r in L},bound=bd),open(f'search/p_{nm}.pkl','wb'))
    L={r:fun(M[r]/tr,lambda w:np.log(np.maximum(w,0)+fl)) for r in M}
print('POLISHED',best)
