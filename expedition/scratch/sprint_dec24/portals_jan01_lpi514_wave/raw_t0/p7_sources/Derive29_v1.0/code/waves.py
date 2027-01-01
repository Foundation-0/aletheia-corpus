"""Do three natural waves on a piece of a line give the five numbers of K?  Families of functions with at most two free numbers; K = -1/2 + ends, for every order of Gram-Schmidt and for eigenfunctions."""
import numpy as np, json, itertools, sys; np.seterr(all="ignore")
from scipy.optimize import minimize
J=json.load(open('kdata.json'))['all']; x0=np.array(J['x']); CI=np.linalg.inv(np.array(J['C'])); 
xg,wg=np.polynomial.legendre.leggauss(160)
def five(A):     # A = K+1/2 (order: families 1,2,3) -> W,H,c1,c3,s2 with s1=0
    c=A[:,0]/A[0,0]; T=A-A[0,0]*np.outer(c,c); W=A[0,0]*c[1]**2; c=c/c[1]; H=T[2,2]; s=T[:,2]/H; return np.array([W,H,c[0],c[2],s[1]])
def chi(A):
    b=1e9,None
    for p in itertools.permutations(range(3)):
        P=A[np.ix_(p,p)]
        for sg in((1,1,1),(1,-1,1),(1,1,-1),(-1,1,1)):
            Q=P*np.outer(sg,sg)
            with np.errstate(all='ignore'): y=five(Q)
            if not np.all(np.isfinite(y)): continue
            d=np.log(np.abs(y)/x0) if np.all(y>0) else np.full(5,9.); q=float((d/0.01)@(d/0.01))     # distance in per cent, all five alike
            if q<b[0]: b=(q,(p,y))
    return b
def A_of(fs,a,l,order):      # fs: list of functions, orthonormalized in the given order on (-a,l)
    x=(l-a)/2+(l+a)/2*xg; w=wg*(l+a)/2; F=np.array([f(x) for f in fs]); E1=np.array([f(np.array([l]))[0] for f in fs]); E2=np.array([f(np.array([-a]))[0] for f in fs])
    G=(F*w)@F.T; n=3
    if order=='L': w_,U=np.linalg.eigh(G); T=U@np.diag(w_**-.5)@U.T
    else: o=list(order); T=np.zeros((3,3)); L=np.linalg.inv(np.linalg.cholesky(G[np.ix_(o,o)])); T[np.ix_(o,o)]=L
    u,v=T@E1,T@E2; return l/2*np.outer(u,u)+a/2*np.outer(v,v)
FAM={'exp(m k x)':lambda k,g:[lambda x,m=m:np.exp(m*k*x) for m in(2,1,0)],'x^m exp(k x)':lambda k,g:[lambda x,m=m:x**m*np.exp(k*x) for m in(2,1,0)],'x^m gauss':lambda k,g:[lambda x,m=m:x**m*np.exp(k*x*x) for m in(2,1,0)],
 'exp(k1 x),exp(k2 x),1':lambda k,g:[lambda x:np.exp(k*x),lambda x:np.exp(g*x),lambda x:1+0*x],'cos':lambda k,g:[lambda x,m=m:np.cos(m*k*x+g) for m in(2,1,0)],'exp(+kx),exp(-gx),1':lambda k,g:[lambda x:np.exp(k*x),lambda x:np.exp(-g*x),lambda x:1+0*x],'edge pair + x':lambda k,g:[lambda x:np.exp(k*x),lambda x:np.exp(-g*x),lambda x:x]}
rng=np.random.default_rng(0); res=[]
for n,f in FAM.items():
    for order in('L',)+tuple(itertools.permutations(range(3))):
        best=(1e9,)
        def F(q):
            k,g,a=q; a=abs(a)
            try: return min(chi(A_of(f(k,g),a,1.,order))[0],1e8)
            except Exception: return 1e8
        for t in range(14):
            q=[rng.uniform(-12,12),rng.uniform(-12,12),rng.uniform(0,1)]; m=minimize(F,q,method='Nelder-Mead',options=dict(maxiter=400,xatol=1e-4,fatol=1e-3))
            if m.fun<best[0]: best=(m.fun,m.x)
        c=chi(A_of(f(*best[1][:2]),abs(best[1][2]),1.,order)); res.append((best[0],n,order,np.round(best[1],4),np.round(c[1][1],3),c[1][0]))
    print(n,'best %.3g'%min(r[0] for r in res if r[1]==n),flush=True)
res.sort(key=lambda t:t[0])
for r in res[:12]: print('%.3g'%r[0],*r[1:])
