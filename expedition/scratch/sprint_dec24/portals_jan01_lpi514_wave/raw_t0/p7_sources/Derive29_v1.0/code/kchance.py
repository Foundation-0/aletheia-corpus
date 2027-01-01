"""How simple is K, and how often would a made-up matrix be as simple?
K + 1/2 is a sum of two squares of vectors: five numbers, with the errors of kdata.json.  Price of a description: each number is (a/b) times one of a few powers of r ; integers a, b by a universal code ; plus chi^2/(2 ln 2) bits for what it misses.
Freedom, the same for the real matrix and for made-up ones: which family is missing in the second vector (3), which component of a vector is the 1 (3 x 2), weights or twice the weights (2).
Made-up: the five numbers moved by random factors between 1/2 and 2, with the same relative errors.        python3 kchance.py [number of made-up matrices]"""
import numpy as np, math, json, sys, os
R=json.load(open(os.path.dirname(os.path.abspath(__file__))+'/kdata.json'))['all']; x0=np.array(R['x']); C0=np.array(R['C']); r=9.7892; LN2=math.log(2)
def elias(n): return 2*int(math.log2(n))+1
def star(n):      # log2* (Rissanen)
    s=1.5186; x=math.log2(n)
    while x>0: s+=x; x=math.log2(x)
    return s
FS={5:[('',1.,1),(' r',r,3),('/r',1/r,3),(' (r+1)',r+1,3),('/(r+1)',1/(r+1),3)],3:[('',1.,1),(' r',r,2),('/r',1/r,2)],9:[('',1.,1)]+[(n,f,4) for n,f in((' r',r),('/r',1/r),(' (r+1)',r+1),('/(r+1)',1/(r+1)),(' sqrt r',r**.5),('/sqrt r',r**-.5),(' (r+1/2)',r+.5),(' (r-1)',r-1))]}
def table(code,nf,mx=32):
    c=sorted((a/b*f,code(a)+code(b)+cf,'%d/%d%s'%(a,b,n)) for a in range(1,mx+1) for b in range(1,mx+1) if math.gcd(a,b)==1 for n,f,cf in FS[nf]); return np.array([q[0] for q in c]),np.array([q[1] for q in c]),[q[2] for q in c]
def S5(x): W,H,c1,c3,s2=x; c=np.array([c1,1,c3]); s=np.array([0,s2,1.]); return W*np.outer(c,c)+H*np.outer(s,s)
PAR=[(i,a,b) for i in range(3) for a in range(3) for b in range(3) if b!=i]
def par(S,i,a,b):
    c=S[:,i]/S[i,i]; T=S-S[i,i]*np.outer(c,c); j,k=[x for x in range(3) if x!=i]; s=T[:,b]/T[b,b]; s[i]=0; W=S[i,i]*c[a]**2; c=c/c[a]; o=[x for x in range(3) if x!=a]; q=j if b==k else k; return np.array([W,T[b,b],c[o[0]],c[o[1]],s[q]])
def short(y,C,V,B,lim,cut=3.2):      # cheapest set of five simple numbers, branch and bound
    s=np.sqrt(np.diag(C)); sig=np.sign(y); z0=abs(y); Ri=np.linalg.inv(np.linalg.cholesky(C*np.outer(sig,sig)/np.outer(s,s)+1e-10*np.eye(5))); L=[]
    for i in range(5):
        lo,hi=np.searchsorted(V,[z0[i]-cut*s[i],z0[i]+cut*s[i]]); z=(V[lo:hi]-z0[i])/s[i]; w=B[lo:hi]+(i>1); o=np.argsort(w+.05*z*z)[:60]; L.append([(z[j],w[j],lo+j) for j in o])
        if not L[-1]: return lim,None
    mn=[min(t[1] for t in l) for l in L]; best=[lim,None]
    def rec(i,z,c,chi,ix):
        if c+sum(mn[i:])+chi/(2*LN2)>=best[0]: return
        if i==5: best[0]=c+chi/(2*LN2); best[1]=(tuple(ix),chi,c); return
        for zz,w,j in L[i]: u=sum(Ri[i,q]*z[q] for q in range(i))+Ri[i,i]*zz; rec(i+1,z+[zz],c+w,chi+u*u,ix+[j])
    rec(0,[],0.,0.,[]); return best
def total(x,V,B):
    C=C0/np.outer(x0,x0)*np.outer(x,x); b=(1e9,None,None)
    for o in PAR:
        y=par(S5(x),*o)
        if not np.all(np.isfinite(y)) or y[1]<=0: continue
        J=np.zeros((5,5))
        for a in range(5): e=np.zeros(5); e[a]=1e-4*abs(x[a])+1e-7; J[:,a]=(par(S5(x+e),*o)-par(S5(x-e),*o))/(2*e[a])
        for h in(1,2):
            g=np.array([h,h,1,1,1.]); t=short(y*g,(J@C@J.T)*np.outer(g,g),V,B,b[0])
            if t[1] is not None and t[0]<b[0]: b=(t[0],t[1],o+(h,))
    return b
if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 200
    for cn,code in(('elias',elias),('log2*',star)):
        for nf in(3,5,9):
            V,B,N=table(code,nf); b=total(x0,V,B); rng=np.random.default_rng(100+nf); T=np.array([total(x0*np.exp(rng.uniform(-LN2,LN2,5)),V,B)[0] for _ in range(n if (cn,nf)==('elias',5) else n//4)])
            print('%s, %d factors: real %.1f bits (numbers %.1f, chi2 %.1f) form %s: %s | made-up %.1f +- %.1f, lowest %.1f ; as short %d of %d'%(cn,nf,b[0],b[1][2],b[1][1],b[2],', '.join(N[j] for j in b[1][0]),T.mean(),T.std(),T.min(),(T<=b[0]).sum(),len(T)),flush=True)
