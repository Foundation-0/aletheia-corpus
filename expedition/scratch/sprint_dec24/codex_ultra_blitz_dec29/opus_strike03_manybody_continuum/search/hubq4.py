# symmetry-reduced half-filled one-species Fock matrices on the signed 4-cube (canonical flux 4x4 torus)
import numpy as np, itertools as it, sys, time
from scipy.sparse import csr_matrix
def hop():
    t=np.zeros((16,16),int)
    # Huang signing: bit k edge, sign (-1)^{sum of lower bits}
    for a in range(16):
        for k in range(4):
            t[a,a^(1<<k)]=(-1)**bin(a&((1<<k)-1)).count('1')
    return t
t=hop(); assert (t==t.T).all() and (t@t==4*np.eye(16)).all()
# signed automorphisms: site map g and signs x with x_a x_b t[g a,g b]=t[a,b]
def lift(g):
    x=[0]*16; x[0]=1; q=[0]
    for a in q:
        for k in range(4):
            b=a^(1<<k); s=x[a]*t[a,b]*t[g[a],g[b]]
            if x[b]==0: x[b]=s; q.append(b)
            elif x[b]!=s: return None
    return x
Gs=[]
for p in it.permutations(range(4)):
    for m in range(16):
        g=[sum(((a>>i)&1)<<p[i] for i in range(4))^m for a in range(16)]
        x=lift(g); assert x is not None; Gs.append((g,x))
print('group',len(Gs))
st=np.array([s for s in range(1<<16) if bin(s).count('1')==8]); D=len(st)
pos=np.full(1<<16,-1); pos[st]=np.arange(D)
occ=np.array([[a for a in range(16) if s>>a&1] for s in st])
def perm(g,x):
    im=np.array(g)[occ]; sg=np.prod(np.array(x)[occ],axis=1)
    inv=sum((im[:,i]>im[:,j]).astype(int) for i in range(8) for j in range(i+1,8))
    return pos[(1<<im).sum(1)], sg*(1-2*(inv%2))
P=[perm(*q) for q in Gs]
rep=np.full(D,-1); el=np.zeros(D,int); reps=[]; osz=[]
for a in range(D):
    if rep[a]<0:
        k=0
        for j,(p,s) in enumerate(P):
            b=p[a]
            if rep[b]<0: rep[b]=len(reps); el[b]=j; k+=1
        reps.append(a); osz.append(k)
print('orbits',len(reps),osz)
# T many-body
r=[];c=[];v=[]
for a in range(16):
    for b in range(16):
        if t[a,b]:
            m=((st>>a)&1==1)&((st>>b)&1==0); o=np.where(m)[0]
            lo,hi=min(a,b),max(a,b); mask=((1<<hi)-1)^((1<<(lo+1))-1)
            sg=1-2*(np.bitwise_count((st[o]&mask).astype(np.uint32)).astype(int)%2)
            r+=list(pos[st[o]^(1<<a)^(1<<b)]);c+=list(o);v+=list(-sg*t[a,b])
T=csr_matrix((np.array(v,float),(r,c)),shape=(D,D)); assert abs(T-T.T).max()==0
R=len(reps); ham=np.array([np.bitwise_count((st[a]^st).astype(np.uint32)) for a in reps]).astype(float)
inv=[]
for p,s in P:
    q=np.empty(D,int); q[p]=np.arange(D); inv.append((q,s[q]))  # (g^-1 idx, sign chi_g(g^-1 u))
rows=[T[a].tocoo() for a in reps]
def ap(W,U,l=0.):
    O=(T@W.T).T-(U*(4-ham/2)+l)*W
    for i,a in enumerate(reps):
        for b,val in zip(rows[i].col,rows[i].data):
            j=el[b]; q,s=inv[j]; sb=P[j][1][reps[rep[b]]]
            O[i]+=val*sb*s*W[rep[b]][q]
    return O
w=np.array(osz,float)[:,None]
I=np.zeros((R,D)); I[np.arange(R),reps]=1
if __name__=='__main__':
    ip=lambda a,b:(w*a*b).sum()
    for U in map(float,sys.argv[1:]):
        W=I/np.sqrt(D); A=ap(W,U); Q=None
        for k in range(200):
            e=ip(W,A); r_=A-e*W; rn=np.sqrt(ip(r_,r_))
            if rn<1e-6 or k>70: break
            r_/=rn; B=[W,r_]+([Q] if Q is not None else []); AB=[A,ap(r_,U)]+([AQ] if Q is not None else [])
            m=len(B); Gm=np.array([[ip(x,y) for y in B] for x in B]); Hm=np.array([[ip(x,y) for y in AB] for x in B])
            L=np.linalg.inv(np.linalg.cholesky(Gm)); ev,q=np.linalg.eigh(L@(Hm+Hm.T)/2@L.T); q=L.T@q[:,0]
            Q=sum(q[i]*B[i] for i in range(1,m)); AQ=sum(q[i]*AB[i] for i in range(1,m)); W=q[0]*W+Q; A=q[0]*A+AQ
            z=np.sqrt(ip(Q,Q)); Q=Q/z; AQ=AQ/z
        print('U',U,'it',k,'E',repr(e),'e(n=1)>= %.9f'%(e/16+U/4),' e(7/8)>= %.9f'%(e/16+U/4-U/16),flush=True)
