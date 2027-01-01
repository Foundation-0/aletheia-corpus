"""Independent check with explicit 16 x 16 matrices of SO(10): light up quark and light neutrino of one family whose partner (45 waves + the phase) has one mass M.
L = g psi^T T^A h* F^A + M/2 F^A F^A + M/2 P P ,  tr16 T^2 = 2 for all 46.  h = (v along the neutral left-handed line, vR along the neutral right-handed line)."""
import numpy as np, itertools, math
s=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]],complex)]; I=np.eye(2)
def kr(*a):
    o=np.eye(1)
    for x in a:o=np.kron(o,x)
    return o
G=[]
for i in range(5):
    for p in(0,1): G.append(kr(*[s[2]]*i,s[p],*[I]*(4-i)))
chi=np.eye(32,dtype=complex)
for g in G: chi=chi@g
chi=chi*(1j**5) if abs((chi@chi)[0,0]-1)>.5 else chi
d=np.real(np.diag(chi)); print('chirality eigenvalues',sorted(set(np.round(d,3)))); ix=np.where(d>0)[0]
# check Clifford
assert all(np.allclose(G[a]@G[b]+G[b]@G[a],2*(a==b)*np.eye(32)) for a in range(10) for b in range(10))
T=[]
for a,b in itertools.combinations(range(10),2):
    S=(-.5j*G[a]@G[b])                     # Sigma_ab/2, eigenvalues +-1/2
    T.append(S[np.ix_(ix,ix)]/math.sqrt(2))   # tr16 T^2 = 2
print('tr T^2',np.round([np.trace(t@t).real for t in T][:3],6))
P=np.eye(16)/math.sqrt(8); print('tr P^2',np.trace(P@P))
# weights: Cartan H_i = Sigma_{2i-1,2i}/2 ; colour lines 1..6, weak lines 7..10
H=[(-.5j*G[2*i]@G[2*i+1])[np.ix_(ix,ix)].real.diagonal() for i in range(5)]; W=np.array(H).T    # 16 weights of +-1/2
BL=-(2/3)*(W[:,0]+W[:,1]+W[:,2])*1.; T3L=.5*(W[:,3]+W[:,4]); T3R=.5*(W[:,3]-W[:,4]); 
def find(bl,l,r): return [i for i in range(16) if abs(BL[i]-bl)<1e-9 and abs(T3L[i]-l)<1e-9 and abs(T3R[i]-r)<1e-9]
sg=1 if len(find(1/3,.5,0))==3 else -1; BL=BL*sg
nu=find(-1,.5,0); e=find(-1,-.5,0); nc=find(1,0,-.5); ec=find(1,0,.5); u=find(1/3,.5,0); dq=find(1/3,-.5,0); uc=find(-1/3,0,-.5); dc=find(-1/3,0,.5)
print('found nu %d, nu^c %d, e %d, e^c %d, u %d, d %d, u^c %d, d^c %d'%tuple(map(len,(nu,nc,e,ec,u,dq,uc,dc))))
def spectrum(g,M,MP,v,vR,masses=None):
    h=np.zeros(16,complex); h[nu[0]]=v; h[nc[0]]=vR
    A=T+[P]; n=16+46; m=np.zeros((n,n),complex)
    for a,t in enumerate(A):
        row=g*(h.conj()@t)                 # <h| T^A |psi>
        m[:16,16+a]=row; m[16+a,:16]=row
    for a in range(45): m[16+a,16+a]=M if masses is None else masses[a]
    m[61,61]=MP
    U,S,Vh=np.linalg.svd(m); return S,U,m
v,vR,M=1e-4,1e-2,1.
S,U,m=spectrum(1.,M,M,v,vR); light=np.sort(S)[:20]
print('light singular values over g^2 v vR/M:',np.round(light/(v*vR/M),5)); 
# identify
i=np.argsort(S); 
for q in i[:16]: 
    w=abs(U[:,q])**2; lab={'nu':w[nu].sum(),'u':w[u].sum(),'u^c':w[uc].sum(),'d':w[dq].sum(),'d^c':w[dc].sum(),'e':w[e].sum(),'e^c':w[ec].sum(),'nu^c':w[nc].sum()}
    k=max(lab,key=lab.get); print('   %-5s mass = %.4f x g^2 v vR/M = %.4f x g^2 v^2/M'%(k,S[q]/(v*vR/M),S[q]/(v*v/M)))
# third family: U massless, Q 3/4, rest m0, phase 0
def tag(t):  # which part a generator belongs to: 2|B-L|... use adjoint charge
    return None
S3,U3,_=spectrum(1.,M,0.,v,vR); k=np.argsort(S3); print('phase without mass, rest M: lightest neutrino-like over g^2 v^2/M:',[round(S3[q]/(v*v/M),4) for q in k[:12] if (abs(U3[nu,q])**2).sum()>.5])
S4,U4,_=spectrum(1.,M,1e6,v,vR); k=np.argsort(S4); print('no phase at all: neutrino over g^2 v^2/M:',[round(S4[q]/(v*v/M),4) for q in k[:16] if (abs(U4[nu,q])**2).sum()>.5],' up quark over g^2 v vR/M:',[round(S4[q]/(v*vR/M),4) for q in k[:20] if (abs(U4[u,q])**2).sum()+(abs(U4[uc,q])**2).sum()>.5][:2])
