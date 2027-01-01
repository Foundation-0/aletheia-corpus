"""One level above the tensor (Sec. 8). The frame behind the metric is a 4x4 matrix, sixteen numbers: ten symmetric (four axes and their six pairs), six antisymmetric (the turns).
1 one half of the spinor of sixteen lines is (the 32 states of ten lines) x (the four axes), exactly   2 in which dimensions does this happen?   3 the turn of one plane on the 96 states: norms of no turn, one turn, two turns
4 the diagonal of a cube, its edge, and the shadow of the edge   5 the smallest current of a spinor is the turn of one plane (Sol, round 10)   6 the lowest waves with a direction on a sphere (Sol, round 11)
7 a frame is a symmetric matrix times a turn, e = S O: four lengths, the six angles of the axes, and six turns O that the tensor e e^T does not show
8 the tensor under the frame (1/delta, 1, delta, 0), with the last two axes averaged over their turn, is the vacuum tensor of Sec. 3 (main paper, Sec. 10.7)
9 the tensor on pairs of axes, its commutator with the swap of a pair for the pair left over, and the axis that this singles out (Sol, round 12)   10 a full turn of the axes on the 128 states"""
import numpy as np, itertools, math, warnings; warnings.filterwarnings('ignore',message='The integral is probably divergent')
rng=np.random.default_rng(96)
def gammas(n):      # n hermitian matrices of size 2^(n/2) with {G_a,G_b} = 2 delta_ab
    X=np.array([[0,1],[1,0]],complex); Y=np.array([[0,-1j],[1j,0]]); Z=np.diag([1.,-1]).astype(complex); G=[]
    for j in range(n//2):
        for s in(X,Y):
            m=np.eye(1)
            for i in range(n//2): m=np.kron(m,Z if i<j else s if i==j else np.eye(2))
            G.append(m)
    return G
def lift(W,G): return sum(.25*W[a,b]*(G[a]@G[b]) for a in range(len(G)) for b in range(len(G)) if abs(W[a,b])>1e-15)*1.   # so(n) -> spinor: 1/4 W_ab G_a G_b
def expm(A): w,U=np.linalg.eig(A); return U@np.diag(np.exp(w))@np.linalg.inv(U)
def rot(n,s=1.): A=rng.normal(size=(n,n))*s; return A-A.T
SYM=[np.diag(np.eye(4)[i]) for i in range(4)]+[(lambda M:M/np.linalg.norm(M))(np.eye(4)[:,[i]]@np.eye(4)[[j]]+np.eye(4)[:,[j]]@np.eye(4)[[i]]) for i,j in itertools.combinations(range(4),2)]
ANT=[(np.eye(4)[:,[i]]@np.eye(4)[[j]]-np.eye(4)[:,[j]]@np.eye(4)[[i]])/2**.5 for i,j in itertools.combinations(range(4),2)]
def onmat(w,B): return np.array([[np.sum(B[a]*(w@B[b]-B[b]@w)) for b in range(len(B))] for a in range(len(B))])   # turn w of the four axes, acting on the matrices B
if __name__=='__main__':
    G16=gammas(16); G10=gammas(10); chi=np.eye(256)
    for g in G16: chi=chi@g
    chi=chi/chi[0,0]; even=np.real(np.diag(chi))>0
    print('1 frame: %d symmetric and %d antisymmetric components ; half of the spinor of sixteen lines: %d states'%(len(SYM),len(ANT),even.sum()))
    err=0; er2=0
    for _ in range(20):
        W10=rot(10,.5); w=rot(4,.5); W=np.zeros((16,16)); W[:10,:10]=W10; W[10:,10:]=onmat(w,ANT); R=expm(lift(W,G16))[np.ix_(even,even)]; err=max(err,abs(np.trace(R)-np.trace(expm(lift(W10,G10)))*np.trace(expm(w))))
        W=np.zeros((16,16)); W[:10,:10]=onmat(w,SYM); W[10:,10:]=onmat(w,ANT); R=expm(lift(W,G16)); er2=max(er2,abs(np.trace(R[np.ix_(even,even)])-np.trace(expm(lift(onmat(w,SYM),G10)))*np.trace(expm(w))),abs(np.trace(R[np.ix_(~even,~even)])-np.trace(R[np.ix_(even,even)])))
    print('   any turn of the ten lines with any turn of the four axes: trace over the 128 = trace over 32 x trace over 4 axes, largest difference %.1e (20 random pairs)'%err); print('   the four axes turning the whole frame: the same, and the other half of the spinor is equal: %.1e'%er2)
    print('   32 x 4 = %d, without the empty axis 32 x 3 = %d'%(32*4,32*3))
    ok=[]
    for n in range(2,13):
        t=n*(n-1)//2
        if t%2==0 and 2**(t//2-1)==n: ok.append(n)
    print('2 half of the spinor of the n(n-1)/2 turns has n components only in dimension:',*ok)
    Wt=[tuple(s/2 for s in e) for e in itertools.product((1,-1),repeat=5)]; q=np.array([2*w[0] for w in Wt]*3); T=q/math.sqrt(np.sum(q**2)); print('3 turn of one plane: charges %s on %d states ; normalised, the squared norms of no turn, one turn, two turns: %.4f %.4f %.6f = N, 1, 1/N'%(sorted(set(q)),len(q),np.sum(T**0),np.sum(T**2),np.sum(T**4)))
    for N in(3,96): d=np.ones(N); e=np.eye(N)[0]; s=e@d/np.linalg.norm(d); print('4 cube of dimension %d: diagonal %.5f, edge 1, shadow of the edge %.6f ; diagonal x shadow %.6f'%(N,np.linalg.norm(d),s,np.linalg.norm(d)*s))
    # 5: J^2 = sum over the 45 turns of (u+ S_ab u)^2 for unit spinors u of 16
    c=np.eye(32)
    for g in G10: c=c@g
    ev=np.real(np.diag(c/c[0,0]))>0; S=[(-.5j*G10[a]@G10[b])[np.ix_(ev,ev)] for a,b in itertools.combinations(range(10),2)]
    def J(u): return np.array([np.real(u.conj()@s@u) for s in S])
    v=[]
    for _ in range(400): u=rng.normal(size=16)+1j*rng.normal(size=16); v.append(np.sum(J(u/np.linalg.norm(u))**2))
    from scipy.optimize import minimize
    f=lambda x:(lambda u:np.sum(J(u/np.linalg.norm(u))**2))(x[:16]+1j*x[16:]); b=min((minimize(f,rng.normal(size=32),method='BFGS',options=dict(maxiter=400)) for _ in range(6)),key=lambda r:r.fun); u=b.x[:16]+1j*b.x[16:]; u/=np.linalg.norm(u); A=np.zeros((10,10))
    for (a,c_),j in zip(itertools.combinations(range(10),2),J(u)): A[a,c_]=j; A[c_,a]=-j
    print('5 squared current of a unit spinor: random %.3f to %.3f ; smallest %.5f, there its planes turn by'%(min(v),max(v),b.fun),np.round(np.linalg.svd(A)[1][::2],4))
    from scipy.integrate import quad     # 6: waves that carry a direction along a sphere which the axis covers once (tangent bundle, two units of flux): z^m is allowed while its norm is finite (Sol, round 11)
    n=[quad(lambda r:2*r**(2*m+1)/(1+r*r)**4,0,np.inf)[0] for m in range(3)]; big=[quad(lambda r:2*r**7/(1+r*r)**4,0,L,limit=500)[0] for L in(1e2,1e4,1e6)]; print('6 lowest waves on a sphere with two units of flux: norms of 1, z, z^2: %.4f %.4f %.4f (1/3, 1/6, 1/3) ; z^3 cut at 1e2, 1e4, 1e6: %.1f %.1f %.1f, no norm -> exactly 3'%(*n,*big))
    f=lambda m,n,L:quad(lambda r:2*r**(2*m+1)/(1+r*r)**(n+1),0,L,limit=500)[0]; cnt=lambda n:sum(f(m,n,1e6)<1.01*f(m,n,1e3) for m in range(6)); print('   waves of spin 1/2 without kinetic energy on a sphere with 1, 2, 3, 4 units of flux:',*[cnt(n) for n in(1,2,3,4)],'(z^m with a finite norm)')
    PR=list(itertools.combinations(range(4),2)); E_=lambda i,j:np.eye(4)[:,[i]]@np.eye(4)[[j]]
    def tangent(L): D=np.diag(np.array(L,float)); return np.array([t.ravel() for t in [E_(i,i) for i in range(4)]+[(lambda w:w@D-D@w)(E_(i,j)-E_(j,i)) for i,j in PR]+[D@(E_(i,j)-E_(j,i)) for i,j in PR]]).T
    d=1/9.7892; rk=[np.linalg.matrix_rank(tangent(L)) for L in((1/d,1,d,0),(3,1,1,0),(1,1,1,1))]; dt=abs(np.linalg.det(tangent((1/d,1,d,0)))); pr=abs(np.prod([a*a-b*b for a,b in itertools.combinations((1/d,1,d,0),2)]))
    print('7 lengths, angles and hidden turns make %d independent changes of a frame with our four lengths, %d if two lengths are equal, %d if all are ; determinant %.1f = product of the differences of squares %.1f'%(*rk,dt,pr))
    fl=np.array([[s[i]*s[j] for i,j in PR] for s in itertools.product((1,-1),repeat=4)]); print('   flips of single axes: 4 lengths stay, %d of 6 angles change sign under some flip, each in its own way: %s'%(sum((fl==-1).any(0)),len({tuple(c) for c in fl.T})==6))
    er=0; G4=gammas(4)
    for _ in range(12):
        w,h1,h2=[rot(4,.5) for _ in range(3)]; W=np.zeros((16,16)); W[:4,:4]=w; W[4:10,4:10]=onmat(h1,ANT); W[10:,10:]=onmat(h2,ANT); er=max(er,abs(np.trace(expm(lift(W,G16))[np.ix_(even,even)])-2*np.trace(expm(lift(w,G4)))*np.trace(expm(h1))*np.trace(expm(h2))))
    print('   four, six and hidden six turned separately: trace over the 128 = 2 x trace over the 2+2 weak states x trace over 4 axes x trace over 4 hidden axes, %.1e: 8 x 4 x 4'%er)
    # the turn of thirds, i diag(1,1,1,-3)/3 in SU(4), on the six pairs: real basis of the two-forms, self-dual part + i (anti-self-dual part)
    st=np.zeros((6,6))
    for a,(i,j) in enumerate(PR): k,l=[x for x in range(4) if x not in(i,j)]; st[PR.index((k,l)),a]=round(np.linalg.det(np.eye(4)[[i,j,k,l]]))
    ph=(np.eye(6)+st)/2+1j*(np.eye(6)-st)/2; F=[sum(ph[b,a]*ANT[b] for b in range(6)) for a in range(6)]; six=lambda A:np.array([[np.sum(np.conj(F[b])*(A@F[a]+F[a]@A.T)) for a in range(6)] for b in range(6)])
    X=six(1j*np.diag([1,1,1,-3])/3); h=rot(4,.7); print('   real turns of four axes act on the six as on pairs: %.1e ; the turn of thirds joins'%abs(six(h)-onmat(h,ANT)).max(),', '.join('%d%d and %d%d (%.3f)'%(PR[a][0]+1,PR[a][1]+1,PR[b][0]+1,PR[b][1]+1,abs(X[b,a])) for a in range(6) for b in range(a+1,6) if abs(X[b,a])>1e-9),': each pair with the pair that is left over')
    d=1/9.7892; ph_=2*np.pi*np.arange(360)/360; T=np.mean([(lambda R:R@np.diag([d**-2,1,d*d,0])@R.T)(np.block([[np.eye(2),np.zeros((2,2))],[np.zeros((2,2)),np.array([[np.cos(p),-np.sin(p)],[np.sin(p),np.cos(p)]])]])) for p in ph_],0); print('8 tensor under the frame, mean over the turn of its last two axes: %s, off the diagonal %.0e ; half of delta^2 = %.6f ; quarter of the trace %.2f'%(' '.join('%.6f'%x for x in np.diag(T)),abs(T-np.diag(np.diag(T))).max(),d*d/2,np.trace(T)/4))
    onp=lambda M:np.array([[np.sum(ANT[b]*(M@ANT[a]+ANT[a]@M)) for a in range(6)] for b in range(6)])
    def Jof(M): L=onp(M); K=L@st-st@L; w,V=np.linalg.eigh(-K@K); return K@(V@np.diag(w**-.5)@V.T),np.sqrt(w)
    bs=[]
    for i,j in PR: E=np.zeros((4,4),complex); E[i,j]=1; bs+=[E-E.T,1j*(E+E.T)]
    for i in range(3): D=np.zeros(4); D[i]=1; D[i+1]=-1; bs.append(1j*np.diag(D))
    mp=np.array([six(b).real.ravel() for b in bs]).T
    for nm,lam in(('squares of our lengths',(d**-2,1,d*d,0)),('vacuum tensor',(d**-2,1,d*d/2,d*d/2)),('lengths themselves',(1/d,1,d,0))):
        J_,g=Jof(np.diag(np.array(lam,float))); c,*_=np.linalg.lstsq(mp,J_.ravel(),rcond=None); A=sum(x*b for x,b in zip(c,bs)); print('9 %s: J^2 = -1 to %.0e, sizes before scaling %s, as a turn of SU(4) i x (%s) on the axes (time, long, short, last), rest %.0e'%(nm,abs(J_@J_+np.eye(6)).max(),' '.join('%.2f'%x for x in g[::2]),' '.join('%.3f'%x for x in np.diag(A).imag),np.abs(mp@c-J_.ravel()).max()))
    P0=np.diag([1.,0,0,0]); K0=onp(P0)@st-st@onp(P0); c,*_=np.linalg.lstsq(mp,K0.ravel(),rcond=None); A=sum(x*b for x,b in zip(c,bs)); print('   the longest axis alone (its projector): square of the commutator is -1 to %.0e without any scaling, as a turn of SU(4) i x (%s)'%(abs(K0@K0+np.eye(6)).max(),' '.join('%.3f'%x for x in np.diag(A).imag)))
    O=expm(rot(4,1.)).real; M0=np.diag([d**-2,1,d*d,0]); W=np.array([[np.sum(ANT[b]*(O@ANT[a]@O.T)) for a in range(6)] for b in range(6)]); print('   the turned tensor has the turned J: %.0e'%abs(Jof(O@M0@O.T)[0]-W@Jof(M0)[0]@W.T).max())
    w=np.zeros((4,4)); w[0,1],w[1,0]=2*np.pi,-2*np.pi; W=np.zeros((16,16)); W[:10,:10]=onmat(w,SYM); W[10:,10:]=onmat(w,ANT); R=expm(lift(W,G16))[np.ix_(even,even)]; print('10 a full turn of the axes on the 128 states: %+.3f (times one, error %.0e), so whole spin'%(np.trace(R).real/128,abs(R-np.eye(128)).max()))
