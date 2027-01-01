"""The 29 numbers of the Standard Model with gravity and massive neutrinos from two numbers: delta = 1/r (smallest axis of the vacuum) and v; unit: reduced Planck mass.
Steps (each is one formula or one integral):
 lengths   1/alpha_U = (r^2+1+r^-2)/4 , k = r^-2/sqrt8 , M = sqrt2 g_U k M_Pl , m0 = 4 k^3 M_Pl , rho_L = k exp(-1/k) M_Pl^4
 K         symmetric matrix of families from r alone: two vectors, Eq. (fam) of the article (version 0.1 had six statements, Kold; the seventh fixes r = 9.7864)
 partners  forces, top, shares, neutrino factors: above.py ; v_R from one common neutrino factor, f3 = f2
 low       everything run to where it is measured: running.py"""
import numpy as np, math, io, contextlib, warnings; warnings.filterwarnings('ignore')
from scipy.optimize import fsolve, brentq
import running as RN, above as AB
MPL=AB.MPL; PI=math.pi; VF=174.104
# ---- families
def Kmat(r,K11,K33,b): return np.array([[K11,r*b/2,b],[r*b/2,r+1.5,2*b],[b,2*b,K33]])
def st(x):
    r,K11,K33,b=x; S=Kmat(r,K11,K33,b)+.5*np.eye(3); m=[S[1,1]*S[2,2]-S[1,2]**2,S[0,0]*S[2,2]-S[0,2]**2,S[0,0]*S[1,1]-S[0,1]**2]
    return [np.linalg.det(S),m[0]/sum(m)-.25,(K11+.5)*K33-b*b,K11+K33-4.75]
R7=fsolve(st,[9.78,4.302,.446,1.4636],xtol=1e-12); RSTAR=float(R7[0])
def Kold(r): return Kmat(r,*fsolve(lambda x:st([r,*x])[:3],R7[1:],xtol=1e-12))      # the six statements of the main paper (A.73), version 0.1 of this article
def gram(r,W=None,H=.5,c1=2/3,c3=None,s2=1.5):    # K = (1+r) c c^T + 1/2 s s^T - 1/2 ,  c = (2/3, 1, 2 delta),  s = (0, 3/2, 1)
    c=np.array([c1,1,2/r if c3 is None else c3]); s=np.array([0,s2,1.]); return (r+1 if W is None else W)*np.outer(c,c)+H*np.outer(s,s)
def Kof(r): return gram(r)-.5*np.eye(3)
R60=9/(3-math.sqrt(13/3))                          # the null direction of K + 1/2 is (3 - 9 delta, -2, 3); 60 degrees from the first family fixes delta
def light(Mm,Y,left=None):    # v^2 (m m^+)^-1 = Y^-2 + N^+ N , N = Y^-1 M Y^-1
    N=np.diag(1/Y)@Mm@np.diag(1/Y); H=np.diag(Y**-2.)+N.conj().T@N
    w,U=np.linalg.eigh(H); i=np.argsort(-w); return w[i]**-.5,U[:,i],N
nn=np.diag([1.,0,-1])
def families(r,K=None,k=None,shQ=0.,shT=0.):
    k=k or r**-2/math.sqrt(8); K=Kof(r) if K is None else K; y2=k/math.sqrt(r); Y=y2*np.array([1/r,1,r]); D=np.diag([1.5,.5,r+.5])
    Ml=-y2*K; Mq=-y2*(D+.5j*(nn@K-K@nn))
    ml,Ul,Nl=light(Ml,Y); mq,Uq,Nq=light(Mq,Y)
    # top's partner holds a share of b_L and of tau_R : rows of the third family shrink
    tens=([math.sqrt(x) for x in np.linalg.eigvalsh(Mq@Mq.conj().T+np.diag(Y**2))],[math.sqrt(x) for x in np.linalg.eigvalsh(Ml@Ml.T+np.diag(Y**2))])
    if shQ or shT:
        A=np.diag([1,1,math.sqrt(1-shQ)])@Uq@np.diag(mq); u,s,_=np.linalg.svd(A); i=np.argsort(s); mq,Uq=s[i],u[:,i]
    # the triplet of the right-handed force takes a share of tau_R: the row of tau_R shrinks, m -> C m ; shares of the light doublets in the families: B = N C^-1 w m/v (corrected after Astra, round 2)
    C=np.diag([1,1,math.sqrt(1-shT)]); Ci=np.linalg.inv(C); H=np.diag(Y**-2.)+Nl.T@Nl; w,Ul=np.linalg.eigh(Ci@H@Ci); i=np.argsort(-w); ml=w[i]**-.5; Ul=Ul[:,i]; B=(Nl@Ci@Ul)*ml
    return dict(k=k,Y=Y,K=K,ml=ml,Ul=Ul,Nl=Nl,mq=mq,Uq=Uq,tens=tens,B=B)
def mixing(U):
    g=math.degrees(np.angle(-U[0,0]*np.conj(U[0,2])/(U[1,0]*np.conj(U[1,2]))))%360; g=min(g,360-g)
    J=abs((U[0,0]*U[1,1]*np.conj(U[0,1])*np.conj(U[1,0])).imag); return abs(U[0,1]),abs(U[1,2]),abs(U[0,2]),g,J
def neutrinos(F,up,f,vR,v,down):   # eV ; up = (u,c,t) over v at v_R
    W=F['B']; mn=(v/vR)*(W.T*(np.array(f)*up*v))@W/down*1e9
    w,Q=np.linalg.eigh(mn); i=np.argsort(abs(w)); w=w[i]; Q=Q[:,i]; P=Q**2
    mbb=abs(np.sum(Q[0]**2*w)); return np.abs(w),(P[0,1]/(1-P[0,2]),P[0,2],P[1,2]/(1-P[0,2])),mbb,w,Q
# ---- everything
def upq(r): return np.array([.5*r**-5/3**.5,.5*r**-2.5,.5])
def lengths(r): d=1/r; aUi=(r*r+1+d*d)/4; k=d*d/math.sqrt(8); return dict(aUi=aUi,k=k,m0=4*k**3*MPL,rho=(k*math.exp(-1/k))**.25*MPL*1e12)
_c={}
MDARK=1070.   # GeV, the pair of weak doublets that is the dark matter; enters through a logarithm only
def scales(r,v=VF,aUi=None,k=None,m0=None,x=None,md=MDARK,**opt):
    """forces and partners for given lengths; x = m0/vR, found from f3 = f2 if not given"""
    L=lengths(r); aUi=aUi or L['aUi']; k=k or L['k']; m0=m0 or L['m0']; key=(r,v,aUi,k,m0,x,md,tuple(sorted(opt.items())))
    if key in _c: return _c[key]
    T=families(r,k=k)['tens']; u=upq(r); run=lambda q:AB.down(aUi=aUi,k=k,vR=m0/q,m0=m0,Y3=None,mcv=u[1],muv=u[0],v=v,tens=T,dark=(md,k*m0/q),**opt)
    if x is None: x=brentq(lambda q:(lambda z:z['f3']/z['f2']-1)(run(q)),2.2,3.2,xtol=1e-5)
    z=run(x); z.update(x=x,vR=m0/x,k=k,aUi=aUi,m0=m0,rho=(k*math.exp(-1/k))**.25*MPL*1e12,tens=T,md=md); _c[key]=z; return z
def extra(z): return dict(L3=[math.log(z['k']*z['vR'])]+[math.log(q*z['vR']) for q in z['tens'][0]],Ld=[math.log(z['md'])]+[math.log(q*z['vR']) for q in z['tens'][1]])
MEASF=np.array([4*PI/.35853877**2,4*PI/.64765961**2,4*PI/1.16314**2])        # at 173.1 GeV
if __name__=='__main__':
    print('r* = %.5f ; K = %s'%(RSTAR,np.round(Kof(RSTAR)[np.triu_indices(3)],4)))
    for r in(9.75,RSTAR,9.82):
        z=scales(r); a=z['inv']; print('r %.4f 1/a_U %.3f k %.4e m0/vR %.3f log vR %.3f M %.2e | 1/a_Y,2,3 %.2f %.2f %.2f (meas. %.2f %.2f %.2f) | 1/a %.2f s2 %.4f as %.4f | yt %.4f f %.3f %.3f %.3f shares %.3f %.3f rho %.3f meV'%(r,z['aUi'],z['k'],z['x'],math.log10(z['vR']),z['M'],*a,*MEASF,a[0]+a[1],a[1]/(a[0]+a[1]),1/a[2],z['yt'],z['f1'],z['f2'],z['f3'],z['shQ'],z['shT'],z['rho']))
    z=scales(RSTAR); F=families(RSTAR,shQ=z['shQ'],shT=z['shT']); F0=families(RSTAR); ex=extra(z); L=math.log10(z['vR']); y,C=RN.withcov(L,**ex); _,o=RN.measured(L,True,**ex); s=np.sqrt(np.diag(C))
    pr=dict(zip(RN.NM,(.5,F['mq'][2],F['ml'][2],upq(RSTAR)[1],F['mq'][1],F['ml'][1],upq(RSTAR)[0],F['mq'][0],F['ml'][0])))
    for n,a,e in zip(RN.NM,y,s): print('  %-4s measured(vR) %.4e +-%.1f%%  rule %.4e  ratio %.4f  pull %+.1f'%(n,a,100*e,pr[n],pr[n]/a,math.log(pr[n]/a)/e))
    V=mixing(F['Uq']); print('CKM at vR',np.round(V[:4],5),' low: Vus %.4f Vcb %.5f Vub %.6f gamma %.1f J %.2e'%(V[0],V[1]/o['fV'],V[2]/o['fV'],V[3],V[4]/o['fV']**2))
    w,p,mbb,sw,Q=neutrinos(F,upq(RSTAR),(z['f1'],z['f2'],z['f3']),z['vR'],VF,o['fK']); print('neutrinos meV',np.round(w*1e3,2),'sum %.1f mbb %.2f'%(w.sum()*1e3,mbb*1e3),'s12 %.4f s13 %.5f s23 %.4f'%p,'dm21 %.3e dm31 %.3e'%(w[1]**2-w[0]**2,w[2]**2-w[0]**2),'signs',np.sign(sw),'fK %.3f'%o['fK'])
    print('lambda at vR (V = lambda |H|^4) with measured inputs %.4f'%(o['lam']/2))
