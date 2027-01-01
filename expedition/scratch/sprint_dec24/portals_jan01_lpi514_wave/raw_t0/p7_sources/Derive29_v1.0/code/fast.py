"""Fast chi^2 for any matrix K of the families: everything that does not depend on K is tabulated once over r = 1/delta and interpolated.
chi2K(r,K) = forces, m_H, nine masses (with covariance), four numbers of quark mixing, five of the neutrinos [, dark energy]"""
from fit import *; import pickle, os
from scipy.interpolate import CubicSpline
HERE=os.path.dirname(os.path.abspath(__file__))+'/'; RG=np.array([9.60,9.68,9.74,9.78,9.82,9.88,9.96,10.06]); IU=np.triu_indices(3); IX={n:i for i,n in enumerate(RN.NM)}
def build():
    T=[]
    for r in RG:
        P=predict(r); z=P['z']; T.append(np.concatenate([np.log(P['y']),P['C'].ravel(),[z['shQ'],z['shT'],z['f1'],z['f2'],z['f3'],math.log(z['vR']),P['o']['fV'],P['o']['fK'],P['mH'],P['Mt']],z['inv']]))
    pickle.dump(np.array(T),open(HERE+'fast.pkl','wb'))
if not os.path.exists(HERE+'fast.pkl'): build()
_S=CubicSpline(RG,pickle.load(open(HERE+'fast.pkl','rb')))
def env(r):
    t=_S(r); return dict(ly=t[:9],C=t[9:90].reshape(9,9),shQ=t[90],shT=t[91],f=t[92:95],vR=math.exp(t[95]),fV=t[96],fK=t[97],mH=t[98],Mt=t[99],inv=t[100:103])
def out(r,K,E=None,Dq=None,half=.5):
    """light masses over v at v_R and mixings for any K; Dq: own masses of the coloured lines, half: factor of the commutator"""
    E=E or env(r); k=r**-2/8**.5; y2=k/math.sqrt(r); Y=y2*np.array([1/r,1,r]); Dq=np.diag([1.5,.5,r+.5]) if Dq is None else Dq
    ml,Ul,Nl=light(-y2*K,Y); mq,Uq,_=light(-y2*(Dq+1j*half*(nn@K-K@nn)),Y)
    A=np.diag([1,1,math.sqrt(1-E['shQ'])])@Uq@np.diag(mq); u,s,_=np.linalg.svd(A); i=np.argsort(s); mq,Uq=s[i],u[:,i]
    Ci=np.diag([1,1,1/math.sqrt(1-E['shT'])]); H=np.diag(Y**-2.)+Nl.T@Nl; w,Ul=np.linalg.eigh(Ci@H@Ci); i=np.argsort(-w); ml=w[i]**-.5; Ul=Ul[:,i]; B=(Nl@Ci@Ul)*ml
    up=upq(r); m=np.array([.5,mq[2],ml[2],up[1],mq[1],ml[1],up[0],mq[0],ml[0]]); V=mixing(Uq); w,p,mbb,sw,Q=neutrinos(dict(B=B),up,E['f'],E['vR'],VF,E['fK'])
    return dict(m=m,V=(V[0],V[1]/E['fV'],V[2]/E['fV'],V[3]),w=w,p=p,mbb=mbb,E=E)
def parts(r,P,leptons=True,quarks=True,nu=True):
    E=P['E']; X={}; X['forces']=sum(((a-b)/math.hypot(D.TH['inv'],.07 if i==2 else .01))**2 for i,(a,b) in enumerate(zip(E['inv'],MEASF))); X['mH']=((E['mH']-D.MH[0])/math.hypot(D.TH['mH'],D.MH[1]))**2
    d=np.log(P['m'])-E['ly']; C=E['C']+np.diag([D.TH['mass']]*9)**2; ix=[IX[n] for n in(['t','c','u']+(['tau','mu','e'] if leptons else [])+(['b','s','d'] if quarks else []))]; X['masses']=float(d[ix]@np.linalg.solve(C[np.ix_(ix,ix)],d[ix]))
    if quarks: X['ckm']=sum(((x-D.CKM[n][0])/D.CKM[n][1])**2 for n,x in zip(('Vus','Vcb','Vub','gamma'),P['V']))
    if nu:
        X['angles']=sum(((x-D.NU[n][0])/D.NU[n][1])**2 for n,x in zip(('s12','s13'),P['p']))+s23pull(P['p'][2])**2
        w=P['w']; dm=np.array([w[1]**2-w[0]**2,w[2]**2-w[0]**2]); c=np.array([D.NU['dm21'][0],D.NU['dm31'][0]]); e=np.array([D.NU['dm21'][1],D.NU['dm31'][1]])/c; R=np.log(dm/c); X['split']=float(R@np.linalg.solve(np.diag(e**2)+(2*D.TH['nu'])**2*np.ones((2,2)),R))
    return X
def chi2K(r,K,Dq=None,half=.5,**kw):
    try: return sum(parts(r,out(r,K,Dq=Dq,half=half),**kw).values())
    except Exception: return 1e6
def gram5(q): W,H,c1,c3,s2=q; c=np.array([c1,1,c3]); s=np.array([0,s2,1.]); return W*np.outer(c,c)+H*np.outer(s,s)
def K5(q): return gram5(q)-.5*np.eye(3)
def simple5(r): return np.array([1+r,.5,2/3,2/r,1.5])
def full(q): K=np.zeros((3,3)); K[IU]=q; return K+K.T-np.diag(np.diag(K))
def curve(f,x,h=3e-3):
    n=len(x); e=np.abs(x)*h+1e-5; H=np.zeros((n,n))
    for i in range(n):
        for j in range(i,n): a=np.zeros(n); b=np.zeros(n); a[i]=e[i]; b[j]=e[j]; H[i,j]=H[j,i]=(f(x+a+b)-f(x+a-b)-f(x-a+b)+f(x-a-b))/(4*e[i]*e[j])
    return np.linalg.inv(H/2)
def best(f,x,n=8):
    from scipy.optimize import minimize
    for _ in range(n): m=minimize(f,x,method='Nelder-Mead',options=dict(maxiter=20000,maxfev=20000,xatol=1e-9,fatol=1e-8,adaptive=True)); x=m.x
    return x,m.fun
if __name__=='__main__':
    r=9.7892; 
    for nm,K in(('two vectors',Kof(r)),('six statements (version 0.1)',Kold(r))): X=parts(r,out(r,K)); print('%-30s'%nm,{a:round(float(b),2) for a,b in X.items()},'sum %.2f'%sum(X.values()))
