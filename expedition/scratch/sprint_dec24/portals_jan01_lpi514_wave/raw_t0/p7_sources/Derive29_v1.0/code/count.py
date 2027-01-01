"""Is the last number a count?  N = 1/delta^2 against 96 = 3 families x 16 x 2 states.
1  N from each group of data, from all without the dark energy, with the factor 1.020 in Q, and with the five numbers of K left free
2  which whole numbers do the data allow?
3  how often would a made-up N be as close to a count?
4  the dark energy at N = 96: factor wanted in front ; 5 nothing put in ; 6 the eon as a count
7  flux: q quanta have q lowest states ; lengths from two fluxes ; 8 induced gravity: the factor of the loop ; 9 other ways to 96"""
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from eon import *; import reply
from fast import *; import fast
def groupN(f): x,e,c=reply.opt(f); return x*x,2*x*e,c
TW=1.0197; twist=lambda r,tw=TW:out(r,Kof(r),env(r),-.5*np.eye(3)+(1+r)*np.diag([0,0,1.])+tw*np.diag([2.,1,0]),.5*tw)
COUNTS={'45 Weyl fields x 2, no right-handed neutrinos':90,'48 Weyl fields x 2':96,'90 + 24 of the forces':114,'90 + 24 + 4 of the Higgs':118,'96 + 24':120,'96 + 24 + 4':124,'with graviton':126,'four families':128,'two families':64,'45 fields':45,'48 fields':48}
def eonlength(N,C): r=math.sqrt(N); return 6.582119569e-16/(math.sqrt((rho4(r,C)*1e-3)**4/3)/(MPL*1e9))/3.15576e16
if __name__=='__main__':
    print('1 N = 1/delta^2'); g=reply.groups; G={}
    for n,f in(('forces, m_H',lambda q:q['forces']+q['mH']),('nine masses',lambda q:q['masses']),('quark mixing',lambda q:q['ckm']),('neutrinos',lambda q:q['angles']+q['split']),('all 22',lambda q:sum(q.values()))): a=G[n]=groupN(lambda r:f(g(r))); print('   %-14s %.2f(%.0f)  distance to 96: %+.1f errors'%(n,a[0],100*a[1],(a[0]-96)/a[1]))
    print('   the four groups against 96: chi2 %.1f for 4'%sum(((G[n][0]-96)/G[n][1])**2 for n in list(G)[:4]))
    a=groupN(lambda r:sum(parts(r,twist(r)).values())); print('   %-14s %.2f(%.0f)  distance to 96: %+.1f errors'%('with 1.020',a[0],100*a[1],(a[0]-96)/a[1]))
    f=lambda q:sum(parts(q[0],out(q[0],K5(q[1:]),env(q[0]))).values()) if 9.62<q[0]<10.0 else 1e6
    x,c=best(f,np.r_[9.794,simple5(9.794)],n=4); C=curve(f,x,2e-3); print('   K left free    %.2f(%.0f)  chi2 %.1f ; five numbers'%(x[0]**2,100*2*x[0]*math.sqrt(C[0,0]),c),np.round(x[1:],4))
    t0=D.TH['mass']; al_=lambda r,**k:sum(parts(r,out(r,Kof(r)),**k).values())
    for n,t,k in(('steps 0.3 %',.003,{}),('steps 1 %',.01,{}),('no d, s, b and mixing',t0,dict(quarks=False)),('no leptons',t0,dict(leptons=False)),('no neutrinos',t0,dict(nu=False))): D.TH['mass']=t; a=groupN(lambda r:al_(r,**k)); print('   %-22s %.2f(%.0f)  chi2 %.1f ; distance to 96: %+.1f errors'%(n,a[0],100*a[1],a[2],(a[0]-96)/a[1]))
    D.TH['mass']=t0
    print('2 whole numbers, chi2 of the 22: '+' ; '.join('%d: %.1f'%(n,X22(math.sqrt(n))) for n in(94,95,96,97,98)))
    N0,e0=G['all 22'][:2]; print('3 chance: 96 is %.2f away, %.1f of the error ; a whole number is so close with probability %.2f, within one error %.2f'%(96-N0,(96-N0)/e0,2*(96-N0),2*e0)); rng=np.random.default_rng(1); M=np.exp(rng.uniform(math.log(48),math.log(192),400000))
    cs=np.array(sorted(set(COUNTS.values()))); d=abs(M[:,None]-cs).min(1); print('   made-up N, even in the logarithm between 48 and 192, %d counts of particles %s: as close as %.2f: %.3f ; within one error: %.3f'%(len(cs),[int(c) for c in cs],96-N0,(d<96-N0).mean(),(d<e0).mean()))
    print('   other forms one could have tried: 1/delta %.3f, 1/alpha_U %.3f, 1/k %.2f'%(math.sqrt(N0),(N0+1+1/N0)/4,math.sqrt(8)*N0))
    need=(2.24/rho4(math.sqrt(96)))**4; e=4*.02/2.24*need; print('4 N = 96: %.3f meV with factor 1 ; factor wanted %.2f(%.0f) ; near it: sqrt(e) %.3f, sqrt(8/3) %.3f, 16/pi^2 %.3f, 5/3 %.3f, pi^2/6 %.3f'%(rho4(math.sqrt(96)),need,100*e,math.e**.5,math.sqrt(8/3),16/PI**2,5/3,PI**2/6))
    print('   factor wanted at other whole numbers: '+' ; '.join('%d: %.3g'%(n,(2.24/rho4(math.sqrt(n)))**4) for n in(95,96,97)))
    for nm,F in(('1',1.),('sqrt(e)',math.e**.5),('2',2.)): r=rgap(2.24,F); dr=(rgap(2.26,F)-rgap(2.22,F))/2; print('   factor %-8s: the dark energy alone gives N = %.3f(%.0f)'%(nm,r*r,1e3*abs(2*r*dr)))
    R=math.sqrt(96); P=predict(R); z=P['z']; A=low.lowforce(P); print('5 nothing put in, N = 96: 1/alpha_U = %.4f, 1/k = %.2f, M = %.2e, m0 = %.2e, v_R = %.3e GeV ; 1/alpha %.1f, sin2 %.4f, alpha_s %.4f ; chi2 of 22: %.1f (p %.3f), with 1.020: %.1f (p %.2f)'%(z['aUi'],1/z['k'],z['M'],z['m0'],z['vR'],A['alpha0'],A['s2Z'],A['asZ'],X22(R),ch2.sf(X22(R),22),X22(R,TW),ch2.sf(X22(R,TW),22)))
    v=vof(R,need); print('   with the factor that fits the dark energy: v = %.0f GeV (with the measured proton %.0f)'%(v,vof(R,need,mpmeas=True)))
    print('6 1/H_Lambda in Gyr for other counts, factor %.2f: '%need+' ; '.join('%d: %.3g'%(n,eonlength(n,need)) for n in(90,94,95,96,97,98,100,128))+' ; one state more: %.2f times longer'%(eonlength(97,need)/eonlength(96,need))); print('   ln(1/H_Lambda in Planck times) = %.2f = sqrt(2) 96 + %.2f'%(math.log(math.sqrt(3)/(rho4(R,need)*1e-12/MPL)**2),math.log(math.sqrt(3)/(rho4(R,need)*1e-12/MPL)**2)-math.sqrt(2)*96))
    print('7 flux'); import scipy.sparse as sp, scipy.sparse.linalg as sl
    for q in(3,48,96):      # lattice torus L x L with q quanta: lowest states of a charged field (Peierls phases)
        L=12 if q==3 else 40; n=lambda x,y:(x%L)*L+y%L; i=[];j=[];w=[]; ph=2*PI*q/L**2
        for x_ in range(L):
            for y_ in range(L):
                i+=[n(x_,y_)]*2; j+=[n(x_+1,y_),n(x_,y_+1)]; w+=[-np.exp(-2j*PI*q*y_/L) if x_==L-1 else -1.,-np.exp(1j*ph*x_)]
        H=sp.csr_matrix((np.array(w,complex),(i,j)),shape=(L*L,L*L)); H=H+H.getH(); ev=np.linalg.eigvalsh(H.toarray())+4; print('   torus %dx%d, %2d quanta: states below the first gap: %d ; they spread over %.4f, the gap is %.3f'%(L,L,q,int(np.argmax(np.diff(ev[:3*q]))+1),ev[q-1]-ev[0],ev[q]-ev[q-1]))
    for q in(95.,96.,97.): print('   two fluxes q = %d: 1/delta^2 = (1+q^2)^(1/2) = %.4f'%(q,math.sqrt(1+q*q)),end=' ;')
    print('\n8 induced gravity (Sakharov), cut in proper time at 1/L^2: M^2 = (scalars + Weyl fields - 4 vectors) L^2/(96 pi^2) ; for 48 Weyl fields L = %.2f M, not M/sqrt(96) = %.3f M'%(math.sqrt(2)*PI,1/math.sqrt(96)))
    s=np.array([[a,b,c] for a in(1,-1) for b in(1,-1) for c in(1,-1)]); print('9 other ways to 96: 4 x 24 vectors between coloured and weak lines ; sum of (3(B-L))^2 over the 32 states of one family = %d'%(4*(s.sum(1)**2).sum())); print('   2 delta = 1/sqrt(24) = %.5f is the normed charge B-L of a quark in SU(4)'%(1/math.sqrt(24))); dd=1/math.sqrt(96); print('   the angle of the lost direction at N = 96: %.4f degrees'%math.degrees(math.acos((3-9*dd)/math.sqrt((3-9*dd)**2+13))))
