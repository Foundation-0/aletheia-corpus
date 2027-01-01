"""Numbers asked for by the reviews of version 0.3 (Neon, main session, Astra round 4)."""
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from eon import *; import reply
from fast import *; import fast, model, low
def tot(r,**kw):      # chi2 of the 22 with an option of the heavy fields changed
    P=predict(r,**kw); return P
if __name__=='__main__':
    print('1 v from delta of the other 22 numbers'); r0,e0=9.7944,.0082
    import count; x,e,c=reply.opt(lambda r:sum(reply.groups(r).values())); v0=vof(x); dv=(vof(x-e)-vof(x+e))/2; print('   1/delta %.4f(%.0f): v = %.0f ; error from delta %.0f, from the strong scale 22 -> %.0f'%(x,1e4*e,v0,dv,math.hypot(dv,.125*v0)))
    print('2 dark doublet'); z=predict(R0)['z']; inv=z['inv']; md2=z['k']*z['vR']
    Z=model.scales(R0,md=md2); d=Z['inv']-inv; print('   doublet moved from 1.07 TeV to its coloured partners at %.1e GeV: 1/alpha_Y,2,3 change by'%md2,np.round(d,2))
    for f in(.1,.5,2.,10.): print('   doublet at %.0f GeV: change'%(1070*f),np.round(model.scales(R0,md=1070*f)['inv']-inv,3))
    rs=np.linspace(9.74,9.86,13); ot=np.array([sum(v for n,v in reply.groups(r).items() if n!='forces') for r in rs]); fo=lambda r,md:sum(((a-m)/math.hypot(D.TH['inv'],.07 if i==2 else .01))**2 for i,(a,m) in enumerate(zip(model.scales(r,md=md)['inv'],MEASF))); b0=(ot+[fo(r,1070.) for r in rs]).min()
    print('   chi2 of the 22 with delta free: '+' ; '.join('doublet at %.0e GeV: %+.1f'%(md,(ot+[fo(r,md) for r in rs]).min()-b0) for md in(1e4,1e5,md2)))
    k=z['k']; Y=k*R0**-np.array([1.5,.5,-.5]); mp=np.linalg.svd(np.hstack([np.diag(Y),-k*R0**-.5*Kof(R0)]))[1]*z['vR']; print('3 partners of e, mu, tau: %s GeV ; v^2 over the lightest = %.0f keV ; v^2/v_R = %.0f eV'%(['%.2e'%q for q in sorted(mp)],VF**2/min(mp)*1e6,VF**2/z['vR']*1e9))
    Q=np.diag([1.5,.5,R0+.5])+.5j*(np.diag([2.,1,0])@Kof(R0)-Kof(R0)@np.diag([2.,1,0])); N=np.diag(R0**np.array([1.5,.5,-.5]))@Q@np.diag(R0**np.array([1.5,.5,-.5])); N=N/R0**3*R0**0; print('4 down quark: own (2,2) entry %.2f, the third family takes %.2f (in units of k^-2)'%((R0*.5),-abs(Q[1,2])**2/Q[2,2].real*R0))
    q=R0**np.array([1.5,.5,-.5]); M=(Q*np.outer(q,q)); print('   N_q entries: N22 = %.3f, |N23|^2/N33 = %.3f, left %.3f ; N33 %.3f'%(M[1,1].real,abs(M[1,2])**2/M[2,2].real,M[1,1].real-abs(M[1,2])**2/M[2,2].real,M[2,2].real))
    E0=env(R0); K0=Kof(R0); tr=lambda d:(lambda p:(sum(parts(R0,p).values()),100*(p['m'][IX['d']]/np.exp(E0['ly'][IX['d']])-1)))(out(R0,K0,E0,np.diag(d),.5))
    for n,d in(('as printed',[1.5,.5,R0+.5]),('own mass of s 3/4',[1.5,.75,R0+.5]),('last corner + 15 %',[1.5,.5,1.15*(R0+.5)]),('last corner - 15 %',[1.5,.5,.85*(R0+.5)])): print('   %-20s chi2 %.1f, m_d %+.1f %%'%(n,*tr(d)))
    print('5 slow twist: turns in an eon'); kk=lengths(R0)['k']; f=lambda k:math.sqrt(al*mp_/(2*PI*k*me_)); mp_,me_=.93827209,.51099895e-3; print('   1/delta 9.7892: %.3f ; at N = 96: %.3f ; 24 would need 1/delta = %.4f'%(f(kk),f(lengths(math.sqrt(96))['k']),brentq(lambda r:f(lengths(r)['k'])-24,9.5,10.)))
    print('6 chi2 9.3 for 20: as low by chance %.3f'%ch2.cdf(9.3,20)); print('7 digits of delta: %.1f bits for 9.794(8), %.1f for 9.7892(6)'%(math.log2(9.794/.0082),math.log2(9.7892/.0006)))
    print('8 log form without -k: factor 1/e = %.2f ; the other 22 want ln(factor) = %.2f +- %.2f -> %.1f errors'%(1/math.e,math.log((2.24/rho4(x))**4),e/x*544,(math.log((2.24/rho4(x))**4)+1)/(e/x*544)))
    for T in(30,100): print('   1/H_Lambda = %d Gyr gives 1/delta = %.3f'%(T,brentq(lambda r:6.582119569e-16/(math.sqrt((rho4(r)*1e-3)**4/3)/(MPL*1e9))/3.15576e16-T,9.5,10.2)))
