"""Numbers asked for by the review of 1.0-rc1 (Neon): digits of delta, the Higgs coupling with and without the dark doublet, the proton's life with its range, ratios of light quarks, the splitting of the doublet, and the other candidate for the weak scale in the main paper."""
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from eon import *
import running as RN, low
if __name__=='__main__':
    for d in(.1021,.10215,.102153,.1021534): print('1 delta = %.7f: dark energy %.3f meV'%(d,rho4(1/d)))
    P=predict(R0); z=P['z']; ex=extra(z); no=dict(ex,Ld=ex['Ld'][1:]); th=P['lamth']
    lam=lambda L,e,**k:RN.measured(L,True,**e,**k)[1]['lam']/2
    for n,e in(('with the doublet of 1.07 TeV',ex),('without it',no),('Standard Model alone',{})):
        L0=brentq(lambda L:lam(L,e),8.,15.,xtol=1e-4); L1=brentq(lambda L:lam(L,e)-th,8.,15.,xtol=1e-4); mH=brentq(lambda h:lam(P['L'],e,mH=h)-th,100,150,xtol=1e-3); dL=[brentq(lambda L:lam(L,e,Mt=172.6+s*.4),8.,15.,xtol=1e-4) for s in(-1,1)]
        print('2 %-30s lambda = 0 at 10^%.2f GeV (m_t +-0.4 GeV: 10^%.2f to 10^%.2f), lambda = %.4f at 10^%.2f ; m_H for v_R = 10^%.2f: %.1f GeV'%(n,L0,min(dL),max(dL),th,L1,P['L'],mH))
    hb=6.582119569e-25; yr=3.15576e7; mp=.938272; mpi=.1349768; k=z['k']
    tau=lambda W0=.127,AL=1.25,Ae=3.0,Ad=2.9,c=1.92:32*PI*hb*(math.sqrt(2)*k*MPL)**4/(mp*(1-mpi**2/mp**2)**2*(W0*AL)**2*(Ae**2*c*c+Ad**2*c*c))/yr
    print('3 proton: M = %.2e GeV, tau(e+ pi0) = %.1e years ; W0 0.127(12): %.1f to %.1f ; main paper 3.8 (3.1 to 4.8) ; goes as delta^8'%(z['M'],tau(),tau(.139)/1e34,tau(.115)/1e34))
    lm=low.lowmass(P); R=lm['s']/lm['d']; Ru=lm['u']/lm['d']      # where they are measured
    for nm,c,m,e in(('m_s/m_d',R,19.8,.2),('m_u/m_d',Ru,.462,.012)): print('4 %s = %.3f, measured %.3f(%.3f): %.1f errors ; with 0.5 %% for each mass from the steps %.1f'%(nm,c,m,e,(c-m)/e,(c-m)/math.hypot(e,.0071*m)))
    print('5 doublet 1070 GeV, coloured partners %.1e GeV: ratio %.1e'%(k*z['vR'],k*z['vR']/1070))
    S=2*PI*z['aUi']; mu=MPL*math.exp(-S/4); print('6 quarter of a winding: S = %.2f, M_Pl exp(-S/4) = %.0f GeV, m_H/sqrt2 = %.1f ; asks for 1/delta^2 = %.2f if the factor in front is 1'%(S,mu,125.2/math.sqrt(2),4*math.log(MPL/(125.2/math.sqrt(2)))*2/PI-1))
    print('7 four dimensions: lines 4*5/2 = %d, spinor 2^5 = %d, three long axes: %d'%(4*5//2,2**5,3*2**5),' other dimensions n: ',{n:(n-1)*2**(n*(n+1)//4) for n in(3,4,7)})
