"""What the field's structure gives before any rule is read off the families (Table 1 of the article).
Top: the connection's own vertex.  Higgs: mirror symmetry.  Forces: one length.  And how little these depend on the rules for v_R and m0."""
from fit import *
r=9.7892; P=predict(r); z=P['z']; ex=extra(z); L=P['L']
yt=z['yt']; f=lambda M:RN.measured(L,Mt=M,**ex)[0]; M0=brentq(lambda M:f(M)-yt,160,185); lo,hi=[brentq(lambda M:f(M)-yt*(1+e),150,200) for e in(-.03,.03)]
print('top: y_t(v_R) = %.4f from the vertex g_U/sqrt2 -> M_t = %.1f GeV (%.1f .. %.1f for 3 %% in the vertex) ; rule 1/2 -> %.1f ; measured 172.6'%(yt,M0,lo,hi,P['Mt']))
def mh(M):
    m=dict(z=0); o=RN.measured(L,True,Mt=M,**ex)[1]; g2=4*PI/RN_inv(o)[1]; gp=4*PI/RN_inv(o)[0]; y=f(M); th=-3/(8*PI**2)*y**4*math.log(math.e/y)+3/(128*PI**2)*(g2+gp)**2*math.log(math.e*math.sqrt(2)/math.sqrt(g2+gp))+3/(64*PI**2)*g2**2*math.log(math.e*math.sqrt(2)/math.sqrt(g2)); return brentq(lambda h:RN.measured(L,True,Mt=M,mH=h,**ex)[1]['lam']/2-th,80,170)
print('Higgs: m_H = %.1f with y_t = 1/2 ; %.1f with the vertex ; for M_t = 172.6: %.1f ; parts of lambda(v_R): %.4f'%(P['mH'],mh(M0),mh(172.6),P['lamth']))
a0=z['inv']; 
for q in(1/2,1.8):
    zz=scales(r,x=z['x']/q); a=zz['inv']; s2=a[1]/(a[0]+a[1]); print('v_R times %.2f (m0 fixed): 1/alpha_Y,2,3 move by %+.2f %+.2f %+.2f ; 1/alpha %.1f sin^2 %.4f alpha_s %.4f at m_t'%(q,*(a-a0),a[0]+a[1],s2,1/a[2]))
for q in(1/3,3.):
    zz=scales(r,m0=z['m0']*q,x=z['x']); a=zz['inv']; s2=a[1]/(a[0]+a[1]); print('v_R and m0 times %.2f: move by %+.2f %+.2f %+.2f ; 1/alpha %.1f sin^2 %.4f alpha_s %.4f at m_t'%(q,*(a-a0),a[0]+a[1],s2,1/a[2]))
print('measured at m_t: 1/alpha %.1f sin^2 %.4f alpha_s %.4f'%(MEASF[0]+MEASF[1],MEASF[1]/(MEASF[0]+MEASF[1]),1/MEASF[2]))
aU,e=24.16,.12; g=lambda a:VF/32**.5*(4/a**-1-1)**-1.25 if False else VF/32**.5*(4*a-1)**-1.25
print('muon from the strength of the forces: v (4/alpha_U - 1)^(-5/4)/sqrt32 = %.1f +- %.1f MeV at v_R ; measured, run up: %.1f'%(1e3*g(aU),1e3*abs(g(aU+e)-g(aU-e))/2,1e3*P['y'][5]*VF))
print('M = %.2e GeV ; partners of c %.1e, of u above M ; top partner parts %s v_R ; W_R %.3f v_R ; d,s,b partners %s ; e,mu,tau partners %s GeV'%(z['M'],z['Mc'],{k:round(v,2) for k,v in z['parts'].items()},z['WR'],['%.1e'%(x*z['vR']) for x in z['tens'][0]],['%.1e'%(x*z['vR']) for x in z['tens'][1]]))
a=RN_inv(P['o']); print('1/alpha_Y, 1/alpha_2, 1/alpha_3 at v_R (Standard Model side): %.2f %.2f %.2f ; 2 pi/alpha_2 = %.0f ; 1/k = %.1f'%(*a,2*PI*a[1],1/z['k']))
# the three forces alone: which v_R do they ask for, with delta and m0 given?
from scipy.optimize import minimize_scalar
xf=lambda l:sum(((a-b)/math.hypot(.25,.07 if i==2 else .01))**2 for i,(a,b) in enumerate(zip(scales(r,x=z['m0']/math.exp(l))['inv'],MEASF)))
m=minimize_scalar(xf,bounds=(math.log(1.3e11),math.log(2.6e11)),method='bounded',options=dict(xatol=1e-4)); h=.06; s=h/math.sqrt((xf(m.x+h)+xf(m.x-h)-2*m.fun)/2); print('v_R from the three forces alone: %.2f +- %.2f 10^11 GeV (chi2 %.1f) ; from f_c = f_t: %.2f'%(math.exp(m.x)/1e11,math.exp(m.x)*s/1e11,m.fun,z['vR']/1e11))
print('muon over its unit k sqrt(delta)/2: %.4f (rule), %.4f (measured)'%(P['m'][5]/(z['k']/math.sqrt(r)/2),P['y'][5]/(z['k']/math.sqrt(r)/2)),' fK %.3f'%P['o']['fK'])
