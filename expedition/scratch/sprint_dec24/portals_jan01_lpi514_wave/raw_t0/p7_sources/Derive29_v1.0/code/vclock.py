"""The weak scale from two formulas for the dark energy.
twist: rho = k exp(-1/k) M_Pl^4, a pure number of delta ; clock: rho = F^2 m_e^2/4 with the stiffness F = m_p/g_H^2, g_H^4 = alpha/(G m_e m_p) (electric over gravitational force in hydrogen) -> rho = G (m_e m_p)^3/(4 alpha).
m_e goes with v ; m_p with the strong scale Lambda_3, which the coupling at high energy and the three heavy thresholds fix (own four-loop running)."""
from fit import *; from scipy.integrate import quad
me,mp,al=.51099895e-3,.93827209,1/137.035999; G=1/(8*PI*MPL**2); clock=lambda a,b,c=al:(G*(a*b)**3/(4*c))**.25*1e12
def strong(als):       # function s -> Lambda_3 (MS-bar, three flavours) for v = s*VF with the coupling at 10^9 GeV fixed by alpha_s(M_Z) = als at s = 1
    mt,mb,mc=163.,4.18,1.27; a=RN.runa(als/PI,91.1879,mt,5); hi=RN.runa(a,mt,1e9,6); b=RN.beta(3)
    def L3(s):
        a=RN.runa(hi,1e9,mt*s,6); a=RN.dec(RN.runa(a,mt*s,mb*s,5),4); a=RN.dec(RN.runa(a,mb*s,mc*s,4),3)
        f=lambda x:1/x**2/(b[0]+x*(b[1]+x*(b[2]+x*b[3])))-1/(b[0]*x*x)+b[1]/(b[0]**2*x); return mc*s*math.exp(-(1/(b[0]*a)+b[1]/b[0]**2*math.log(b[0]*a)-quad(f,0,a)[0])/2)
    return L3
L3=strong(.1180); L0=L3(1.); RL=.93827/.338       # m_p over Lambda_3: lattice, Lambda_3 = 338(12) MeV
import low
def at(r):      # alpha_s(M_Z), alpha at rest and the electron's mass for the measured v, all computed from delta (version 0.3 held alpha_s fixed here; found by Neon and by the main session)
    P=predict(r); A=low.lowforce(P); return float(A['asZ']),1/float(A['alpha0']),float(low.lowmass(P)['e'])
_S={}
def strongs(a):
    a=round(a,7)
    if a not in _S: _S[a]=strong(a)
    return _S[a]
def vof(r,C=1.,fac=1.,mpmeas=False):       # C: factor in front of k exp(-1/k) ; fac: error of the strong scale ; mpmeas: the measured proton mass in place of the computed one
    a,al_,me_=at(r); L=strongs(a); f=lambda s:clock(me_*s,mp if mpmeas else RL*L(s)*fac,al_)/(lengths(r)['rho']*C**.25)-1; lo,hi=.999,1.001
    while f(lo)>0 and lo>.1: lo*=.9
    while f(hi)<0 and hi<20: hi*=1.1
    return brentq(f,lo,hi,xtol=1e-8)*VF
if __name__=='__main__':
    print('clock with measured m_e, m_p, alpha, G: %.4f meV ; measured %.2f(%.0f)'%(clock(me,mp),D.RHO[0],100*D.RHO[1])); print('Lambda_3 = %.0f MeV for alpha_s = 0.1180, %.0f for 0.1181 ; m_p = %.0f MeV with the lattice ratio ; d ln Lambda_3/d ln v = %.3f'%(1e3*L0,1e3*strong(.11809)(1.),1e3*RL*strong(.11809)(1.),math.log(L3(1.05)/L3(.95))/math.log(1.05/.95)))
    for nm,r in(('all data',9.7892),('without dark energy',9.7947),('60 degrees',R60),('seven statements (0.1)',RSTAR)): print('%-24s r %.5f twist %.4f meV : v = %.1f GeV'%(nm,r,lengths(r)['rho'],vof(r)))
    e=5e-4; s=(math.log(vof(9.7892*(1+e)))-math.log(vof(9.7892*(1-e))))/(2*e); print('d ln v/d ln r = %.0f ; with the measured proton mass v = %.1f GeV ; 4 %% in m_p moves v by %.1f %%'%(s,vof(9.7892,mpmeas=True),100*(vof(9.7892,fac=1.04)/vof(9.7892)-1))); print('delta from v = 174.104: r = %.5f'%brentq(lambda r:vof(r)-VF,9.77,9.81))
    print('other known forms: Beck (G^2/hbar^4)(m_e/alpha)^6 as Lambda: rho^(1/4) = %.3f meV'%((G*(me/al)**6/(8*PI))**.25*1e12))
    # the error of v: the strong coupling computed from delta has an error of 0.25 in 1/alpha_3, and m_p over Lambda_3 is known to 3.5 %
    def vas(a,f=1.): L=strong(a); return brentq(lambda s:clock(me*s,RL*L(s)*f)/lengths(9.7892)['rho']-1,.3,3)*VF
    aZ=lambda inv:PI*RN.runa(1/inv/PI,173.1,91.1879,5); c0=vas(.11809); e1=(vas(aZ(9.28+.25))-vas(aZ(9.28-.25)))/2; e2=(vas(.11809,.965)-vas(.11809,1.035))/2; L_=lambda a:strong(a)(1.)
    print('v = %.1f GeV ; step error of 1/alpha_3 (alpha_s %.4f to %.4f) moves the strong scale by %.0f %% and v by %.1f ; lattice ratio %.1f ; together %.0f'%(c0,aZ(9.28+.25),aZ(9.28-.25),100*(L_(aZ(9.28-.25))-L_(aZ(9.28+.25)))/2/L_(.11809),e1,e2,math.hypot(e1,e2)))
    g=lambda rho:brentq(lambda s:clock(me*s,mp*L3(s)/L0)/rho-1,.3,3)*VF; print('with the measured proton mass: v = %.1f ; 2.24(2) meV gives %.1f, 0.6 %% in the electron %.1f ; together %.1f'%(vof(9.7892,mpmeas=True),(g(2.26)-g(2.22))/2,.006*3/3.853*VF,math.hypot((g(2.26)-g(2.22))/2,.006*3/3.853*VF)))
