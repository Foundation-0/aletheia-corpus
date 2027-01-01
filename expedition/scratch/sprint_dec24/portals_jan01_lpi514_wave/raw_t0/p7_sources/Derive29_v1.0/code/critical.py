"""Does a critical point of the Higgs coupling select delta? (test proposed by Neon)
lambda(v_R) = 0 is already used. Continue the Standard Model above v_R as if nothing new came, and ask where beta_lambda vanishes: at M, or at the Planck mass, for some delta?"""
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from eon import *
import low, running as RN; from scipy.integrate import solve_ivp
def start(r,yt=.5,lam0=-.0019):        # three strengths computed from delta, y_t = 1/2, lambda/2 = -0.0019 at v_R
    P=predict(r); z=P['z']; y,o=RN.measured(math.log10(z['vR']),True,**extra(z)); g=o['g']; i=[4*PI/(.6*g[0]**2),4*PI/g[1]**2,4*PI/g[2]**2]; i=np.array(i)+(z['inv']-MEASF); return z,[math.sqrt(4*PI/(.6*i[0])),math.sqrt(4*PI/i[1]),math.sqrt(4*PI/i[2]),yt,y['b'],y['tau'],2*lam0]
def zero(r,**kw):     # log10 of the scale where beta_lambda = 0, and lambda there
    z,x=start(r,**kw); t0=math.log(z['vR']); S=solve_ivp(RN.rhs,(t0,math.log(1e20)),x+[0]*8,args=(0,0,[math.log(z['k']*z['vR'])],[math.log(z['md'])]),rtol=1e-9,atol=1e-12,dense_output=True)
    t=np.linspace(t0,math.log(1e20),600); l=S.sol(t)[6]; i=int(np.argmin(l)); return t[i]/math.log(10),l[i]/2
if __name__=='__main__':
    z,x=start(R0); print('at v_R = %.2e GeV: g1 g2 g3 = %s, y_t = .5'%(z['vR'],np.round(x[:3],4)))
    y,o=RN.measured(math.log10(z['vR']),True,**extra(z)); print('measured there: g %s, y_t %.4f, lambda/2 %.4f'%(np.round(o['g'],4),y['t'],o['lam']/2))
    print('log10 M = %.2f, reduced Planck mass %.2f, Planck mass %.2f'%(math.log10(z['M']),math.log10(MPL),math.log10(MPL*math.sqrt(8*PI))))
    for r in(9.0,9.5,9.789,10.,10.5): a=zero(r); print('   1/delta %.3f: beta_lambda = 0 at 10^%.2f GeV, lambda/2 = %.4f'%(r,*a))
    for yt in(.49,.50,.51,.52): a=zero(R0,yt=yt); print('   y_t(v_R) = %.2f: 10^%.2f GeV'%(yt,a[0]))
    f=lambda y:zero(R0,yt=y)[0]-math.log10(MPL); print('   to have the zero at the reduced Planck mass: y_t(v_R) = %.3f ; at M: %.3f'%(brentq(f,.40,.60),brentq(lambda y:zero(R0,yt=y)[0]-math.log10(z['M']),.35,.55)))
    g=lambda r,y=.5:zero(r,yt=y)[0]-math.log10(predict(r)['z']['M']); a=[brentq(lambda r:g(r,y),9.2,11.5,xtol=1e-4) for y in(.5,.497,.503)]; print('   beta_lambda = 0 at M itself: 1/delta = %.2f (%.2f to %.2f for the measured top within its error)'%(a[0],min(a),max(a)))
    b=brentq(lambda r:zero(r)[0]-math.log10(MPL),9.5,12.,xtol=1e-4); print('   at the reduced Planck mass: 1/delta = %.2f'%b)
