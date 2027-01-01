"""No number at all: 1/delta^2 = 96 (three families, both kinds of states) and the factor (4/pi)^2 of a line of beads. All 24 measured numbers, and the chance that one of the cuts hits."""
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from eon import *; import beads as B
import data as D
def s23only(r): E_=env(r); P=out(r,Kof(r),E_); return s23pull(P['p'][2])**2
if __name__=='__main__':
    r=96**.5; C=(4/PI)**2; X=X22(r); X1=X22(r,1.0197); rh=rho4(r,C); v=vof(r,C); pr=(math.log(rh/2.24)/(.02/2.24))**2; pv=((v-VF)/(.125*v))**2
    print('1/delta^2 = 96, factor (4/pi)^2 = %.4f: dark energy %.3f meV (2.24(2)), v = %.0f(%.0f) GeV'%(C,rh,v,.125*v)); print('   22 numbers chi2 %.1f ; all 24: %.1f, p = %.3f ; with the twist of the quarks at m0 (1.020): %.1f, p = %.2f'%(X,X+pr+pv,ch2.sf(X+pr+pv,24),X1+pr+pv,ch2.sf(X1+pr+pv,24)))
    for n,(c,x) in dict(beads=((4/PI)**2,0),smooth=(1.,0)).items():
        for N in(90,95,96,97,120,128): q=rho4(N**.5,c); print('   %s, 1/delta^2 = %d: dark energy %.3g meV'%(n,N,q)) if N in(90,95,96,97,120,128) else 0
    cuts=[c for _,c in(('b',(8/(2*PI))**2),('s',1.),('M',4.),('b1',64.),('soft',1.4986**2),('pt',.7493**2),('sp',1.04))]; Ns=np.array([B.Nof(c) for c in cuts]); e=.0127; lo,hi=Ns.min(),Ns.max()
    print('chance: seven cuts give 1/delta^2 from %.2f to %.2f ; if the factor is anywhere in this range (even in its logarithm), one of seven falls as close to 96 as one error in %.0f %% of cases, as close as this one in %.1f %%'%(lo,hi,100*(1-(1-2*e/(hi-lo))**7),100*(1-(1-2*abs(Ns[0]-96)/(hi-lo))**7)))
    # the closed comparison: the computed v in place of the measured one
    print('closed comparison: with v = %.0f in place of 174.1 GeV all masses and the Higgs mass move together by %+.1f %%, the splittings by %+.1f %%, lifetimes as 1/v'%(v,100*(v/VF-1),100*((v/VF)**4-1)))
    import feedback as FB; x3=FB.X(r,FB.ALPHA3)[0]; print('with the two turns of the coloured wave (alpha_3): all 24 %.1f, p = %.2f'%(x3+pr+pv,ch2.sf(x3+pr+pv,24)))
    wm=2.435323e18*math.exp(-PI/2*24.16); print('mass of the W from the loops: %.0f(%.0f) GeV'%(wm,wm*PI/2*.12))
