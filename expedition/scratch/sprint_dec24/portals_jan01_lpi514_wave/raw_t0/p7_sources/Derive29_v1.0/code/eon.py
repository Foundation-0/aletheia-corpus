"""The optimum over a whole eon: what the global twist fixes (v) and what it cannot fix (delta).
1  free ends: the action per volume and time P(w) of a twist with rate w is stationary for all times if P'(w) = 0 -> held rate, pressure = - density, density = -P : the rates of different moments are independent
2  the gap: P = M^2 w^2 (1 + 2k ln(w/M) - k) has its optimum at w = M exp(-1/2k) and there -P = k exp(-1/k) M^4
3  other ways to count the optimum (number of turns fixed, length of the eon or v free): factors between the two densities and the v they give
4  delta: everything falls with 1/delta, so one value for the whole eon has no optimum ; rolling delta would move alpha
5  the one number as dark energy, or as length of the eon ; 6  no number: 60 degrees"""
from vclock import *; from fast import env,out,parts,Kof,simple5,K5; import low, vclock
from scipy.optimize import minimize, minimize_scalar; from scipy.stats import chi2 as ch2
R0=9.7892; fa=vclock.RL*vclock.strong(.11809)(1.)/vclock.mp; hbar=6.582119569e-16; YR=3.15576e7
def rho4(r,C=1.): return lengths(r)['rho']*C**.25
def vfrom(target):  # v for which the clock's density^(1/4) is target (meV)
    return brentq(lambda s:vclock.clock(vclock.me*s,vclock.mp*vclock.L3(s)/vclock.L0*fa)/target-1,.3,3)*VF
def rgap(target,C=1.): return brentq(lambda r:rho4(r,C)-target,9.5,10.1)
def X22(r,tw=1.):
    E=env(r); P=out(r,Kof(r),E,-.5*np.eye(3)+(1+r)*np.diag([0,0,1.])+tw*np.diag([2.,1,0]),.5*tw); return sum(parts(r,P).values())
if __name__=='__main__':
    print('1 held rate'); w0=7.; P=lambda w:-.5*w*w+.25*w**4/w0**2; n=200; t=np.linspace(0,1,n+1); a3=(.2+3*(t[1:]+t[:-1])/2)**2       # free ends: the rates of different moments are independent, whatever the growth a^3 of space
    w=np.array([minimize_scalar(lambda q:x*P(q),bounds=(.1,20),method='bounded',options=dict(xatol=1e-10)).x for x in a3]); print('   space grows %.0f-fold ; rate %.6f to %.6f for w0 = 7 ; density -P over w0^2/4: %.6f ; pressure over density -1'%(a3[-1]/a3[0],w.min(),w.max(),-P(w.mean())/(w0**2/4)))
    print('2 gap'); k=lengths(R0)['k']; f=lambda x,k:math.exp(2*x)*(1+2*k*x-k)
    for kk in(.05,.1,k): g=minimize_scalar(lambda x:f(x,kk)*math.exp(1/kk),bounds=(-.5/kk-2,-.5/kk+2),method='bounded',options=dict(xatol=1e-12)); print('   k %.5f : ln w %.5f (-1/2k = %.5f) ; -P / (k e^(-1/k)) = %.6f'%(kk,g.x,-.5/kk,-g.fun/kk))
    De=MPL*1e9*math.exp(-.5/k); print('   1/k %.2f ; rate Delta = %.3e eV, one turn in %.2f Gyr ; electron: F = %.3e eV, F m_e = %.4e eV^2, 2 sqrt(k) M Delta = %.4e eV^2'%(1/k,De,2*PI*hbar/De/YR/1e9,2*(2.243e-3)**2/vclock.me/1e9,2*(2.243e-3)**2,2*math.sqrt(k)*MPL*1e9*De))
    print('3 ways to count'); s=math.log(vclock.clock(vclock.me*1.02,vclock.mp*vclock.L3(1.02)/vclock.L0)/vclock.clock(vclock.me*.98,vclock.mp*vclock.L3(.98)/vclock.L0))*4/math.log(1.02/.98); print('   density of the clock goes as v^%.3f'%s)
    for nm,tw,gap in(('one energy, two formulas',1.,1.),('turns fixed, length free (twist = vacuum, both count)',.5,.5),('turns fixed, v free',1/(s-1)/(1+1/(s-1)),1/(1+1/(s-1)))): print('   %-54s twist %.3f and gap %.3f of the dark energy: v = %.0f GeV, 1/delta = %.4f, chi2 of the other 22 %.1f'%(nm,tw,gap,vfrom(2.24*tw**.25),rgap(2.24*gap**.25),X22(rgap(2.24*gap**.25))))
    print('4 delta'); h=.01; A=[low.lowforce(predict(q)) for q in(R0-h,R0+h)]; L=[vclock.strong(float(a['asZ']))(1.) for a in A]; dl=math.log((R0+h)/(R0-h)); mpv=math.log(L[1]/L[0])/dl; q=2*math.sqrt(8)*R0*R0+2; dv=(math.log(vof(R0+h))-math.log(vof(R0-h)))/dl; gam=math.log(vclock.L3(1.02)/vclock.L3(.98))/math.log(1.02/.98); pal=(math.log(A[0]['alpha0'])-math.log(A[1]['alpha0']))/dl
    E=[env(R0-h),env(R0+h)]; me_=(math.log(out(R0+h,Kof(R0+h),E[1])['m'][8])-math.log(out(R0-h,Kof(R0-h),E[0])['m'][8]))/dl
    print('   d ln / d ln(1/delta): dark energy %.0f ; proton %.0f at fixed v, %.0f with v from the clock ; electron %.1f and %.0f ; v %.0f'%(-q,mpv,mpv+gam*dv,me_,me_+dv,dv)); print('   check with the clock: 3 (electron + proton) - alpha = %.1f ; 0.1 %% in delta is %.1f %% in v'%(3*(me_+dv+mpv+gam*dv)-pal,-.1*dv))
    lam=q/math.sqrt(2); dN=3/lam/math.sqrt(2); da=(A[1]['alpha0']-A[0]['alpha0'])/dl/137.07*dN*67.4/3.0857e19*YR; print('   if nothing held delta: slope %.0f in units of Planck, alpha would change by %.1e a year'%(lam,da))
    g=minimize_scalar(X22,bracket=(9.78,9.80)); hh=.004; er=(2/((X22(g.x+hh)+X22(g.x-hh)-2*g.fun)/hh**2))**.5; print('   the other 22 alone: 1/delta = %.4f(%.0f), chi2 %.1f -> dark energy %.2f (%.2f to %.2f) meV ; factor in front %.2f (%.2f to %.2f)'%(g.x,1e4*er,g.fun,rho4(g.x),rho4(g.x+er),rho4(g.x-er),*[(2.24/rho4(x))**4 for x in(g.x,g.x-er,g.x+er)]))
    v_=vof(g.x); dv_=(vof(g.x-er)-vof(g.x+er))/2; print('   with delta from the other 22 numbers: v = %.0f GeV ; error from delta %.0f, from the strong scale %.0f ; together %.0f'%(v_,dv_,.125*v_,math.hypot(dv_,.125*v_)))
    print('5 one number'); rL=[rgap(x) for x in(2.22,2.24,2.26)]; print('   dark energy 2.24(2) meV -> 1/delta = %.4f (%.4f to %.4f), delta = %.6f ; v = %.1f'%(rL[1],rL[0],rL[2],1/rL[1],vof(rL[1])))
    rho=(2.24e-3)**4; H=math.sqrt(rho/3)/(MPL*1e9); T1=hbar/H/YR/1e9; print('   1/H_Lambda = %.2f Gyr ; ln(M/H) = %.2f'%(T1,math.log(MPL*1e9/H)))
    for T in(30,65,93,100): print('   eon of %3d Gyr = %.2f / H_Lambda ; ln(T M) = %.2f ; turns of the electron %.2e'%(T,T/T1,math.log(T/T1*MPL*1e9/H),vclock.me*1e9*T*1e9*YR/hbar/2/PI))
    g=lambda T,ka:brentq(lambda r:hbar/(math.sqrt((rho4(r)*1e-3)**4/3)/(MPL*1e9))/YR/1e9-T/ka,8.5,11); print('   delta from the length of the eon, T = 5.30/H: T 93 -> %.4f ; T 46 -> %.4f ; T 186 -> %.4f ; T 30 to 100 Gyr -> %.4f to %.4f'%tuple(g(T,5.305) for T in(93,46.5,186,30,100)))
    print('6 no number'); print('   60 degrees: delta = (1 - sqrt(13/27))/3 = %.6f = 1/%.5f ; others 22: chi2 %.1f, twist of the quarks at m0 %.1f'%((1-math.sqrt(13/27))/3,R60,X22(R60),X22(R60,1.0197)))
    for C in(1.,2.):
        rh=rho4(R60,C); v=vof(R60,C); p=(math.log(rh/2.24)/(.02/2.24))**2+((v-VF)/(.125*v))**2; print('   factor %.0f in front: %.3f meV, v = %.1f GeV ; all 24: chi2 %.1f (p %.3f) ; with the twist at m0 %.1f (p %.2f)'%(C,rh,v,X22(R60)+p,ch2.sf(X22(R60)+p,24),X22(R60,1.0197)+p,ch2.sf(X22(R60,1.0197)+p,24)))
    c=(2.24/rho4(R60))**4; print('   factor wanted: %.2f(%.0f)'%(c,100*c*4*.02/2.24))
