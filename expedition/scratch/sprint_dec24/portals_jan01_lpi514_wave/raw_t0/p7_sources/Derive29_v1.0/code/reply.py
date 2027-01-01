"""Numbers asked for by the reviews of version 0.2."""
from vclock import *; from fast import *; import fast, running as RN
from scipy.optimize import minimize_scalar, brentq
R0=9.7892; E=env(R0); P0=out(R0,Kof(R0),E)
def groups(r,K=None): P=out(r,Kof(r) if K is None else K); return parts(r,P)
def opt(f,lo=9.3,hi=10.3): 
    g=min((minimize_scalar(f,bounds=(a,b),method='bounded',options=dict(xatol=1e-8)) for a,b in((lo,9.7),(9.65,9.95),(9.9,hi))),key=lambda m:m.fun); h=.002; c=(f(g.x+h)+f(g.x-h)-2*g.fun)/h**2; return g.x,(2/c)**.5,g.fun
if __name__=='__main__':
    print('1 groups, with correlations and the joined error of theta_23')
    G=[('forces, m_H',lambda q:q['forces']+q['mH'],4),('nine masses',lambda q:q['masses'],9),('quark mixing',lambda q:q['ckm'],4),('neutrinos',lambda q:q['angles']+q['split'],5),('dark energy',None,1)]
    for n,f,k in G:
        if f: x,e,c=opt(lambda r:f(groups(r))); print('   %-14s 1/delta %.4f(%.0f) chi2 %.1f for %d'%(n,x,1e4*e,c,k-1))
    f=lambda r:sum(groups(r).values()); x,e,c=opt(f); print('   without the dark energy %.4f(%.0f) chi2 %.1f for %d'%(x,1e4*e,c,21)); f2=lambda r:f(r)+((lengths(r)['rho']-2.24)/.02)**2; x,e,c=opt(f2,9.3,10.3); print('   all %.4f(%.0f) chi2 %.1f for %d'%(x,1e4*e,c,22)); print('   at 9.7892:',{a:round(float(b),2) for a,b in groups(R0).items()})
    print('2 error of masses: total error in %, and without the 0.5 % of the step:',{n:(round(100*math.hypot(E['C'][i,i]**.5,D.TH['mass']),2),round(100*E['C'][i,i]**.5,2)) for n,i in IX.items()})
    s=0.
    for n,x in zip(('Vus','Vcb','Vub'),P0['V']): a=((x-D.CKM[n][0])/D.CKM[n][1])**2; b=(x-D.CKM[n][0])**2/(D.CKM[n][1]**2+(.005*x)**2); s+=a-b; print('   0.5 %% more error on %s: pull %.2f -> %.2f'%(n,a**.5,b**.5))
    print('   chi2 falls by %.2f'%s)
    print('3 without Y^-2'); r=R0; k=r**-2/8**.5; y2=k/math.sqrt(r); Y=y2*np.array([1/r,1,r]); M=-y2*Kof(r); naive=np.sort(abs(np.linalg.svd(np.diag(Y)@np.linalg.inv(M)@np.diag(Y))[1])); print('   e mu tau in MeV at v_R, exact:',np.round(np.sort(P0['m'][[2,5,8]])*VF*1e3,3),' without Y^-2:',np.round(naive*VF*1e3,2),' Y33 over the lightest partner mass %.0f'%(Y[2]/min(abs(np.linalg.eigvalsh(M)))))
    print('4 sin^2 theta_12: change for +1 % in each number of K'); x0=simple5(R0)
    for i,n in enumerate(('W','H','c1','c3','s2')):
        a=x0.copy(); a[i]*=1.005; b=x0.copy(); b[i]*=.995; A,B=out(R0,K5(a),E)['p'],out(R0,K5(b),E)['p']; print('   %-3s %+.4f (%.1f %%) ; theta_23 %+.4f'%(n,A[0]-B[0],100*(A[0]-B[0])/P0['p'][0],A[2]-B[2]))
    print('5 up quarks: partners in powers of k'); z=predict(R0)['z']; ly=np.exp(E['ly']); k=lengths(R0)['k']; c=z['Mc']*upq(R0)[1]/ly[IX['c']]; print('   top %.2f k^3, charm %.3f(%.0f) k^2, up %.2f(%.0f) k (if its mass runs like charm\'s)'%(z['m0']/MPL/k**3,c/MPL/k**2,1e3*c/MPL/k**2*math.hypot(E['C'][IX['c'],IX['c']]**.5,.005),c*ly[IX['c']]/ly[IX['u']]/MPL/k,100*c*ly[IX['c']]/ly[IX['u']]/MPL/k*math.hypot(E['C'][IX['u'],IX['u']]**.5,.005)))
    print('6 waves at the ends: sum of l psi^2 = %.1f and %.2f ; polynomials up to second degree reach %d'%(2*(1+R0)*(4/9+1+4/R0**2),9/4+1,1+3+5))
    o=RN.measured(math.log10(z['vR']),True)[1]; a3=1/z['st'][0]; print('7 alpha_s(v_R) = 1/%.2f = %.4f, a mass of coloured lines grows by %.2f %% per factor e ; from m0 = %.2f v_R : %.4f'%(1/a3,a3,200*a3/PI,z['x'],math.exp(2*a3/PI*math.log(z['x']))))
    print('8 v^2/v_R = %.0f eV'%(VF**2/z['vR']*1e9)); print('9 muon: (delta/2)^(5/2) v = %.2f MeV, measured at v_R %.2f MeV'%((1/R0/2)**2.5*VF*1e3,ly[IX['mu']]*VF*1e3))
    print('10 top: vertex %.3f, with the share of b_L %.3f ; measured y_t(v_R) %.4f'%(z['y0'],z['yt'],ly[IX['t']]))
    K=Kof(R0); mm=np.array([2.,1,0]); low=lambda s:np.linalg.eigvalsh((K+.5*np.eye(3))*np.exp(-.5*(mm[:,None]-mm)**2*s*s))[0]-.5; s2=brentq(lambda s:low(s)-(-.493+2*.005),1e-4,.5); print('11 ends smeared over an angle: lowest eigenvalue %.4f at 6 degrees ; two errors of the data (-0.483) at %.1f degrees'%(low(math.radians(6)),math.degrees(s2)))
