"""The down quark is 5.6 % too heavy.  Which changes of Q = diag(m') - 1/2 + i/2 [m,K] help?
1  a factor f on parts of Q, free and at the value that running from m0 to v_R gives
2  a rotation of the up quarks u - c: the classical angle sqrt(m_u/m_c), and the best small one
3  the own masses of Q left free"""
from fast import *; from model import mixing, light, neutrinos, upq
from scipy.optimize import minimize, minimize_scalar; from scipy.stats import chi2 as ch2
I3=np.eye(3); e3=np.diag([0,0,1.]); mm=np.diag([2.,1,0]); W3=np.diag([1.,0,-1]); R0=9.7892; E0=env(R0); F0=1.0197
RHO=((lengths(R0)['rho']-2.24)/.02)**2
def X(own,half,K=None):
    P=out(R0,Kof(R0) if K is None else K,E0,own,half); return sum(parts(R0,P).values())+RHO,P
CASES={'all but the -1/2':lambda f:(-.5*I3+f*((1+R0)*e3+mm),.5*f),'twist part m + i/2[m,K]':lambda f:(-.5*I3+(1+R0)*e3+f*mm,.5*f),'whole Q':lambda f:(f*(-.5*I3+(1+R0)*e3+mm),.5*f),'commutator alone':lambda f:(-.5*I3+(1+R0)*e3+mm,.5*f),'-1/2 alone':lambda f:(-.5*f*I3+(1+R0)*e3+mm,.5)}
def outu(su,phi,K):       # V = R_u^+ U_d with a rotation su, phase phi between u_L and c_L
    r=R0; k=r**-2/8**.5; y2=k/math.sqrt(r); Y=y2*np.array([1/r,1,r]); own=-.5*I3+(1+r)*e3+mm; ml,Ul,Nl=light(-y2*K,Y); mq,Uq,_=light(-y2*(own+.5j*(W3@K-K@W3)),Y)
    A=np.diag([1,1,math.sqrt(1-E0['shQ'])])@Uq@np.diag(mq); u,s,_=np.linalg.svd(A); i=np.argsort(s); mq,Uq=s[i],u[:,i]; cu=math.sqrt(1-su*su); Uq=np.array([[cu,-su*np.exp(1j*phi),0],[su*np.exp(-1j*phi),cu,0],[0,0,1]])@Uq
    P=out(r,K,E0); V=mixing(Uq); P=dict(P); P['V']=(V[0],V[1]/E0['fV'],V[2]/E0['fV'],V[3]); return sum(parts(r,P).values())+RHO,P
if __name__=='__main__':
    print('1 a factor on parts of Q, 1/delta = %.4f'%R0); pc=lambda P:[100*(P['m'][IX[q]]/math.exp(E0['ly'][IX[q]])-1) for q in 'dsb']
    for n,F in CASES.items():
        g=minimize_scalar(lambda f:X(*F(f))[0],bounds=(.9,1.1),method='bounded',options=dict(xatol=1e-8)); h=.002; er=(2/((X(*F(g.x+h))[0]+X(*F(g.x-h))[0]-2*g.fun)/h**2))**.5; b,P=X(*F(F0))
        print('   %-24s: best f %.4f(%.0f) chi2 %.1f ; f = %.4f: chi2 %.1f, p %.2f ; d s b %+.1f %+.1f %+.1f %% ; V %.4f %.4f %.5f %.1f'%(n,g.x,1e4*er,g.fun,F0,b,ch2.sf(b,22),*pc(P),*P['V']))
    K=Kof(R0); up=upq(R0); sn=math.sqrt(up[0]/up[1]); S=[outu(sn,math.radians(p),K)[0] for p in range(0,360,5)]; print('2 up quarks turned by sqrt(m_u/m_c) = %.4f: lowest chi2 over all phases %.0f'%(sn,min(S)))
    B=min((minimize(lambda q:outu(min(abs(q[0]),.3),q[1],K)[0],[s,p],method='Nelder-Mead',options=dict(xatol=1e-8,fatol=1e-7,maxiter=3000)) for s in(.002,.008) for p in(.8,2.4,4.,5.5)),key=lambda m:m.fun); print('   best angle %.4f : chi2 %.1f, no rotation %.1f ; m_d then %+.1f %%'%(abs(B.x[0]),B.fun,outu(0.,0.,K)[0],pc(outu(abs(B.x[0]),B.x[1],K)[1])[0]))
    g=lambda q:sum(parts(R0,out(R0,K5(q),E0)).values())+RHO
    x,f=best(lambda q:outu(sn,q[5],K5(q[:5]))[0],np.r_[simple5(R0),0.],n=3); print('   classical angle, five numbers of K and the phase free: chi2 %.0f'%f)
    f=lambda q:X(np.diag(q),.5)[0]; x=best(f,np.array([1.5,.5,R0+.5]),n=5); C=curve(f,x[0],3e-3); print('3 own masses of Q free: chi2 %.1f ;'%x[1],' '.join('%.3f(%.0f)'%(a,1e3*b) for a,b in zip(x[0],np.sqrt(np.diag(C)))),'for 3/2, 1/2, %.3f'%(R0+.5))
