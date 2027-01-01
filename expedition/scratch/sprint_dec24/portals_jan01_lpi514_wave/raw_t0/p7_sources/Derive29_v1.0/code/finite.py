"""An eon that ends: flat space with matter and a field that rolls down a straight slope, V = 3 M^2 H^2 (V0 - s phi/M) (example of Astra, calculated anew).
1  length of the eon T H_Lambda for a slope s ; H_Lambda from today's dark energy
2  if the electron's clock makes g_H^4 = alpha/(G m_e m_p) radians in an eon (Dirac's large number), T H_Lambda = sqrt(2 pi alpha m_p/3 m_e) : a third equation, which would fix delta for a given slope
3  one source for the twist part of the quarks' matrix: symmetric part of m (1 + K J) on three real tens"""
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from eon import *
from scipy.integrate import solve_ivp; import low
MU=.315/.685
def eon(s,mu=MU,full=False):
    def life(V0):       # integrate from matter era to a = 1, return dark energy today ; time in 1/H_Lambda
        a0=1e-3; t0=2/3*a0**1.5/math.sqrt(mu); y0=[math.log(a0),.5*s*t0*t0,s*t0]
        H=lambda y:math.sqrt(max(mu*math.exp(-3*y[0])+y[2]**2/6+V0-s*y[1],0))
        f=lambda t,y:[H(y),y[2],-3*H(y)*y[2]+3*s]; e=lambda t,y:y[0]; e.terminal=True; e.direction=1
        q=solve_ivp(f,(t0,50),y0,events=e,rtol=1e-10,atol=1e-12,max_step=.05); y=q.y[:,-1]; return y[2]**2/6+V0-s*y[1],q.t[-1],y
    V0=brentq(lambda V:life(V)[0]-1,1.,3.,xtol=1e-11); _,t1,y=life(V0)
    g=lambda t,z:[z[1],-3*z[1]*z[3]+3*s,z[3]*z[2],-1.5*mu*z[2]**-3-.5*z[1]**2]       # phi, phi', a, h with h' from the second equation
    h1=math.sqrt(mu+1); z0=[y[1],y[2],1.,h1]; e=lambda t,z:z[2]-1e-3; e.terminal=True; e.direction=-1
    q=solve_ivp(g,(t1,200),z0,events=e,rtol=1e-10,atol=1e-12,max_step=.05); T=q.t[-1]; kin=y[2]**2/6; w0=(kin-(1-kin))/1.
    return (T,w0,V0) if full else T
def third(r,fac=1.):      # sqrt(2 pi alpha m_p/(3 m_e)) from delta alone, v from the global twist
    v=vof(r,fac=fac); x=v/VF; a,al,m=vclock.at(r); mp=vclock.RL*vclock.strongs(a)(x)*fac; me=m*x; return math.sqrt(2*PI*al*mp/(3*me)),mp,me,v
if __name__=='__main__':
    print('1',' ; '.join('slope %.2f: T H = %.3f, w0 = %.3f'%(s,*eon(s,full=True)[:2]) for s in(.25,.5,1.))); need=math.sqrt(2*PI*al*mp/(3*me)); print('   measured alpha, m_p, m_e: T H = %.3f, that is %.0f Gyr ; slope %.4f'%(need,need*17.53,brentq(lambda s:eon(s)-need,.4,.6,xtol=1e-6)))
    print('   other matter, slope 1/2: '+' '.join('Omega_m %.2f: %.3f'%(o,eon(.5,o/(1-o))) for o in(.28,.30,.33)))
    print('2 third equation'); k=eon(.5)
    for r in(9.7892,): a=third(r); print('   at 1/delta = %.4f: T H = %.3f, m_p %.1f MeV, m_e %.4f MeV, v %.1f'%(r,a[0],1e3*a[1],1e3*a[2],a[3]))
    f=lambda r,q=1.:third(r,q)[0]; s=(math.log(f(9.80))-math.log(f(9.78)))/math.log(9.80/9.78); print('   d ln(T H)/d ln(1/delta) = %.0f'%s); R,Rp,Rm=[brentq(lambda r:f(r,q)-k,lo_,hi,xtol=1e-6) for q,lo_,hi in((1.,9.72,9.88),(1.17,9.68,9.88),(.86,9.72,9.93))]
    print('   slope 1/2 and no number put in: 1/delta = %.4f (%.4f to %.4f when the strong scale moves by its error, +17 and -14 %%) ; v = %.0f GeV ; dark energy %.2f meV'%(R,min(Rp,Rm),max(Rp,Rm),vof(R),rho4(R)))
    print('   chi2 of the other 22 there: %.1f'%X22(R))
    print('3 one source'); rng=np.random.default_rng(0); m=np.diag([2.,1,0]); J=np.zeros((10,10)); PC=np.zeros((10,10))
    for i in range(3): J[2*i,2*i+1]=-1; J[2*i+1,2*i]=1; PC[2*i,2*i]=PC[2*i+1,2*i+1]=1
    K=Kof(R0); S=np.kron(m,np.eye(10))@(np.kron(np.eye(3),PC)+np.kron(K,J)); S=(S+S.T)/2; G=np.kron(m,PC)+np.kron(m@K-K@m,J)/2; print('   symmetric part of m (1 + K J) against m + [m,K] J/2 : %.1e'%abs(S-G).max())
    M=np.kron(K,np.eye(10)-PC)+np.kron(-.5*np.eye(3)+(1+R0)*np.diag([0,0,1.]),PC)+G; w=np.sort(np.linalg.eigvalsh(M)); Q=np.diag([1.5,.5,R0+.5])+.5j*(m@K-K@m); want=np.sort(np.r_[np.repeat(np.linalg.eigvalsh(K),4),np.repeat(np.linalg.eigvalsh(Q),6)]); print('   real symmetric 30 x 30 matrix: eigenvalues are four times those of K and six times those of Q: %.1e'%abs(w-want).max())
    y=lambda x,b=1.:brentq(lambda q:q*q-1-b*x/4*q**(b-2),1e-3,3.); x0=.049/.70*.875*.51099895/938.272; z=.886; print('4 if the electron\'s mass followed the rate of the twist: change of m_e/m_p since z = %.2f: %.1e'%(z,y(x0*(1+z)**3)-y(x0)))
