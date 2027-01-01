"""Cross-check: my running cut to one loop above 173 GeV, against the full one and against two published tables."""
import running as RN, math, numpy as np
from scipy.integrate import solve_ivp
def rhs1(t,x):
    g1,g2,g3,yt,yb,yl,lam=x[:7]; k=1/(16*math.pi**2); a1,a2,a3=g1*g1,g2*g2,g3*g3; T,B,L=yt*yt,yb*yb,yl*yl; Y2=3*T+3*B+L
    Gu=17/20*a1+2.25*a2+8*a3; Gd=.25*a1+2.25*a2+8*a3; Ge=2.25*(a1+a2); bu,bd,be=k*(Y2-Gu),k*(Y2-Gd),k*(Y2-Ge)
    return [k*4.1*g1**3,-k*19/6*g2**3,-7*k*g3**3,yt*(bu+1.5*k*(T-B)),yb*(bd+1.5*k*(B-T)),yl*(be+1.5*k*L),0,bu,bu,bd,bd,be,be,1.5*k*(T+B)]
y0=RN.measured(math.log10(RN.Q0)+1e-9); R=RN.REF
def one(L):
    x0=[.35853877*math.sqrt(5/3),.64765961,1.16314,y0[0],y0[1],y0[2],.25]+[0]*7
    x=solve_ivp(rhs1,(math.log(RN.Q0),L*math.log(10)),x0,rtol=1e-9,atol=1e-12).y[:,-1]; f=np.exp(x[7:]); return np.array([x[3],x[4],x[5],y0[3]*f[1],y0[4]*f[3],y0[5]*f[5],y0[6]*f[0],y0[7]*f[2],y0[8]*f[4]]),x[:3]
A=dict(t=.5138,b=.719e-2,tau=1.0012e-2,c=1.71e-3,s=1.50e-4,mu=5.8939e-4,u=3.37e-6,d=.75e-5,e=2.7978e-6); HZ=dict(t=85.07,b=1.194,c=.283,s=.02476,d=.00124,u=.00056,tau=1.73194,mu=.101936,e=.48388e-3)
y1,g=one(12.); y2,o=RN.measured(12.,True); y2=RN.measured(12.)
print('10^12 GeV     two loops   one loop   Antusch-Hinze-Saad 2025   Huang-Zhou 2021 (m/173.95)')
for i,n in enumerate(RN.NM): print('  %-4s %.4e  %.4e  %.4e  %.4e'%(n,y2[i],y1[i],A[n],HZ[n]/173.948))
print('couplings two loops',np.round(o['g'],5),'one loop',np.round(g,5),'their table .534498 .55157 .6052')
