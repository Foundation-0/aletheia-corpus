"""The three couplings from one: two-loop running from M to 173.1 GeV.  Left-right theory SU(3)xSU(2)LxSU(2)RxU(1)_{B-L} above the right-handed W, Standard Model below.
Every multiplet enters at its own mass.  b: one loop; B: two loops from the field content; Yukawa part of the top's vertex."""
import numpy as np, math
from scipy.integrate import solve_ivp
PI=math.pi
# ---- fields: (multiplicity as Weyl or complex scalar, reps (d3,T3,C3),(d2L..),(d2R..), X^2 with X = sqrt(3/2)(B-L)/2)
R={1:(1,0,0),2:(2,.5,.75),3:(3,2,2)}; C={1:(1,0,0),3:(3,.5,4/3),8:(8,3,3)}
def contrib(kind,n,c,l,r,BL):
    d=[C[c],R[l],R[r]]; dim=c*l*r; X2=1.5*(BL/2)**2; T=[d[i][1]*dim/d[i][0] for i in range(3)]+[X2*dim]; Cs=[d[i][2] for i in range(3)]+[X2]; CG=[3,2,2,0]
    k1,k2,k3=(2/3,10/3,2) if kind=='f' else (1/3,2/3,4); b=np.array([k1*t for t in T])*n; B=np.zeros((4,4))
    for i in range(4):
        for j in range(4): B[i,j]=n*T[i]*(k3*Cs[j]*(1 if kind=='f' else 1))+(n*T[i]*k2*CG[i] if i==j and i<3 else 0)
    return b,B
def add(L): b=np.zeros(4);B=np.zeros((4,4)); [(b.__iadd__(x),B.__iadd__(y)) for x,y in (contrib(*q) for q in L)]; return b,B
GAUGE=(np.array([-11,-22/3,-22/3,0]),np.diag([-102,-136/3,-136/3,0.]))
FAM=[('f',3,3,2,1,1/3),('f',3,3,1,2,-1/3),('f',3,1,2,1,-1),('f',3,1,1,2,1)]; HIG=[('s',1,1,2,1,1),('s',1,1,1,2,-1)]
TEN=[('f',1,3,1,1,-2/3),('f',1,3,1,1,2/3)]; TEND=[('f',1,1,2,2,0)]
Up=[('f',1,3,1,1,4/3),('f',1,3,1,1,-4/3)]; Qp=[('f',1,3,2,2,-2/3),('f',1,3,2,2,2/3)]; Tr=[('f',1,1,3,1,0),('f',1,1,1,3,0)]; Oc=[('f',1,8,1,1,0)]
# same fields below the right-handed W: SM couplings (3, 2, Y in SU(5) norm) ; Y = T3R+(B-L)/2
def smc(c,l,Ys,n=1):
    b=np.zeros(3);B=np.zeros((3,3))
    for Y in Ys:
        y=.6*Y*Y; dim=c*l; T=[C[c][1]*l if c>1 else 0,R[l][1]*c if l>1 else 0,y*dim]; Cs=[C[c][2],R[l][2],y]; CG=[3,2,0]
        for i in range(3):
            b[i]+=n*2/3*T[i]
            for j in range(3): B[i,j]+=n*T[i]*2*Cs[j]+(n*T[i]*10/3*CG[i] if i==j and i<2 else 0)
    return b,B
SM=(np.array([-7,-19/6,4.1]),np.array([[-26,4.5,1.1],[12,35/6,.9],[44/5,27/10,199/50]]))
def run(aUi,k,vR,m0,mc_vR,mu_vR,v=174.104,MP=2.435323e18,yt_low=.9320,dark=(1070.,10**8.66),const=True,detail=False,yuk=1.):
    gU=math.sqrt(4*PI/aUi); M=math.sqrt(2)*gU*k*MP; WR=.40*vR; kv=k*vR
    mQ,mT,mO=3.2*vR*(m0/2.62),3.6*vR*(m0/2.62),4.5*vR*(m0/2.62)       # the parts of the top's partner at their own scale (v13.0, Table 67)
    # heavy partner of c: full 45+1; v13: vertex gU/sqrt2 run down ~ 1/2 : M_c = (v/2)(vR/2)/m_c ... from m_c/m_t = r^-5/2
    Mc=.25*v*vR/(mc_vR*v)*1.18; Mu=.25*v*vR/(mu_vR*v)*1.25
    lam=np.array([5,6,6,8.]) if const else np.zeros(4)
    y=np.array([aUi]*4)-lam/(12*PI); t1,t0=math.log(M),math.log(WR)
    def fld(mu):
        L=FAM+HIG
        for _ in range(3): L=L+TEN+TEND
        L=L+TEN+TEND+Up
        if mu>mQ: L=L+Qp
        if mu>mT: L=L+Tr
        if mu>mO: L=L+Oc
        b,B=add(L); b=b+GAUGE[0]; B=B+GAUGE[1]
        if mu>Mc: b=b+16/3
        if mu>Mu: b=b+16/3
        return b,B
    br=sorted({t1,t0,*[math.log(q) for q in(mQ,mT,mO,Mc,Mu) if WR<q<M]},reverse=True)
    yy=y
    for hi,lo in zip(br[:-1],br[1:]):
        b,B=fld(math.exp((hi+lo)/2)); mid=math.exp((hi+lo)/2)
        def f(t,x):
            a=1/x; yt2=a[1]*4*PI*.5          # vertex gU/sqrt2 : y^2 = g^2/2 per charge state
            Y=np.array([2*2,1.5*2*.5*2,1.5*2*.5*2,(2/3)*(17/10*2)*.75])*yt2*(1. if mid<mQ else 2.2)*yuk
            return -(b+ (B@a)/(4*PI) - Y/(16*PI*PI)*1.)/(2*PI)
        yy=solve_ivp(f,(hi,lo),yy,rtol=1e-8,atol=1e-10).y[:,-1]
    aY=.6*yy[2]+.4*yy[3]; z=np.array([yy[0],yy[1],aY])             # SU(5) norm
    const2=np.array([0,0,.6*2/(12*PI)]) if const else 0; z=z-const2  # MS-bar constant of SU(2)R
    thr=[math.log(173.1),math.log(WR),math.log(kv),math.log(dark[0]),math.log(dark[1])]; thr=sorted(thr,reverse=True)
    for hi,lo in zip(thr[:-1],thr[1:]):
        m=math.exp((hi+lo)/2); b,B=SM[0].copy(),SM[1].copy()
        if m>dark[0]: q=smc(1,2,(.5,-.5)); b+=q[0];B+=q[1]
        if m>dark[1]: q=smc(3,1,(-1/3,1/3)); b+=q[0];B+=q[1]
        if m>kv:
            for q in(smc(1,2,(.5,-.5),3),smc(3,1,(-1/3,1/3),3)): b=b+q[0];B=B+q[1]
        def f(t,x):
            a=1/x; yt2=.25+(yt_low**2-.25)*max(0,1-(t-5.15)/(math.log(WR)-5.15))**1.7
            return -(b+(B@a)/(4*PI)-np.array([2,1.5,1.7])*yt2/(16*PI*PI))/(2*PI)
        z=solve_ivp(f,(hi,lo),z,rtol=1e-8,atol=1e-10).y[:,-1]
    a3,a2,a1=z; aYi=a1/.6; r=dict(inv=(aYi,a2,a3),alpha=aYi+a2,s2=a2/(aYi+a2),als=1/a3,M=M)
    return r
MEAS=dict(alpha=4*PI*(1/.64765961**2+1/.35853877**2),s2=.35853877**2/(.35853877**2+.64765961**2),als=(1.1636241-.00045)**2/(4*PI))
if __name__=='__main__':
    print('measured at 173.1 GeV (full SM, MS-bar): 1/alpha %.2f  sin2 %.5f  alpha_s %.4f'%(MEAS['alpha'],MEAS['s2'],MEAS['als']))
    base=dict(aUi=24.14,k=3.695e-3,vR=10**11.27,m0=2.62,mc_vR=1.669e-3,mu_vR=3.216e-6)
    for c in(True,False):
        x=run(**base,const=c); print('constants',c,'1/alpha_Y,2,3 = %.2f %.2f %.2f'%x['inv'],'(v13 Eq. (118): 97.8 29.9 9.33) ; 1/alpha %.2f sin2 %.4f als %.4f M %.2e'%(x['alpha'],x['s2'],x['als'],x['M']))
    x0=np.array(run(**base)['inv'])
    for q,h,nm in(('aUi',.2,'1/alpha_U'),('k',None,'ln k'),('vR',None,'ln vR'),('m0',None,'ln m0')):
        d=dict(base); d[q]=base[q]+h if h else base[q]*1.05; print('  slopes',nm,np.round((np.array(run(**d)['inv'])-x0)/(h or math.log(1.05)),2))
