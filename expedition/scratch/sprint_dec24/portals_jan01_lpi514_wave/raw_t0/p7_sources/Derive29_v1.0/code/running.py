"""Measured masses, mixings and forces run up to a high scale in the Standard Model.
Quarks: four-loop QCD from 2 GeV, m_c, m_b to m_t; leptons: QED from the pole; above m_t two loops in everything, three in g3.
Inputs: PDG 2026 (quark masses, CKM, constants); top-scale couplings from Buttazzo et al. 2013, doi:10.1007/JHEP12(2013)089."""
import numpy as np, math
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq
V=174.104; z3=1.2020569; z4=math.pi**4/90; z5=1.0369278
# ---------- QCD below m_t, a = alpha_s/pi
def beta(n): 
    b=(11-2*n/3,102-38*n/3,2857/2-5033*n/18+325*n*n/54,149753/6+3564*z3-(1078361/162+6508*z3/27)*n+(50065/162+6472*z3/81)*n*n+1093*n**3/729); return [x/4**(i+1) for i,x in enumerate(b)]
def gam(n): return [1,(202/3-20*n/9)/16,(1249+(-2216/27-160*z3/3)*n-140*n*n/81)/64,(4603055/162+135680*z3/27-8800*z5+(-91723/27-34192*z3/9+880*z4+18400*z5/9)*n+(5242/243+800*z3/9-160*z4/3)*n*n+(-332/243+64*z3/27)*n**3)/256]
def runa(a,m1,m2,n):
    b=beta(n); s=solve_ivp(lambda t,x:[-x[0]**2*(b[0]+x[0]*(b[1]+x[0]*(b[2]+x[0]*b[3])))],(0,2*math.log(m2/m1)),[a],rtol=1e-11,atol=1e-14); return s.y[0,-1]
def mfac(a1,a2,n):   # m(2)/m(1)
    b,g=beta(n),gam(n); f=lambda x:(g[0]+x*(g[1]+x*(g[2]+x*g[3])))/(x*(b[0]+x*(b[1]+x*(b[2]+x*b[3])))); return math.exp(quad(f,a1,a2,epsabs=1e-13)[0])
def dec(a,nl): return a*(1+11/72*a*a+(564731/124416-82043*z3/27648-2633*nl/31104)*a**3)
def decm(a): return 1-89/432*a*a    # m(nl) = m(nl+1) * (1+89/432 a^2)
def qcd(als,mc,mb,mu):  # masses at mu=Mt (5 flavours) per unit of m(2 GeV), m(mc), m(mb)
    a5z=als/math.pi; a5b=runa(a5z,91.1879,mb,5); a5t=runa(a5z,91.1879,mu,5); a4b=dec(a5b,4); a4c=runa(a4b,mb,mc,4); a42=runa(a4b,mb,2.,4)
    f45=decm(a5b); light=mfac(a42,a4b,4)*f45*mfac(a5b,a5t,5); charm=mfac(a4c,a4b,4)*f45*mfac(a5b,a5t,5); return light,charm,mfac(a5b,a5t,5),a5t*math.pi
# ---------- leptons: pole -> MSbar at mu with QED (e, mu, tau and quarks in the running of alpha, effective light-quark thresholds)
def lepton(M,mu):
    thr=[(.000511,1,1),(.10566,1,1),(1.77693,1,1),(.15,4/9,3),(.20,1/9,3),(.45,1/9,3),(1.5,4/9,3),(4.8,1/9,3)]
    def al(q): return 1/(137.036-sum(n*c*2/(3*math.pi)*math.log(q/m) for m,c,n in thr if q>m))
    m=M*(1-al(M)/math.pi); return m*math.exp(-quad(lambda t:2*al(math.exp(t))/math.pi*.75*1.0,math.log(M),math.log(mu),limit=400)[0]*1.0)
# ---------- SM above m_t ; y = (g1,g2,g3,yt,yb,ytau,lam[V=lam/2 |H|^4], log u,c,d,s,e,mu, log Vcb)
def rhs(t,x,nd=0,nl=0,L3=0,Ld=0):      # L3, Ld: ln(mass) or list of ln(mass) of extra coloured triplets, weak doublets (Dirac)
    g1,g2,g3,yt,yb,yl,lam=x[:7]; k=1/(16*math.pi**2); n=3; a1,a2,a3=g1*g1,g2*g2,g3*g3; T,B,L=yt*yt,yb*yb,yl*yl
    D=float(sum(1 for q in np.atleast_1d(Ld) if t>q>0)); Q=float(sum(1 for q in np.atleast_1d(L3) if t>q>0))
    b1=41/10+D*.4+Q*4/15; b2=-19/6+D*2/3; b3=-7+Q*2/3
    dg1=k*g1**3*(b1+k*(199/50*a1+27/10*a2+44/5*a3-17/10*T-.5*B-1.5*L)); dg2=k*g2**3*(b2+k*(9/10*a1+35/6*a2+12*a3-1.5*T-1.5*B-.5*L)); dg3=k*g3**3*(b3+k*(11/10*a1+4.5*a2-26*a3-2*T-2*B)+k*k*32.5*a3*a3)
    Y2=3*T+3*B+L; X4=2.25*(3*T*T+3*B*B+L*L-2/3*T*B); Y4=(17/20*a1+2.25*a2+8*a3)*T+(.25*a1+2.25*a2+8*a3)*B+.75*(a1+a2)*L
    G4u=(9/200+29/15+29/150*(D+Q*2/3))*a1*a1-9/20*a1*a2+19/15*a1*a3-(35/4-3-D/2)*a2*a2+9*a2*a3-(404/3-80/3-40/9*Q)*a3*a3
    G4d=-(29/200+1/15+1/150*(D+Q*2/3))*a1*a1-27/20*a1*a2+31/15*a1*a3-(35/4-3-D/2)*a2*a2+9*a2*a3-(404/3-80/3-40/9*Q)*a3*a3
    G4e=(51/200+33/5+33/50*(D+Q*2/3))*a1*a1+27/20*a1*a2-(35/4-3-D/2)*a2*a2
    Gu=17/20*a1+2.25*a2+8*a3; Gd=.25*a1+2.25*a2+8*a3; Ge=2.25*(a1+a2)
    com=-X4+1.5*lam*lam+2.5*Y4
    c3=-k**3*2*(1249-(2216/27+160*z3/3)*6-140*36/81)*a3**3     # three-loop QCD for quark masses, six flavours
    bu=k*(Y2-Gu)+k*k*(com+G4u)+c3; bd=k*(Y2-Gd)+k*k*(com+G4d)+c3; be=k*(Y2-Ge)+k*k*(com+G4e)
    dt=bu+k*1.5*(T-B)+k*k*(1.5*T*T-1.25*T*B+2.75*B*B+Y2*(1.25*B-2.25*T)-2*lam*(3*T+B)+(223/80*a1+135/16*a2+16*a3)*T-(43/80*a1-9/16*a2+16*a3)*B)
    db=bd+k*1.5*(B-T)+k*k*(1.5*B*B-1.25*T*B+2.75*T*T+Y2*(1.25*T-2.25*B)-2*lam*(3*B+T)+(187/80*a1+135/16*a2+16*a3)*B-(79/80*a1-9/16*a2+16*a3)*T)
    dl=be+k*1.5*L+k*k*(1.5*L*L-2.25*Y2*L-6*lam*L+(387/80*a1+135/16*a2)*L)
    H=3*T*T+3*B*B+L*L; dlam=k*(12*lam*lam-(9/5*a1+9*a2)*lam+2.25*(3/25*a1*a1+.4*a1*a2+a2*a2)+4*Y2*lam-4*H)+k*k*(-78*lam**3-72*lam*lam*T-3*lam*T*T+80*lam*a3*T-64*a3*T*T+60*T**3+18*(.6*a1+3*a2)*lam*lam-73/8*lam*a2*a2)
    dv=-k*1.5*(T+B)
    dk=k*(6*T+6*B+2*L-3*a2+2*lam)
    return [dg1,dg2,dg3,yt*dt,yb*db,yl*dl,dlam,bu,bu,bd,bd,be,be,-dv,dk]
def top_scale(Mt,als,mH=125.2):   # Buttazzo et al., eqs. (55)-(60)
    yt=.93690+.00556*(Mt-173.34)-.00042*(als-.1184)/.0007; g3=1.1666+.00314*(als-.1184)/.0007-.00046*(Mt-173.34); lam=.12604+.00206*(mH-125.15)-.00004*(Mt-173.34); return .35830*math.sqrt(5/3),.64779,g3,yt,2*lam
# matched MS-bar values at Q0 = 173.1 GeV: Martin, Robertson 2019, doi:10.1103/PhysRevD.100.073004, rescaled to the inputs of PDG 2026
Q0=173.1; REF=dict(yt=.93480082,yb=.015480097,ytau=.0099944422,yc=.0033820038,ys=.00029094484,ymu=.00058837986,yd=1.4609792e-5,yu=6.7227779e-6,ye=2.7929820e-6)
_q0=qcd(.1181,1.27,4.18,Q0)
INP=dict(Mt=172.60,als=.1180,mu=2.16e-3,md=4.70e-3,ms=92.9e-3,mc=1.2729,mb=4.186,mtau=1.77693,mH=125.2,ew=0.)
NM=['t','b','tau','c','s','mu','u','d','e']
def measured(L,full=False,**kw):
    p=dict(INP); ex={k:kw.pop(k) for k in('nd','nl','L3','Ld') if k in kw}; p.update(kw); q=qcd(p['als'],p['mc'],p['mb'],Q0); l,c,b=[x/y for x,y in zip(q[:3],_q0[:3])]; e=1+p['ew']
    yt=REF['yt']+.00556*(p['Mt']-173.1)-.00042*(p['als']-.1181)/.0007; g3=1.1636241+.00314*(p['als']-.1181)/.0007-.00046*(p['Mt']-173.1); lam=2*(.12603842+.00206*(p['mH']-125.1)-.00004*(p['Mt']-173.1))
    x0=[.35853877*math.sqrt(5/3),.64765961,g3,yt,REF['yb']*p['mb']/4.18*b,REF['ytau']*p['mtau']/1.77686*e,lam]+[0]*8
    S=solve_ivp(rhs,(math.log(Q0),L*math.log(10)),x0,args=(0,0,ex.get('L3',0),ex.get('Ld',0)),rtol=1e-9,atol=1e-12); x=S.y[:,-1]; f=np.exp(x[7:])
    y=dict(t=x[3],b=x[4],tau=x[5],c=REF['yc']*p['mc']/1.27*c*f[1],s=REF['ys']*p['ms']/.093*l*f[3],mu=REF['ymu']*f[5]*e,u=REF['yu']*p['mu']/2.16e-3*l*f[0],d=REF['yd']*p['md']/4.67e-3*l*f[2],e=REF['ye']*f[4]*e)
    return (y,dict(lam=x[6],g=x[:3],fV=f[6],fK=f[7])) if full else np.array([y[k] for k in NM])
# one-sigma errors of the inputs (PDG 90 % ranges over 1.645; M_t with 0.3 GeV for its meaning; leptons 0.2 % for what two loops leave)
ERR=dict(Mt=.40,als=.0009,mu=.07e-3/1.645,md=.07e-3/1.645,ms=.7e-3/1.645,mc=.0045/1.645,mb=.006/1.645,mtau=.00009,ew=.002)
def withcov(L,**ex):
    y=measured(L,**ex); J=[]
    for k,e in ERR.items(): J.append((np.log(measured(L,**{k:INP[k]+e},**ex))-np.log(measured(L,**{k:INP[k]-e},**ex)))/2)
    C=np.array(J).T@np.array(J); return y,C+np.diag([.002]*9)**2   # 0.2 % each for the rest of the running
if __name__=='__main__':
    for L in(11.,11.277,12.):
        y,C=withcov(L); print('10^%.3f GeV:'%L,' '.join('%s %.4e(%.1f%%)'%(k,a,100*c) for k,a,c in zip(NM,y,np.sqrt(np.diag(C)))))
    y,C=withcov(12.); HZ=dict(t=85.07,b=1.194,c=.283,s=.02476,d=.00124,u=.00056,tau=1.73194,mu=.101936,e=.48388e-3)
    print('10^12, over Huang-Zhou 2020 (M_t 173.1 or 172.4, m_c 1.27, m_b 4.18):',' '.join('%s %.3f'%(k,a*173.948/HZ[k]) for k,a in zip(NM,y)))
    _,o=measured(11.277,True); print('lambda/2 %.4f  1/alpha %s  V factor %.4f'%(o['lam']/2,[round(float(4*math.pi/g**2),3) for g in o['g']],o['fV']))
    y2=measured(11.277,L3=math.log(10**8.66),Ld=math.log(1070.)); print('with one extra doublet at 1.07 TeV and triplet at 10^8.66 GeV: change in %',' '.join('%s %+.2f'%(k,100*(b/a-1)) for k,a,b in zip(NM,measured(11.277),y2)))
