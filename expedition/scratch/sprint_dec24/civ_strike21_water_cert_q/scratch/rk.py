# float cross-check by RK4 with explicit parcel tracking, sharing nothing with engine/verifier
import json,random
from fractions import Fraction as F
D='[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike21_water_cert_q/deliverable/certs/'
H=[0,6,10,17,22,24];M=[.6,1.25,1,1.25,1.075];O=[.5,1.4,.9,1.6,.55]
def seg(t):
    r=t%24
    return max(i for i in range(5) if H[i]<=r+1e-12)
def fl(p,i,l):
    e=6*O[i]/l;m=M[i]/l
    return {'U':100*m,'E':e,'A':.6*(140*m+e),'B':.4*(140*m+e)}[p]
V=dict(A=1700,B=1050,U=60,E=90);DI=dict(A=.5,B=.4,U=.4,E=.2);R=dict(A=1.5,B=1.5,U=1,E=1)
def dep(p,l,t,dt=.0005):
    v=V[p]
    while v>0:
        q=fl(p,seg(t-dt/2),l)*dt
        if q>v: return t-dt*v/q
        v-=q;t-=dt
    return t
def ode(c,n,p,T,toc,l,a):
    x=(T-20)/10;fb=1+.7*x+.3*x*x
    k=.004*fb*toc/3+4/600*R[p]*l*(1+x/2+x*x/8)/DI[p];k2=.006*fb;N=400;h=a/N
    N0=n*toc
    f=lambda c,m:(-k*c-k2*c*m,-.5*k2*c*m)
    for _ in range(N):
        a1=f(c,N0);a2=f(c+h/2*a1[0],N0+h/2*a1[1]);a3=f(c+h/2*a2[0],N0+h/2*a2[1]);a4=f(c+h*a3[0],N0+h*a3[1])
        c+=h/6*(a1[0]+2*a2[0]+2*a3[0]+a4[0]);N0+=h/6*(a1[1]+2*a2[1]+2*a3[1]+a4[1])
    return c,N0/toc
def D_(T,toc,l,C0,S,t):
    s=dep('E',l,t);ca=ode(C0,1,'A',T,toc,l,s-dep('A',l,s));cb=ode(C0,1,'B',T,toc,l,s-dep('B',l,s))
    c=.6*ca[0]+.4*cb[0];n=.6*ca[1]+.4*cb[1]
    if S: c=max(c,S)
    c,n=ode(c,n,'E',T,toc,l,t-s)
    return c,60*(1+(T-20)/50)*toc/.5*(1-n)
c=json.load(open(D+'cert1_mean_age_blindness.json'));s={k:float(F(v)) for k,v in c['scenario'].items()}
print('c1',D_(s['T'],s['TOC'],s['lam'],s['C0'],None,s['t']),{k:float(F(v)) for k,v in c['claims'].items()})
for p in json.load(open(D+'cert2_compliance_cliffs.json'))['claims']['pairs']:
    b={k:float(F(v)) for k,v in p['fixed'].items()};b[p['axis']]=float(F(p['fail']))
    if 'dose_needed_above' in p:b['C0']=float(F(p['dose_needed_above']))
    print(p['name'],D_(b['T'],b['TOC'],b['lam'],b['C0'],b.get('S'),float(F(p['t_fail']))),float(F(p['fail_value'])))
c=json.load(open(D+'cert3_booster_box.json'))['claims'];print({k:float(F(v)) for k,v in c['summary'].items()})
random.seed(1);bad=0
for r in random.sample(c['cells'],25):
    i,j,k=r['i'];u=[random.random() for _ in range(3)]
    T=22+(i+u[0])/4;toc=2.5+(j+u[1])/4;l=1+(k+u[2])/64;t=random.random()*24
    x=D_(T,toc,l,float(F(r['C0'])),float(F(r['S'])),t)
    y=D_(T,toc,l,float(F(r['plant_only_dose_above'])),None,float(F(r['t'])))
    ok=x[0]>=float(F(r['C_min'])) and x[1]<=float(F(r['H_max'])) and y[0]<.2 and y[1]>=float(F(r['plant_only_H_min'])) and 1-x[1]/y[1]>=float(F(r['tthm_cut']))
    bad+=not ok
print('box samples violating claims:',bad)
c=json.load(open(D+'cert4_impossibility_and_floor.json'));print({k:float(F(v)) for k,v in c['claims'].items() if isinstance(v,str)},{k:float(F(v)) for k,v in c['claims']['floors'].items()})
