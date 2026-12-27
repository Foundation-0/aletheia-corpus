import sys,time; sys.path[:0]=['../deliverable','.']
import numpy as np, kfield as kf
from kfield import *
def nominal(rule,m,rho):  # thickness/h of weight-1 strut: nominal density sum w h / area
    tot=sum(rule(f,i,j) for i in range(m) for j in range(m) for f in range(3)); return rho*(m*m*S3/2)/tot
rho=float(sys.argv[1]); RL=float(sys.argv[2])
cases=[('tri','tri',1,1,1),('kag','kagome',2,0,1),('hex','hex',3,0,1)]+[(f'T{m}:{w}','line',m,w,m) for m in (2,3) for w in (0.05,0.1,0.2)]+[(f'K2:{w}','kagome',2,w,2) for w in (0.01,0.05,0.2)]
# coarse length L=1 for all: tri spacing 1, kagome strut 1 (h=1), hex strut 1, Tm coarse spacing 1 (h=1/m); K2 coarse kagome strut=1 (h=1)
for nm,k,m,w,div in cases:
    h=1.0/m if k=='line' else 1.0
    rule=weight_rule(k,m,w); t=nominal(rule,m if k!='tri' else 1,rho)*h
    E,nu=(rho/3,1/3)
    if k=='hex': E=4/S3*(t)**3*1.0; nu=1-1e-3
    if k=='hex': E=E/(1+3*t*t)*1.0; nu=(1-t*t)/(1+3*t*t)
    L=1.0
    # tip in centre of an upward coarse triangle-ish
    c={'tri':(0.5,S3/6),'line':(0.5*1,0.5*h*S3/2*0+S3/6*h*1),'kagome':(0.5,S3/6),'hex':(0.5,S3/6)}[k]
    T0=time.time(); r,nc,M,ww=toughness(rule,h,t,E,nu,RL*L,c,4*L)
    Ks=np.array([x[0] for x in r]); run=np.maximum.accumulate(Ks)
    thickbreak=[x[0] for x in r if ww[x[1]]==1]
    print(f"{nm:8s} rho {rho} t/L {t:.4f} K1/(rho sqrtL) {Ks[0]/rho:.3f} Kmax {run[-1]/rho:.3f} first-thick {max(Ks[:1+[ww[x[1]]==1 for x in r].index(True)])/rho if thickbreak else -1:.3f} nbreak {len(r)} end x {r[-1][2]:.2f} N {len(M.P)} time {time.time()-T0:.1f}",flush=True)
