import sys,time; sys.path[:0]=['../deliverable','.']
from kfield import *
def nominal(rule,m,rho):
    tot=sum(rule(f,i,j) for i in range(m) for j in range(m) for f in range(3)); return rho*(m*m*S3/2)/tot
rho=float(sys.argv[1])
cases=[('tri','tri',1,1),('kag','kagome',2,0)]+[(f'K2:{w}','kagome',2,w) for w in (0.02,0.05,0.1,0.2,0.35,0.5)]+[('T3:.1','line',3,.1)]
for nm,k,m,w in cases:
    out=[]
    for RL in (12.,24.,40.):
        if k=='line' and RL>24: continue
        h=1/3 if k=='line' else 1.0
        rule=weight_rule(k,m,w); t=nominal(rule,m,rho)*h
        r,nc,M,ww=toughness(rule,h,t,rho/3,1/3,RL,(0.5,S3/6*h),4.01,steps=80)
        K=np.array([x[0] for x in r])/rho; th=np.array([ww[x[1]]==1 for x in r]); xs=np.array([x[2] for x in r])
        i1=np.argmax(th); pk=lambda c: K[xs<=c].max()
        out.append(f"R{RL:.0f}: K1 {K[0]:.3f} thick1 {K[:i1+1].max():.3f} pk2 {pk(2.01):.3f} pk4 {pk(4.01):.3f}")
    print(f"{nm:7s} rho {rho} T/L {t:.4f} | "+" | ".join(out),flush=True)
