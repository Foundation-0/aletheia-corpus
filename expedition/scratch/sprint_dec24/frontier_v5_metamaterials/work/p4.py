import sys,time; sys.path.insert(0,'../deliverable')
from bloch import *; from kfield import toughness
rho=float(sys.argv[1])
CASES=[('tri','tri',1,1,1),('kagome','kagome',2,0,1),('hex','hex',3,0,1)]+[(f'BK{w}','kagome',2,w,1) for w in (.03,.05,.1,.2)]+[('T3:.1','line',3,.1,3)]
for nm,k,m,w,div in CASES:
    T0=time.time(); rule=weight_rule(k,m,w); P,A,S=cell(rule,m); T=thickness_for(P,A,S,rho); F=Frame(P,A,[(a,b,c,x*T) for a,b,c,x in S]); M=moduli(F.homogenise()[0]); h=1/div
    ks=[]
    for R in (16,32):
        r=toughness(rule,h,T*h,M['Ex'],M['nu'],float(R),(0.5,S3/6*h),4.0); ks.append("%.3f/%.3f/%.3f (%d,%.1f)"%(r['K_first']/rho,r['K_heavy']/rho,r['K_peak']/rho,r['breaks'],r['tip']))
    dm=[damaged(rule,12,T,x,0,4)[0] if k!='hex' else damaged(rule,12,T,x,0,4)[0] for x in (.01,.02,.05)]; dj=damaged(rule,12,T,0,.05,4)[0]
    B=Frame(P,A,[(a,b,c,x*T) for a,b,c,x in S],2); bk=min(B.buckling_strain(0),B.buckling_strain(1))
    print(f"{nm:7s} rho {rho} T {T:.5f} nom {nominal(A,S)*T:.5f} E/HS {M['Ex']/hs_young(rho):.4f} iso {M['iso']:.4f} K/(rho sqrtL) first/heavy/peak {ks} dmg E 1/2/5% {dm[0]:.3f} {dm[1]:.3f} {dm[2]:.3f} jit {dj:.3f} buck {bk*1e4:.2f}e-4 t {time.time()-T0:.1f}",flush=True)
