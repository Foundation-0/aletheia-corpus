import json,math,sys
from asym import *
from i0 import I0,full,KG
from multiprocessing import Pool
def garea(g,a,R):
    pass
def semi(t):
    a,Q,Ecs=t; k,m=KG[a]; m+=8; I,_,P=I0(a,Q,m,k,14); S,C=full(P,I); g=Grid(m,k); rho,d=P['rho'],P['d']; A0=rho*rho+a*a; out=[]
    al=P['h1']/(9*d); be=(2*I+P['h1'])/(9*d)-P['c1']/9; e=a*a+Q*Q
    for Ec in Ecs:
        R=[(3+math.sqrt(9-8*e))/4-.05*a*a*math.sqrt(1-a*a-Q*Q)]*m; p0=(9*Ec*P['c1'])**.25
        for j in range(1,31): R,_,_=cmc(g,a,Q,.8*p0*j/30,R)
        def U(p,R):
            R,_,_=cmc(g,a,Q,p,R); dR=mv(g.De,R)
            A=math.fsum(w*math.sqrt(((r*r+a*a)**2+(2*r-r*r-e)*a*a*q)*(1-q*v*v/(2*r-r*r-e))) for w,r,q,v in zip(g.w,R,g.q,dR))
            return math.log(A/A0)+(p*p/9+al*math.log(p*p)+be)/Ec+p**4/(324*Ec*Ec),R
        lo,hi=.8*p0,1.6*p0; gr=(5**.5-1)/2
        for _ in range(40):
            x,y=hi-gr*(hi-lo),lo+gr*(hi-lo)
            if U(x,R)[0]<U(y,R)[0]: hi=y
            else: lo=x
        u,_=U((lo+hi)/2,R); ep=math.sqrt(P['c1']/Ec); out.append((Ec,(u/(2/3*ep)-1)/ep,C+S*math.log(Ec/P['c1']),ep))
    return a,Q,P,S,C,out
if __name__=="__main__":
    best={}
    for f in sys.argv[1:]:
        for l in open(f):
            r=json.loads(l); key=(r['a'],r['Q'],r['Ec'])
            if key not in best or r['m']>best[key]['m']: best[key]=r
    grp={}
    for a,Q,E in best: grp.setdefault((a,Q),[]).append(E)
    with Pool(6) as p:
        for a,Q,P,S,C,out in p.imap(semi,[(*k,sorted(v)) for k,v in sorted(grp.items())]):
            for E,ks,ka,ep in out:
                r=best[a,Q,E]; print("a=%g Q=%g Ec=%.4g X=%.3g m=%d: direct %.5f  asym %.5f (gap/eps %.4g)  semi %.5f (gap/eps %.4g) 1+k*eps=%.4f"%(a,Q,E,r['X'],r['m'],r['kappa'],ka,(r['kappa']-ka)/ep,ks,(r['kappa']-ks)/ep,1+ka*ep))
