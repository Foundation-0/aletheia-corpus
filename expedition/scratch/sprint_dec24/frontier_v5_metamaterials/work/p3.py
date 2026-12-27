import sys; sys.path.insert(0,'.')
from bloch import *
for rho in (0.03,0.06,0.1):
    for nm,m,wt,pres in [('tri',1,lambda f,k:1.,None),('kag',2,lambda f,k:1. if (k-(0,0,1)[f])%2==0 else 0.,None)]+[(f'K2:{w}',2,(lambda f,k,w=w:1. if (k-(0,0,1)[f])%2==0 else w),None) for w in (.05,.1,.2,.35,.5)]+[(f'T{m}:{w}',m,(lambda f,k,w=w,m=m:1. if k%m==0 else w),None) for m,w in ((2,.1),(3,.1),(3,.2))]:
        pr=(lambda i,j:(i%2,(j)%2)!=(1,0) if False else True)
        P,A,S=cell_lineweights(m,wt); 
        if nm=='kag':
            used=sorted({x for s in S for x in s[:2]}); mp={u:i for i,u in enumerate(used)}; P=P[used]; S=[(mp[a],mp[b],c,w) for a,b,c,w in S]
        B=Bl(P,A,scale(P,A,S,rho),ne=2); C,N=B.homog(); E1,E2,nu,G,_=props(C)
        bx,kx=B.buckle([-rho,0,0],nk=6); by,ky=B.buckle([0,-rho,0],nk=6)
        print(f"rho {rho} {nm:7s} E/(rho/3) {E1/(rho/3):.4f} {E2/(rho/3):.4f} E/HS {E1/hs(rho):.4f} nu {nu:.4f} iso {2*G*(1+nu)/E1:.4f} | sigcr/(Es rho): x {bx:.5f} y {by:.5f}",flush=True)
