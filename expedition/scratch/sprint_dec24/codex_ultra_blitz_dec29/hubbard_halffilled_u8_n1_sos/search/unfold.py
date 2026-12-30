"""spin-free helpers for the particle-hole map Phi(O) = theta(O)^dagger on operators E(D) c_r (search side)"""
from fractions import Fraction
eps=lambda a:-1 if (a[0]+a[1])&1 else 1
def key(D): return tuple(sorted(D))
def contr(j,D): return [(D[:q]+D[q+1:],D[q][1]) for q in range(len(D)) if D[q][0]==j]
def mul(D,D2):
    if not D: return [tuple(D2)]
    p,t=D[0],D[1:];o=[(p,)+d for d in mul(t,D2)]
    for r,q in contr(p[1],tuple(D2)): o+=[((p[0],q),)+d for d in mul(t,r)]
    return o
def theta(D):
    """theta(E_D) as {D': coeff}"""
    if not D: return {():1}
    a,r=D[0],tuple(D[1:]);out={};e=eps(a[0])*eps(a[1])
    def add(d,v):
        d=key(d);out[d]=out.get(d,0)+v
    for d,v in theta(r).items():
        if a[0]==a[1]: add(d,2*e*v)
        for z in mul(((a[1],a[0]),),d): add(z,-e*v)
    for q in range(len(r)):
        if r[q][0]==a[1]:
            for d,v in theta(r[:q]+((a[0],r[q][1]),)+r[q+1:]).items(): add(d,-v)
    return {d:v for d,v in out.items() if v}
def Phi(sd):
    """Phi(E_D c_r) as {(D',r'): coeff}"""
    D,r=sd;out={};rv=tuple((j,i) for i,j in D)
    for d,v in theta(rv).items():       # theta(E_D)^dagger = theta(E_rev D) for this real map
        for k,w in [((d,r),1)]+[((key(x),y),1) for x,y in contr(r,d)]:
            out[k]=out.get(k,0)+eps(r)*v*w
    return {k:v for k,v in out.items() if v}
def closure(seeds):
    """add the lower operators needed for Phi-stability"""
    S={(key(D),r) for D,r in seeds};todo=list(S)
    while todo:
        n=[]
        for s in todo:
            for k in Phi(s):
                if k not in S: S.add(k);n.append(k)
        todo=n
    return S
