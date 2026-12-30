from fractions import Fraction as Fr
# Laurent polynomials in named vars: dict{ tuple(sorted((name,exp))) : Fr }
def P(d=None):
    return {k:v for k,v in (d or {}).items() if v!=0}
def const(c): return P({():Fr(c)})
def var(name,e=1): return P({((name,e),):Fr(1)})
def padd(a,b):
    r=dict(a)
    for k,v in b.items(): r[k]=r.get(k,0)+v
    return P(r)
def pneg(a): return {k:-v for k,v in a.items()}
def psub(a,b): return padd(a,pneg(b))
def mmul(m1,m2):
    d=dict(m1)
    for n,e in m2: d[n]=d.get(n,0)+e
    return tuple(sorted((n,e) for n,e in d.items() if e!=0))
def pmul(a,b):
    r={}
    for k1,v1 in a.items():
        for k2,v2 in b.items():
            k=mmul(k1,k2); r[k]=r.get(k,0)+v1*v2
    return P(r)
def psc(a,c): return P({k:v*Fr(c) for k,v in a.items()})
def pstr(a):
    if not a: return "0"
    out=[]
    for k,v in sorted(a.items()):
        out.append(str(v)+"".join("*%s^%d"%(n,e) for n,e in k))
    return " + ".join(out)
def psubs(a,name,val):  # substitute var name (nonneg exps only) by poly val
    r={}
    for k,v in a.items():
        e=dict(k).get(name,0)
        rest=tuple((n,x) for n,x in k if n!=name)
        t={rest:v}
        if e<0: raise ValueError("neg exp subs")
        for _ in range(e): t=pmul(t,val)
        r=padd(r,t)
    return r
# series in eps, truncated at order T: dict power->poly
class S:
    def __init__(s,d,T): s.T=T; s.d={p:c for p,c in d.items() if p<T and c}
    def __add__(s,o):
        o=lift(o,s.T); T=min(s.T,o.T); r=dict(s.d)
        for p,c in o.d.items(): r[p]=padd(r.get(p,{}),c)
        return S(r,T)
    __radd__=__add__
    def __neg__(s): return S({p:pneg(c) for p,c in s.d.items()},s.T)
    def __sub__(s,o): return s+(-lift(o,s.T))
    def __rsub__(s,o): return lift(o,s.T)-s
    def __mul__(s,o):
        o=lift(o,s.T)
        vs=min(s.d) if s.d else s.T; vo=min(o.d) if o.d else o.T
        T=min(s.T+vo, o.T+vs)
        r={}
        for p1,c1 in s.d.items():
            for p2,c2 in o.d.items():
                if p1+p2<T: r[p1+p2]=padd(r.get(p1+p2,{}),pmul(c1,c2))
        return S(r,T)
    __rmul__=__mul__
    def val(s): return min(s.d) if s.d else s.T
    def coef(s,p): return s.d.get(p,{})
    def __repr__(s): return " | ".join("e^%d:[%s]"%(p,pstr(c)) for p,c in sorted(s.d.items()))+" +O(e^%d)"%s.T
def lift(o,T):
    if isinstance(o,S): return o
    if isinstance(o,dict): return S({0:o},T)
    return S({0:const(o)},T)
def binom_series(alpha,q,T):
    # (1+eps^q)^alpha
    r={}; c=Fr(1); j=0
    while q*j<T:
        r[q*j]=const(c); c=c*(Fr(alpha)-j)/(j+1); j+=1
    return S(r,T)
def seq(name,q,T,start=1,shift=0):
    # sum_{j>=start} name_j n^{-j}, eps=n^{-1/q}; shift: value at n+shift (shift 0 or 1)
    tot=S({},T)
    j=start
    while q*j<T:
        term=S({q*j:var(name+str(j))},T)
        if shift: term=term*binom_series(-j,q,T)
        tot=tot+term; j+=1
    return tot
