s=open('ex4.py').read()
s=s.replace('''@lru_cache(None)
def phi(d,t):''','''def tri_ok(d,t):
    N=sum(t); m=N-d-1; k=len(t)
    for a in range(k):
        for b in range(a+1,k):
            if t[a]+t[b]<=m: break
            for c in range(b+1,k):
                if t[b]+t[c]<=m: break
                T=t[a]+t[b]+t[c]
                if D(t[a]+t[b]-m)+D(t[a]+t[c]-m)+D(t[b]+t[c]-m)-D(T-2*m)>T: return False
    return True
@lru_cache(None)
def phi(d,t):''',1).replace("return star_ok(d,t)","return star_ok(d,t) and tri_ok(d,t)")
s=s.replace('''def bases(d):
    F=starviol(d)''','''@lru_cache(None)
def triviol(d):
    """no-singleton Maxwell-passing: triangle (positive z on all 3 pairs) violated. rest rho=N-a-b-c;
    z_bc=b+c-m>=1, m=a+b+c+rho-d-1 -> a<=d-rho, same for all"""
    out=set()
    for rho in range(0,d):
        if rho==1: continue
        M=d-rho
        for a in range(2,M+1):
            for b in range(2,a+1):
                for c in range(2,b+1):
                    m=a+b+c+rho-d-1
                    if m<1: continue
                    if D(a+b-m)+D(a+c-m)+D(b+c-m)-D(a+b+c-2*m)<=a+b+c: continue
                    c0=comb(a,2)+comb(b,2)+comb(c,2)
                    if c0>D(m): continue
                    for r in parts(rho,rho,2):
                        if c0+sum(comb(n,2) for n in r)<=D(m): out.add(tuple(sorted((a,b,c)+r,reverse=True)))
    return frozenset(out)
def viol(d): return starviol(d)|triviol(d)
def bases(d):
    F=viol(d)''').replace("for t in starviol(d-1)","for t in viol(d-1)")
open('ex4.py','w').write(s)
