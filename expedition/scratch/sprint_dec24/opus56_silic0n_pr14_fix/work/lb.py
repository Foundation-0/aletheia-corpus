from fractions import Fraction as F
def dist(n,pos,lam):
    """count masks of an n-wire bundle by cost w+2*lam*runs; pos forced on (None = no strobe in bundle)"""
    st={(0,0):1}
    for i in range(n):
        nx={}
        for (c,l),k in st.items():
            for b in ((1,) if i==pos else (0,1)):
                key=(c+(1+(0 if l else 2*lam) if b else 0),b); nx[key]=nx.get(key,0)+k
        st=nx
    out={}
    for (c,_),k in st.items(): out[c]=out.get(c,0)+k
    return out
def lb(n,pos,lam,M=256):
    t=s=0
    for c,k in sorted(dist(n,pos,lam).items()):
        k=min(k,M-t); t+=k; s+=k*c
        if t==M: return F(s,M)
for lam in (0,1,2,3,4,5,6):
    iso=lb(31,None,lam)+1+2*lam
    adj=min((lb(32,p,lam),p) for p in range(32))
    print(lam,'target',2+4*lam,'iso',float(iso),'adj',float(adj[0]),adj[1], '| 4of11 W12', 4+8*lam, float(min(lb(11,p,lam) for p in range(11))),'| sp14 W15',941/256*(1+2*lam), float(min(lb(14,p,lam) for p in range(14))))
