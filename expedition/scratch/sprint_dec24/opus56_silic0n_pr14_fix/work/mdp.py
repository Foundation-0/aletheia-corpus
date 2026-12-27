# abstract lower-bound MDP: state (L,R) = matched run lengths either side of the strobe
import sys
from functools import lru_cache
from itertools import product
def segdist(n,lam,cap):
    st={(0,0):1}
    for i in range(n):
        nx={}
        for (c,l),k in st.items():
            for b in (0,1):
                key=(c+(1+(0 if l else 2*lam) if b else 0),b)
                if key[0]<=cap: nx[key]=nx.get(key,0)+k
        st=nx
    out={}
    for (c,_),k in st.items(): out[c]=out.get(c,0)+k
    return out
def solve(pl,pr,lam,cap,iters=80,M=256):
    seg=[segdist(n,lam,cap) for n in range(33)]
    def side(p,L):
        """list of (l, extra dist, next) ; next = l or 'jump' (L+1..p best)"""
        o=[]
        for l in range(L+1):
            if l<L: o.append((l,seg[p-l-1],False))       # wire l+1 matched and off -> mismatched next
            else:
                if L==p: o.append((l,{0:1},False))
                else:
                    o.append((l,seg[p-L-1],True))        # next wire mismatched, off -> matched next
                    # opposite neighbour on: own run + opp penalty 2lam ; remaining p-L-2 wires: LB cost ignoring merge (run may continue): use seg dist, merging allowed
                    d={}
                    st=segdist2(p-L-2,lam,cap)
                    for c,k in st.items(): d[c+1+4*lam]=k
                    o.append((l,d,False))
        return o
    @lru_cache(None)
    def segd2(n): 
        st={(0,1):1}
        for i in range(n):
            nx={}
            for (c,l),k in st.items():
                for b in (0,1):
                    key=(c+(1+(0 if l else 2*lam) if b else 0),b)
                    if key[0]<=cap: nx[key]=nx.get(key,0)+k
            st=nx
        out={}
        for (c,_),k in st.items(): out[c]=out.get(c,0)+k
        return out
    segdist2=lambda n,l,c: segd2(n)
    S=[(L,R) for L in range(pl+1) for R in range(pr+1)]
    trans={}
    for s in S:
        t=[]
        for (l,dl,jl) in side(pl,s[0]):
            for (r,dr,jr) in side(pr,s[1]):
                base=1+l+r+2*lam
                d={}
                for a,x in dl.items():
                    for b,y in dr.items():
                        if base+a+b<=cap: d[base+a+b]=d.get(base+a+b,0)+x*y
                if d: t.append(((l,r,jl,jr),sorted(d.items())))
        trans[s]=t
    h={s:0 for s in S}
    for it in range(iters):
        # best-case next
        ml={}
        nh={}
        for s in S:
            items=[]
            for (l,r,jl,jr),d in trans[s]:
                ls=range(l+1,pl+1) if jl else (l,); rs=range(r+1,pr+1) if jr else (r,)
                e=min(h[a,b] for a in ls for b in rs)
                items+=[(c+e,k) for c,k in d]
            items.sort(); t=0;x=0
            for c,k in items:
                k=min(k,M-t);t+=k;x+=k*c
                if t==M:break
            if t<M: raise SystemExit('cap')
            nh[s]=x/M
        g=min(nh[s]-h[s] for s in S);G=max(nh[s]-h[s] for s in S)
        m=min(nh.values()); h={s:nh[s]-m for s in S}
        if G-g<1e-3 or it in(0,1,2,3,5,8): print(' ',it,round(g,3),round(G,3),flush=True)
        if G-g<1e-3: break
    return g,h
if __name__=='__main__':
    lam=int(sys.argv[1]); pl=int(sys.argv[2])
    print(lam,pl,solve(pl,32-pl,lam,3+8*lam)[0])
