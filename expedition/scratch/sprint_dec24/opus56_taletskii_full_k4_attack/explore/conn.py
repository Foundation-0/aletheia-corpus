# enumerate connectors J (m vertices, all degree 4 after attaching y and y'), and Q-type gadgets; exact test
import itertools,sys
from ce import *
def graphs(m,defs):
    # all labelled graphs with degree 4 - defs[v], up to simple canonical dedupe by backtracking
    need=[4-d for d in defs]
    out=[]
    adj=[set() for _ in range(m)]
    def rec(v):
        if v==m: out.append([set(a) for a in adj]); return
        k=need[v]-len(adj[v])
        cand=[u for u in range(v+1,m) if len(adj[u])<need[u]]
        if k<0 or k>len(cand): return
        for c in itertools.combinations(cand,k):
            for u in c: adj[v].add(u);adj[u].add(v)
            rec(v+1)
            for u in c: adj[v].discard(u);adj[u].discard(v)
    rec(0); return out
def Zs(adj,ports):
    m=len(adj);N=[sum(1<<u for u in a) for a in adj]
    r={}
    for S in range(1<<m):
        if all(not(S>>v&1 and N[v]&S) for v in range(m)):
            k=tuple(S>>p&1 for p in ports); r[k]=r.get(k,0)+1
    return r
if __name__=='__main__':
    # Q gadgets of size m with two ports a!=b (or single vertex double port): maximise T=Z(all)/Z(ports empty)
    from fractions import Fraction as F
    res={}
    for m in range(1,9):
        kinds=[[1,1]+[0]*(m-2)] if m>=2 else []
        kinds.append([2]+[0]*(m-1))
        for d in kinds:
            if m==8 and len(sys.argv)<2: continue
            gs=graphs(m,d)
            ports=[0,1] if d[0]==1 else [0]
            tab=set()
            for a in gs:
                z=Zs(a,ports)
                tab.add((z.get((0,0),0),z.get((1,0),0),z.get((0,1),0),z.get((1,1),0)) if len(ports)==2 else (z[(0,)],z[(1,)]))
            if not tab: continue
            print('m',m,'def',d,'graphs',len(gs),'tables',len(tab))
            if len(ports)==2:
                best=max(tab,key=lambda t:F(sum(t),t[0]));print('  Tmax',F(sum(best),best[0]),best)
            # cluster values with three Q (T=9/4): y-out,y-in
            Do,Di=2197+729,1458;Po2,Pi2=2*2197+729,2*1458-729
            for t in tab:
                if len(ports)==2:
                    f=lambda o,i:(o+i)**2*t[0]+(t[1]+t[2])*o*(o+i)+t[3]*o*o
                else: f=lambda o,i:(o+i)**2*t[0]+t[1]*o*o
                D=f(Do,Di);I=f(Po2,Pi2)
                if D**4*64>I**4: print('   VIOL total size',2*27+m,t,(D**4*64/I**4)**.5)
