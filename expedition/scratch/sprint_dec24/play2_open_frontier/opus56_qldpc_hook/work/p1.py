from lib import *
import sys
def odd_ok(m,u,v): # bipartite on H=<u,v>, right mult
    col={0:0};st=[0]
    while st:
        x=st.pop()
        for d in (u,v,inv(m,u),inv(m,v)):
            y=m[x][d]
            if y not in col: col[y]=1-col[x];st.append(y)
            elif col[y]==col[x]: return False,None
    return True,len(col)
def homs(m):
    n=len(m);out=[]
    # greedy: find gens then all assignments
    gens=[];span={0}
    for g in range(n):
        if g not in span:
            gens.append(g);st=list(span)
            span={0};st=[0]
            while st:
                x=st.pop()
                for d in gens:
                    y=m[x][d]
                    if y not in span: span.add(y);st.append(y)
    for bits in itertools.product((0,1),repeat=len(gens)):
        ch={0:0};st=[0];ok=True
        while st:
            x=st.pop()
            for d,b in zip(gens,bits):
                y=m[x][d]
                if y not in ch: ch[y]=ch[x]^b;st.append(y)
                elif ch[y]!=ch[x]^b: ok=False
        if ok: out.append(ch)
    return out
for nm in (sys.argv[1:] or list(GR)):
    m=GR[nm];n=len(m);H=homs(m);tot=sub=full=mis=0;wit=None
    for u in range(1,n):
        for v in range(1,n):
            if u==v or m[u][v]==0: continue
            tot+=1
            E=twin(m,(0,u),(0,v)); sat=Sched(E,4).solve() is not None
            ok,h=odd_ok(m,u,v); fl=any(c[u]==1 and c[v]==1 for c in H)
            sub+=ok;full+=fl;mis+=(sat!=ok)
            if ok and not fl and wit is None: wit=(u,v,'|H|',h)
    print(f'{nm} |G|={n} chars={len(H)} separated={tot} depth4<->H1(H) mismatches={mis}; H1(H)={sub} H1(G)={full} witness={wit}',flush=True)
