import itertools
from collections import Counter,deque
def faces(t): a,b,c=t; return [((b,c),1),((a,c),-1),((a,b),1)]
S={}
S['tetra']=[(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
S['octa']=sorted(tuple(sorted((a,b,c))) for a in(0,5) for b in(1,4) for c in(2,3))
S['torus']=sorted({tuple(sorted((i,(i+1)%7,(i+3)%7))) for i in range(7)}|{tuple(sorted((i,(i+2)%7,(i+3)%7))) for i in range(7)})
S['rp2']=[tuple(x-1 for x in t) for t in [(1,2,3),(1,2,4),(1,3,5),(1,4,6),(1,5,6),(2,3,6),(2,4,5),(2,5,6),(3,4,5),(3,4,6)]]
S['klein']=[(0,1,3),(0,1,5),(0,2,5),(0,2,6),(0,3,4),(0,4,7),(0,6,7),(1,3,7),(1,4,5),(1,4,7),(2,3,4),(2,3,5),(2,4,6),(3,5,6),(3,6,7),(4,5,6)]
def edges(T): return sorted({e for t in T for e,_ in faces(t)})
def analyse(T):
    E={}
    for t in T:
        for e,s in faces(t): E.setdefault(e,[]).append((t,s))
    assert all(len(v)==2 for v in E.values())
    adj={t:[] for t in T}
    for e,((t,a),(s,b)) in E.items():
        adj[t].append((s,-a*b)); adj[s].append((t,-a*b))
    # orientation / mobius walk
    st=(T[0],1); par={st:None}; q=deque([st])
    while q:
        x=q.popleft()
        for s,g in adj[x[0]]:
            y=(s,x[1]*g)
            if y not in par: par[y]=x; q.append(y)
    orient=all((t,1) not in par or (t,-1) not in par for t in T)
    assert len({t for t,_ in par})==len(T)
    if orient: return True,[1 if (t,1) in par else -1 for t in T]
    best=None
    for t0 in T:
        st=(t0,1); par={st:None}; q=deque([st])
        while (t0,-1) not in par:
            x=q.popleft()
            for s,g in adj[x[0]]:
                y=(s,x[1]*g)
                if y not in par: par[y]=x; q.append(y)
        w=[];y=(t0,-1)
        while y: w.append(y[0]); y=par[y]
        if best is None or len(w)<len(best): best=w
    return False,best
def linkok(T):
    for v in {x for t in T for x in t}:
        L=[tuple(x for x in t if x!=v) for t in T if v in t]
        d=Counter(x for e in L for x in e)
        assert all(c==2 for c in d.values())
        comp={L[0][0]}
        for _ in L:
            for a,b in L:
                if a in comp or b in comp: comp|={a,b}
        assert comp==set(d)
    return True
if __name__=='__main__':
    for n,T in S.items():
        E=edges(T);V={x for t in T for x in t}
        print(n,len(V),len(E),len(T),len(V)-len(E)+len(T),linkok(T),analyse(T))
