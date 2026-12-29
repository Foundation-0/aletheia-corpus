"""w=2: unrestricted depth-4 schedule on the cover exists <=> G has a 2-colouring c with
c(g+a0)!=c(g+a1) and c(h+b0)!=c(h+b1) for all g,h (abelian test groups Z_N, Z_2xZ_2k)."""
import sys,itertools
from twin_defs import *
def group(spec):
    n=1
    for m in spec:n*=m
    els=list(itertools.product(*[range(m) for m in spec])); ix={e:i for i,e in enumerate(els)}
    add=[[ix[tuple((x+y)%m for x,y,m in zip(e,f,spec))] for f in els] for e in els]
    return n,add
def check(spec):
    n,add=group(spec); neg=[next(j for j in range(n) if add[i][j]==0) for i in range(n)]
    bad=tot=yes=0
    E=edges(base(2))
    for a1 in range(1,n):
        for b1 in range(1,n):
            a=[0,a1];b=[0,b1]
            if len({add[x][neg[y]] for x in a for y in b})<4: continue
            tot+=1; volt=(a+b)*2
            L=[(k,(c,g),(q,add[g][v])) for (k,c,q),v in zip(E,volt) for g in range(n)]
            s=solve(L,4,list(paths(L).values()),getmodel=False)[0]
            col=[None]*n; ok=True
            for r in range(n):
                if col[r] is None:
                    col[r]=0; st=[r]
                    while st:
                        u=st.pop()
                        for d in (a1,neg[a1],b1,neg[b1]):
                            v=add[u][d]
                            if col[v] is None: col[v]=1-col[u]; st.append(v)
                            elif col[v]==col[u]: ok=False
            bad+=(s!=ok); yes+=s
    print(spec,'separated pairs',tot,'depth-4 schedulable',yes,'mismatches',bad,flush=True)
check(eval(sys.argv[1]))
