from pathlib import Path
exec(Path('lift.py').read_text().split('for holes in [')[0])
def cliques(B):
    full=V-B-{0}
    adj={v:{w for w in full if v!=w and v^w not in B} for v in full}
    def rec(A,P,X):
        if not P:
            if not X:yield A
            return
        piv=max(P|X,key=lambda p:len(adj[p]&P))
        for p in P-adj[piv]:
            yield from rec(A|{p},P&adj[p],X&adj[p])
            P.remove(p)
            X.add(p)
    return rec({0},full,set())
def optimize(H,L):
    options={}
    for q in H:
        B={p^q for p,v in L if not ((p^q)&v).bit_count()%2}
        W={}
        for S in cliques(B):
            D={a^b^q for a in S for b in S}
            T=frozenset(D&H-{q})
            if len(S)>len(W.get(T,())):W[T]=S
        options[q]=[(T,S) for T,S in W.items() if not any(U<T and len(W[U])>=len(S) for U in W)]
        print(q,len(B),[(sorted(t),len(s)) for t,s in options[q]][:20],flush=True)
    best=[0,None]
    def rec(opts,tally,chosen):
        if not opts:
            if tally>best[0]:
                best[:]=[tally,chosen]
                print(tally,chosen,flush=True)
            return
        if tally+sum(max((len(S) for T,S in a),default=-100) for a in opts.values())<=best[0]:return
        p=min(opts,key=lambda p:len(opts[p]))
        for T,S in sorted(opts[p],key=lambda x:-len(x[1])):
            new={q:[(Y,Z) for Y,Z in opts[q] if q not in T or p not in Y] for q in opts if q!=p}
            rec(new,tally+len(S),chosen+[(p,S)])
    rec(options,0,[])
import ast
line=next(l for l in Path('all.txt').read_text().splitlines() if l.startswith('224 '))
L=ast.literal_eval(line[line.find('['):line.index(']')+1])
H=V-{p for p,v in L}
print(L,H,flush=True)
optimize(H,L)
