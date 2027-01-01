"""Compute central moments using PBW, independent of Lusztig labels.
No class selection from family data. Type H4 needs only the Euler invariant.
Use Python 3 + NumPy with the CHEVIE files supplied here."""
import ast
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
import numpy as np
from inspect_e import scan

def run(n):
    src,sizes,params,ext,X,E,_,target = scan(n)
    def parse(z):
        s=src[src.index(z):]
        s=s[s.index('['):]
        depth=0
        for j,c in enumerate(s):
            depth+=(c=='[')-(c==']')
            if depth==0: return ast.literal_eval(s[:j+1].replace('Int[]','[]'))
    cw=parse('[Int[]')
    # A zero in a compressed word denotes the indicated Coxeter word.
    assert n != 6 or all(0 not in w for w in cw)
    cw=[[a-1 for i in word for a in ([i] if i else range(1,9)
                                    if n==8 else range(7,0,-1))] for word in cw]
    names=parse(':classnames,')
    assert len(cw)==len(names)==len(sizes)
    I=np.eye(n,dtype=object)
    A=I*2
    for i,j in [(0,2),(1,3)]+[(i-1,i) for i in range(3,n)]:
        A[i,j]=A[j,i]=-1
    roots=list(I)
    seen=set(map(tuple,roots))
    for x in roots:
        for j,t in enumerate(A@x):
            if t<0 and tuple(x+I[j]) not in seen:
                seen.add(tuple(x+I[j]))
                roots.append(x+I[j])
    N=len(roots)
    assert N=={6:36,7:63,8:120}[n]
    R=np.array(roots+[-x for x in roots],dtype=object)
    S=[I-np.outer(x,x@A) for x in R[:N]]
    # Invariants of the conjugacy class, sufficient on the class lists.
    def signature(g):
        y=I
        l=[]
        for _ in range(n):
            y=y@g
            d=y@R.T
            l.extend([int(np.trace(y)), np.count_nonzero(np.all(d==R.T,axis=0)),
                      np.count_nonzero(np.all(d==-R.T,axis=0))])
        return tuple(l)
    lookup={}
    for j,w in enumerate(cw):
        g=I
        for a in w: g=g@S[a]
        assert np.trace(g)==X[ext[1]-1,j]
        key=signature(g)
        assert key not in lookup
        lookup[key]=j
    idx={tuple(r):i for i,r in enumerate(R)}
    W=[[idx[tuple(x)] for x in R@g.T] for g in S]
    dot=(R@A@R.T).tolist()
    print(f'E{n}', N,'positive roots,',len(lookup),'distinct signatures')
    def moment(v,order,degree):
        k=degree//2
        active=[a for a in range(N) if dot[v][a]]
        @lru_cache(None)
        def orbits(fix):
            todo=set(active)
            result=[]
            while todo:
                a=min(todo) if order else max(todo)
                q=[a]
                todo.remove(a)
                for u in q:
                    for b in fix:
                        r=W[b][u]%N
                        if r in todo:
                            q.append(r)
                            todo.remove(r)
                result.append((a,len(q),tuple(b for b in fix if not dot[b][a])))
            return result
        def step(D,a,left):
            # D is the polynomial after the preceding y. Insert x_v's,
            # then select summand a of the next divided difference.
            L=defaultdict(int)
            F=W[a]
            for mon,mult in D.items():
                for r in range(max(1,len(mon)),left+2):
                    xs=mon+(v,)*(r-len(mon))
                    if not order: xs=tuple(reversed(xs))
                    for j,b in enumerate(xs):
                        if dot[b][a]:
                            key=tuple(sorted(xs[:j]+tuple(F[x] for x in xs[j+1:])))
                            L[key]+=mult*dot[b][a]*dot[v][a]
            return {m:t for m,t in L.items() if t}
        out=Counter()
        def rec(fix,D,g,sz,left):
            for a,l,B in orbits(fix):
                H=step(D,a,left-1)
                if not H: continue
                z=S[a]@g
                if left==1:
                    assert set(H)=={()}
                    out[lookup[signature(z)]]+=sz*l*H[()]
                else: rec(B,H,z,sz*l,left-1)
        rec(tuple(a for a in range(N) if not dot[v][a]),{():1},I,1,k)
        return {i:c for i,c in out.items() if c}
    # Use two different roots, opposite choices of orbit representatives
    # and different orders of divided differences on monomials.
    for degree in [2,4,6,8]:
        L=moment(0,True,degree)
        assert L==moment(N-1,False,degree)
        val=[Fraction(sum(w*int(row[j]) for j,w in L.items()),int(row[0])) for row in X]
        if degree==2:
            assert all(q==Fraction(2*e,n)*2 for q,e in zip(val,E))
        groups=defaultdict(list)
        for j,z in enumerate(zip(E,val)):
            groups[z].append(j)
        print(degree, 'grouped coefficients', {names[j]:L[j] for j in sorted(L)})
        print('  distinct (Euler,moment)',len(groups))
    print('Eighth moments on the non-separated Euler fibres')
    for e in sorted(set(E), reverse=True):
        pieces=[(m,J) for (a,m),J in groups.items() if a==e]
        if len(pieces)>1:
            for m,J in pieces:
                print(' ',e,str(m),['%d_%d'%tuple(params[j][:2]) for j in J])
    assert sorted(groups.values())==sorted(target)
    print('Comparison with Lusztig data passed')
if __name__=='__main__':
    if not __debug__: raise SystemExit('Run without -O')
    for n in (6,7,8): run(n)
