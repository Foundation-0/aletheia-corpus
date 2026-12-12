"""Exact edge-based matching polynomial and terminal game with colour occupancies."""
from fractions import Fraction as Q
from itertools import combinations
from functools import lru_cache

def need(result):
    if not result:
        raise ArithmeticError("mismatch")

def matching():
    edges={(0,2):-8,(0,3):10,(1,2):10,(1,3):11}
    degree=[sum(z for e,z in edges.items() if v in e) for v in range(4)]
    def value(t):
        ans=0
        for d in range(3):
            for matched in combinations(edges,d):
                endpts={i for e in matched for i in e}
                if len(endpts)!=2*d: continue
                weight=1
                for edge in matched:weight*=t*edges[edge]
                for v in set(range(4))-endpts:weight*=1-t*degree[v]
                ans+=weight
        return ans
    # Five-point central difference exact for a quartic.
    t=Q(1,20)
    derivative=(value(-t)-8*value(0)+8*value(2*t)-value(3*t))/12+23*t*value(t)
    need(derivative == Q(-32517,800000))
    print("matching radial derivative divided by exp(23/20)",derivative)
def leaf(n):
    # X anonymous slots, Y three unordered pairs plus one singleton.
    # For each pair store (used colours, remaining count, satellite state).
    # Satellite state 0 blank, 1 harmless, 2 removes v. v has bit 4.
    opts=(1,4) if n==1 else (1,2,4)
    @lru_cache(None)
    def bob(x,rx,pairs,free,turn):
        y=free
        for mask,slots,sat in pairs:y|=mask
        if rx and all(c&y for c in opts if c!=4): return True
        if any(slots and all(c & (x|(4 if sat==2 else 0)) for c in opts) for _,slots,sat in pairs):return True
        if not rx and free and not any(slots or not sat for _,slots,sat in pairs):return False
        def steps():
            for c in opts:
                if not free and not x&c:
                    yield x,rx,pairs,c
                if rx and c!=4 and not y&c:
                    yield x|c,rx-1,pairs,free
            for j,(mask,slots,sat) in enumerate(pairs):
                def edit(t):
                    return x,rx,tuple(sorted(pairs[:j]+(t,)+pairs[j+1:])),free
                if not sat:
                    yield edit((mask,slots,1))
                    if not mask&4:yield edit((mask,slots,2))
                for c in opts:
                    if slots and not c&x and not(c==4 and sat==2):
                        yield edit((mask|c,slots-1,sat))
        for child in steps():
            if bob(*child,not turn)==turn:return turn
        return not turn
    need(bob(0,3,((0,2,0),)*3,0,False))
    print('leaf protected',n,'Bob wins, symmetry-reduced states',bob.cache_info().currsize)
matching()
leaf(1)
leaf(2)
def boxes():
    count=0
    peak=None
    for i in range(12):
        h=Q(10+i,20)
        cap=h+Q(1,20)
        a=min(1,(1+h)/2)
        low=(1+(Q(3,4)+3*a)/2)/9
        for j in range(10):
            m=Q(30+j,40)
            if 2*m>1+cap:continue
            R=[m]+[max(m,a-Q(j+1,40*size)) for size in range(1,4)]
            D=[4*p-1-cap for p in R]
            high=(1+sum(r/d for r,d in zip(R,D)))/(7+sum(1/d for d in D))
            need(min(D)>0 and 0<low<=high<m and 4*high<=1+cap)
            for n in (2,3):
                pts={Q(-10),Q(1)}
                rules=[]
                for r in R[:n]:
                    terms=[(Q(0),Q(0)),(Q(0),Q(1)),(Q(-1),1-r),(Q(-2),1-2*r+cap)]
                    pts.update((b-d)/(c-a1) for (a1,b),(c,d) in combinations(terms,2) if a1!=c)
                    rules.append(terms[1:])
                for x in pts:
                    result=x
                    for r,d,rule in zip(R,D,rules):
                        v=min(z*x+b for z,b in rule)
                        result+=v*((r-high)/2 if v<0 else (r-low)/d)
                    need(result<=low)
                    if peak is None or result-low>peak: peak=result-low
            count+=1
    print('four-star large-sum rectangles',count,'smallest margin',-peak)
boxes()
