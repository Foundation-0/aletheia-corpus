"""Generate weight-five CSS codes using pentagons of augmented cycle-square graphs.

Standalone CPU-only Python. Run from this directory.
"""
from itertools import combinations
from pathlib import Path
from math import dist, exp
import random
import json


def construction(m):
    """Take the square of C_m and adjoin a hub. Omit the hub from X checks."""
    edges = [(i, j) for i, j in combinations(range(m + 1), 2)
             if j == m or min(j-i, m+i-j) in (1, 2)]
    x = [frozenset(i for i,e in enumerate(edges) if v in e) for v in range(m)]
    cycles = [frozenset(c) for c in combinations(range(len(edges)),5)
              if all(len(set(c) & r) % 2 == 0 for r in x)]
    all_edges = frozenset(range(len(edges)))
    count = 0
    def cover(options, rows, once, twice):
        nonlocal count
        count += 1
        uncovered = all_edges - (once | twice)
        if len(rows) == m:
            return rows if not uncovered and all(len(r & once)==1 for r in rows) else None
        if len(uncovered) > 5 * (m - len(rows)):
            return None
        if uncovered:
            rarest = min(sorted(uncovered), key=lambda e: sum(e in r for r in options))
            choices = [r for r in options if rarest in r]
        else:
            choices = options.copy()
        options = options.copy()
        for r in choices:
            options.remove(r)
            once_next = once ^ r
            twice_next = twice | (once & r)
            if any(not 1 <= len(s & once_next) <= m-len(rows) for s in rows+[r]):
                continue
            remaining = [s for s in options if len(r & s) <= 1 and not s & twice_next]
            result = cover(remaining, rows+[r], once_next, twice_next)
            if result:
                return result
        return None
    z = cover(cycles, [], frozenset(), frozenset())
    if z is None:
        raise ValueError(f'No solution for m={m}')
    return x,z,{'cycles':len(cycles),'nodes':count}


def layout(n, checks):
    pairs = sorted({p for r in checks for p in combinations(sorted(r),2)})
    pool = sorted(((i,j) for i in range(-6,7) for j in range(-6,7)),
                  key=lambda p: p[0]**2+p[1]**2)[:n]
    cost = lambda:sum(max(0,(pool[i][0]-pool[j][0])**2+(pool[i][1]-pool[j][1])**2-13)
                      for i,j in pairs)
    rng = random.Random(n)
    cur = cost()
    for t in range(30000):
        if not cur:
            break
        a,b = rng.sample(range(n),2)
        pool[a],pool[b] = pool[b],pool[a]
        trial = cost()
        if trial <= cur or rng.random() < exp((cur-trial)/(2*(1-t/30000))):
            cur = trial
        else:
            pool[a],pool[b] = pool[b],pool[a]
    radius = max(dist(pool[i],pool[j]) for i,j in pairs)
    if radius > 4:
        raise ValueError(f'Failed layout n={n}: {radius}')
    return pool


def exact(n, own, opposite, limit=4):
    span = {frozenset()}
    for row in own:
        span |= {v^row for v in span}
    by_weight = {}
    for w in range(1,limit+1):
        by_weight[w] = [frozenset(s) for s in combinations(range(n),w)
                     if all(len(set(s)&row)%2==0 for row in opposite)
                     and frozenset(s) not in span]
    return by_weight


def partition(rows):
    import networkx as nx
    edges = [(r,q) for r,row in enumerate(rows) for q in sorted(row)]
    rng = random.Random(len(rows))
    for _ in range(10000):
        rng.shuffle(edges)
        parts = [edges[::2],edges[1::2]]
        if all(nx.check_planarity(nx.Graph([(r,-1-q) for r,q in es]))[0] for es in parts):
            return parts
    raise RuntimeError("No planar partition")


if __name__=='__main__':
    for m in [6,7]:
        n = 3*m
        x,z,metrics = construction(m)
        loc = layout(n,x+z)
        dx = exact(n,x,z)
        dz = exact(n,z,x)
        doc = {'X':list(map(sorted,x)),'Z':list(map(sorted,z)),
               'coordinates':loc,'edges':partition(x+z)}
        from cnot import schedule
        for depth in (5,6):
            sol = schedule(x,z,dx,dz,depth)
            if sol:
                doc['schedule']=sol
                break
        else:
            raise RuntimeError("No suitable schedule")
        print(n,m,metrics,'CNOT depth',depth,[(w,len(dx[w]),len(dz[w])) for w in dx],max(dist(loc[i],loc[j]) for r in x+z for i,j in combinations(r,2)))
        Path(f"{n}-{m}-3.json").write_text(json.dumps(doc,indent=2)+'\n')
