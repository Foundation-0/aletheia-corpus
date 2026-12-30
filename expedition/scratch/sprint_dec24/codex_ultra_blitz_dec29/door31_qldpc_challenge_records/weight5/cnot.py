"""Solve exact CSS scheduling with hook, collision and commutation conditions."""
from itertools import combinations
from pysat.formula import IDPool
from pysat.solvers import Solver


def schedule(x, z, dx, dz, depth=5):
    pool = IDPool()
    def var(r,q,t):
        return pool.id(('edge',r,q,t))
    cnf = []
    def amo(group):
        for a,b in combinations(group,2):
            cnf.append([-a,-b])
    rows = x+z
    for r,row in enumerate(rows):
        for q in sorted(row):
            lits = [var(r,q,i) for i in range(depth)]
            amo(lits)
            cnf.append(lits)
        for t in range(depth):
            amo([var(r,q,t) for q in sorted(row)])
    for q in sorted(set.union(*(set(s) for s in rows))):
        for t in range(depth):
            amo([var(i,q,t) for i,s in enumerate(rows) if q in s])
    for i,a in enumerate(x):
        for j,b in enumerate(z,len(x)):
            common = sorted(a & b)
            if not common:
                continue
            if len(common)!=2:
                raise ValueError('Expected only intersections of size two')
            rel = pool.id(('rel',i,j))
            for q in common:
                for t,u in combinations(range(depth),2):
                    cnf.append([-var(i,q,t),-var(j,q,u),rel])
                    cnf.append([-var(i,q,u),-var(j,q,t),-rel])
    for offset,block,distances in [(0,x,dx),(len(x),z,dz)]:
        hooks = {}
        for i,r in enumerate(block,offset):
            for a,b in combinations(sorted(r),2):
                h = pool.id(('hook',i,a,b))
                p = frozenset((a,b))
                if any(p <= l for l in distances[3]):
                    cnf.append([-h])
                hooks[h] = p
                for t,u in combinations(range(depth),2):
                    extra = [var(i,q,v) for q in sorted(r-{a,b}) for v in range(u)]
                    other = [var(i,q,v) for q in sorted(r-{a,b}) for v in range(t+1,depth)]
                    for a1,b1 in ((a,b),(b,a)):
                        for proof in (extra,other):
                            cnf.append([-var(i,a1,t),-var(i,b1,u),h]+proof)
        weight_four = set(distances[4])
        for h,k in combinations(hooks,2):
            if hooks[h]^hooks[k] in weight_four:
                cnf.append([-h,-k])
    with Solver(name="cadical195",bootstrap_with=cnf) as sat:
        if not sat.solve():
            return None
        true = set(sat.get_model())
        return [[(r,q) for r,row in enumerate(rows) for q in sorted(row)
                 if var(r,q,t) in true] for t in range(depth)]
