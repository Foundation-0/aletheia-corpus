"""Exact probes. Run from the report directory, standard library only."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial, perm
from collections import Counter
import json


def check(value, label):
    if not value:
        raise ArithmeticError(label)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def mean(rows):
    return tuple(Q(sum(col), len(rows)) for col in zip(*rows, strict=True))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def certificate():
    S = tuple(Q(i, 65) for i in (15, 36, 20, 48))
    w = tuple(Q(i, 65) for i in (48, -20, -36, 15))
    check(dot(w, w) == dot(S, S) == 1 and dot(w, S) == 0, "polar")
    obs = (0, 0, 1, 2, 3, 0)
    def tangent(z):
        return sub(z, tuple(a*dot(z, w) for a in w))

    def draw(batch, z):
        return tuple(4*v*batch.count(i)/len(batch) for i, v in enumerate(z))

    def path(batches):
        z = S
        for batch in reversed(batches):
            y = draw(batch, z)
            z = sub(z, tangent(y))
        return z, y

    def estimate(paths):
        rows = list(paths)
        return mean([a for a, b in rows]), mean([b for a, b in rows])

    def singles(words):
        return estimate(path([(i,) for i in word]) for word in words)

    check(path([(0,), (1,)])[0] != path([(1,), (0,)])[0], "commutator")
    old, records = S, []
    for k in range(1, 5):
        b = len(obs)//k
        z, y = singles(permutations(obs, k))
        # Cache identical ordered lists of unordered batches, retaining multiplicity.
        groups = Counter(tuple(tuple(sorted(p[j*b:(j+1)*b])) for j in range(k))
                         for p in permutations(obs))
        check(sum(groups.values()) == factorial(6), "permutation mass")
        batch = estimate(pair for g, m in groups.items() for pair in [path(g)]*m)
        check(batch == (z, y) and dot(y, w) == dot(batch[1], w), "batch")
        check(tangent(y) == sub(old, z), "telescope")
        if k == 2:
            check(z != singles(product(obs, repeat=2))[0], "reused labels")
            check(z != singles(permutations(range(4), 2))[0], "deduplicated")
        old = z
        records.append(dict(k=k, b=b, words=perm(6,k), residual=list(map(str,z)),
                            normal=str(dot(w,y))))
    return records


def connected(mask):
    seen = {0}
    for _ in range(5):
        for e in range(9):
            pair = {e//3, 3+e%3}
            if mask >> e & 1 and pair & seen:
                seen.update(pair)
    return len(seen) == 6


def tables(a, b):
    rows = [[v for v in product(range(t+1), repeat=3) if sum(v)==t] for t in a]
    for r in product(*rows):
        if tuple(map(sum,zip(*r))) == b:
            yield sum(1 << (3*i+j) for i in range(3) for j in range(3) if r[i][j])


def transport():
    totals, feasible = {}, {}
    for a,b in product(((3,3,3),(1,4,4)), repeat=2):
        supports = list(tables(a,b))
        bins = Counter()
        for m in range(512):
            union = 0
            for t in supports:
                if not t & ~m:
                    union |= t
            slack = []
            for s in range(1,8):
                rows = [i for i in range(3) if s>>i&1]
                neighbors = {j for i in rows for j in range(3) if m>>(3*i+j)&1}
                slack.append(sum(b[j] for j in neighbors)-sum(a[i] for i in rows))
            ok = min(slack)>=0
            strict = ok and min(slack[:-1])>0
            check(ok == bool(union), "cut vs table")
            check(strict == connected(union), "strict vs support")
            trans = sum(((m>>(3*i+j))&1)<<(3*j+i) for i,j in product(range(3),repeat=2))
            if (b,a,trans) in feasible:
                check(feasible[b,a,trans] == (ok,strict), "transpose")
            feasible[a,b,m] = ok,strict
            cover = all(any(m>>(3*i+j)&1 for j in range(3)) for i in range(3))
            bins['rows'] += cover
            bins['both'] += cover and slack[-1]==0
            bins['feasible'] += ok
            if connected(m):
                bins['connected'] += 1
                bins['strict' if strict else 'tight' if ok else 'fail'] += 1
        if a == b:
            check(min(bins[x] for x in ("strict","tight","fail"))>0, "empty control")
        else:
            check(bins["tight"] == 0, "disjoint proper subset sums")
        totals[''.join(map(str,a))+'-'+''.join(map(str,b))]=dict(bins)
    u,v=(3,3,3),(1,4,4)
    flips=sum(feasible[u,u,m][0]!=feasible[v,v,m][0] for m in range(512))
    check(flips>0, "load swap")
    return dict(counts=totals, feasibility_flips=flips)


def costs():
    def work(loop,a,b):
        total = Q(0)
        for (x,y),(u,v) in zip(loop,loop[1:]):
            # midpoint integration is exact for the affine field
            congestion = x+u+y+v-2
            total += (u-x)*(congestion+a*(y+v-1))+(v-y)*(congestion+b*(x+u-1))
        return total
    nonzero = 0
    for a,b,i,j in product(range(3),range(3),range(4),range(4)):
        x,y,h=Q(i,4),Q(j,4),Q(1,4)
        loop=[(x,y),(x+h,y),(x+h,y+h),(x,y+h),(x,y)]
        value=work(loop,a,b)
        check(value == 2*(b-a)*h*h == -work(loop[::-1],a,b), "curl")
        check(work(loop,a+b,b+a)==0, "charge")
        nonzero += value!=0
    check(nonzero==96, "asymmetry")
    def shares(f,exit_weight):
        return [Q(z,3*f+exit_weight) for z in (f,2*f,exit_weight)]
    check(shares(1,0)==shares(2,0) and shares(1,1)!=shares(2,1), "outside")
    return dict(rectangles=144, nonzero=nonzero, repaired_nonzero=0,
                exit=[str(shares(f,1)[2]) for f in (1,2)])


def hidden():
    # (next readiness, reward) indexed by readiness and action idle/use/reset.
    env=(((0,0),(0,0),(1,-2)),((1,0),(0,1),(1,-2)))
    count,wrong=0,0
    for n in range(7):
        for word in product(range(3),repeat=n):
            ready,score,pooled=1,0,0
            for action in word:
                nxt,reward=env[ready][action]
                check(-reward+ready-nxt>=0, "potential")
                ready,score=nxt,score+reward
                pooled+=env[1][action][1]
            segments=''.join(map(str,word)).split('2')
            expected=sum('1' in part for part in segments)-2*(len(segments)-1)
            check(score==expected and score<=1, "segment oracle")
            check(ready==int('1' not in segments[-1]), "restored state")
            count+=1
            wrong+=pooled!=score
    check(wrong>0 and env[1][1][1]>0, "false cycle")
    u,v=(1,2),(Q(2,3),Q(-1,3))
    rounded=tuple(map(round,v))
    check(dot(u,v)==0 and dot((1,1),v)==Q(1,3) and dot(u,rounded)==1, "drift")
    return dict(words=count, pooled_errors=wrong, full_errors=0,
                aligned=str(dot(u,v)), oblique=str(dot((1,1),v)), rounded=dot(u,rounded))


if __name__ == "__main__":
    print(json.dumps(dict(certificate=certificate(), transport=transport(),
                          costs=costs(), hidden=hidden()),sort_keys=True,indent=2))
