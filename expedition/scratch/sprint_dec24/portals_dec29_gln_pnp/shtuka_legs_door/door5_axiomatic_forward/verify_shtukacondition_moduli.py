"""Exact finite paths, split witnesses, Horn outer test and crossings (Door 5A)."""
from bisect import bisect_left
from collections import Counter, defaultdict
from functools import cache
from itertools import (accumulate, combinations, combinations_with_replacement,
                       permutations, product)
import json
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exact import Q, check, eye, inv, mul, mv, nullspace, rat, rref


def span(rows, n):
    a, piv = rref(rows, n)
    return a[:len(piv)]


def jet(depth, basis=None):
    """Rows of basis with individual depths. Include level zero and a terminal zero."""
    n = len(depth)
    basis = eye(n) if basis is None else basis
    check(len(basis) == n and all(len(row) == n for row in basis)
          and len(span(basis, n)) == n, "bad frame")
    check(all(type(k) is int and k >= 0 for k in depth), "bad depth")
    return tuple(span([row for row, d in zip(basis, depth, strict=True) if d >= j], n)
                 for j in range(max(depth, default=0)+2))


@cache
def position(p, q):
    # Defs.lean 60-68, evaluated independently of matching decisions
    n = len(p[0])
    check(n == len(q[0]) and not p[-1] and not q[-1], "jet endpoints")
    d = [[len(a)+len(b)-len(span(a+b, n)) for b in q] for a in p]
    steps = []
    for i in range(len(p)-1):
        for j in range(len(q)-1):
            k = d[i][j]-d[i+1][j]-d[i][j+1]+d[i+1][j+1]
            check(k >= 0, "negative joint dimension")
            steps.extend([j-i]*k)
    check(len(steps) == n and sum(steps) == sum(map(len, q))-sum(map(len, p)),
          "rank or moment")
    check((not any(steps)) == (p == q), "diagonal test")
    return tuple(sorted(steps))


def same_orbit(source, target):
    """Simultaneous rational GL isomorphism for two actual flag chains.
    Compute det(sum z_i X_i) symbolically over the space of allowed maps.
    """
    n = len(source[0][0])
    if [tuple(map(len,p)) for p in source] != [tuple(map(len,p)) for p in target]:
        return False
    rows = []
    for p,q in zip(source, target, strict=True):
        for a,b in zip(p,q,strict=True):
            for x,y in product(a, nullspace(b,n)):
                rows.append(tuple(u*v for u in x for v in y))  # x X y^t = 0
    maps = nullspace(rows,n*n)
    coeff = Counter()
    for perm in permutations(range(n)):
        sign = (-1)**sum(x>y for x,y in combinations(perm,2))
        terms = {(): sign}
        for i,j in enumerate(perm):
            tmp = Counter()
            for k,v in enumerate(maps):
                if v[n*i+j]:
                    for mon,a in terms.items():
                        tmp[tuple(sorted(mon+(k,)))] += a*v[n*i+j]
            terms = tmp
        coeff.update(terms)
    return any(coeff.values())


def validate(legs):
    check(len(legs) >= 2, "solver expects at least two legs")
    n = len(legs[0])
    check(all(len(v) == n and all(type(k) is int for k in v) and any(v)
              for v in legs), "ill-formed leg")
    return tuple(tuple(sorted(v)) for v in legs)


def neg(x):
    return tuple(-v for v in reversed(x))


@cache
def half(a, b):
    """Possible sorted intermediate depths; save one consistent history each."""
    if min(a) < 0:
        return {}
    out = {}
    for v in sorted(set(permutations(b))):
        c = tuple(x+y for x, y in zip(a, v, strict=True))
        if min(c) < 0:
            continue
        order = sorted(range(len(c)), key=c.__getitem__)
        out.setdefault(tuple(c[i] for i in order), tuple(a[i] for i in order))
    return out


def meet(legs):
    n, m = len(legs[0]), len(legs)
    z = (0,)*n
    if sum(map(sum, legs)) or legs[0][0] < 0 or legs[-1][-1] > 0:
        return None
    a, b = legs[0], neg(legs[-1])
    if m == 2:
        return (z, a, z) if a == b else None
    if m == 3:
        left = half(a, legs[1])
        return (z, left[b], b, z) if b in left else None
    if m == 4:
        left, right = half(a, legs[1]), half(b, neg(legs[2]))
        common = left.keys() & right.keys()
        if common:
            d = min(common)
            return z, left[d], d, right[d], z
        return None
    # Longer queries retain labelled coordinates; no depth bound.
    states = {a: (z, a)}
    for leg in legs[1:-1]:
        nxt = {}
        for p, path in states.items():
            for v in sorted(set(permutations(leg))):
                q = tuple(x+y for x, y in zip(p, v, strict=True))
                if min(q) >= 0:
                    nxt.setdefault(q, path+(q,))
        states = nxt
    return next((p+(z,) for q, p in states.items() if tuple(sorted(q)) == b), None)


def solve(legs):
    return meet(validate(legs))


def certify(path, legs):
    z = (0,)*len(legs[0])
    check(path[0] == path[-1] == z and len(path) == len(legs)+1, "open path")
    check(all(min(p) >= 0 for p in path), "negative state")
    for p, q, l in zip(path, path[1:], legs):
        check(tuple(sorted(y-x for x, y in zip(p, q, strict=True))) == l, "wrong type")


# Fulton, arXiv:math/9908012, Sec. 1, Theorem 1. Indices stored zero-based.
@cache
def horn_indices(n):
    out = []
    for r in range(1, n):
        for i, j, k in product(combinations(range(n), r), repeat=3):
            if sum(i)+sum(j)-sum(k) != r*(r-1)//2:
                continue
            if all(sum(i[t] for t in f)+sum(j[t] for t in g)-sum(k[t] for t in h)
                   <= len(f)*(len(f)-1)//2 for f, g, h in horn_indices(r)):
                out.append((i, j, k))
    return tuple(out)


@cache
def hull(a, b):
    """Horn upper bounds for all subset sums of the decreasing output."""
    n = len(a)
    a, b = a[::-1], b[::-1]
    best = {}
    for i, j, k in horn_indices(n):
        v = sum(a[t] for t in i)+sum(b[t] for t in j)
        best[k] = min(best.get(k, v), v)
    return tuple((tuple(int(i in k) for i in range(n)), v) for k, v in sorted(best.items()))


def eliminate(rows, n):
    """Exact Fourier-Motzkin, integer coefficients, back-substitute a rational point."""
    stack = []
    for size in range(n, 0, -1):
        tight = {}
        for a, b in rows:
            if not any(a):
                if b < 0:
                    return None
                continue
            c = gcd(*a, b)
            key = tuple(x//c for x in a)
            tight[key] = min(tight.get(key, b//c), b//c)
        pos, negs, rows = [], [], []
        for a, b in tight.items():
            if a[-1] == 0:
                rows.append((a[:-1], b))
            else:
                (pos if a[-1] > 0 else negs).append((a, b))
        stack.append((pos, negs))
        for (a, b), (c, d) in product(pos, negs):
            rows.append((tuple(a[-1]*c[i]-c[-1]*a[i] for i in range(size-1)),
                         a[-1]*d-c[-1]*b))
    if any(b < 0 for a, b in rows):
        return None
    x = []
    for pos, negs in reversed(stack):
        def bound(a, b):
            return (Q(b)-sum(u*v for u, v in zip(a[:-1], x, strict=True)))/a[-1]
        lo = max((bound(a, b) for a, b in negs), default=None)
        hi = min((bound(a, b) for a, b in pos), default=None)
        check(lo is None or hi is None or lo <= hi, "FM reconstruction")
        x.append(lo if lo is not None else hi if hi is not None else Q(0))
    return tuple(x)


def horn(legs, witness=None):
    """Hermitian relaxation with PSD partial sums. None means infeasible."""
    n, m = len(legs[0]), len(legs)
    check(2 <= m <= 4, "Horn comparator covers 2-4 legs")
    if sum(map(sum, legs)) or legs[0][0] < 0 or legs[-1][-1] > 0:
        return None
    end = neg(legs[-1])
    if m == 2:
        return end if end == legs[0] else None
    rows = list(hull(*legs[:2]))
    if m == 4:
        rows.extend(hull(end, neg(legs[2])))
    e = eye(n)
    rows.extend((tuple(b-a for a, b in zip(p, q, strict=True)), 0)
                for p, q in zip(e, e[1:]))
    rows.append((tuple(-x for x in e[-1]), 0))
    s = sum(legs[0])+sum(legs[1])
    rows.extend([((1,)*n, s), ((-1,)*n, -s)])
    def satisfies(v):
        return all(sum(i*j for i, j in zip(a, v, strict=True)) <= b for a, b in rows)
    if m == 3:
        v = end[::-1]
        return v if satisfies(v) else None
    if witness is not None:
        v = tuple(sorted(witness[2], reverse=True))
    else:
        v = eliminate(rows, n)
    check(v is None or satisfies(v), "Horn witness")
    return v


def windows(cuts, flags, legs, t):
    a, t = tuple(map(rat, cuts)), rat(t)
    check(1 < t and len(a) == len(legs) and len(flags) == len(a)+1 and min(a) > 0
          and all(t*x < y for x, y in zip(a, a[1:])), "overlapping windows")
    check(flags[0] == flags[-1] == jet((0,)*len(legs[0])), "compact tails")
    walls = sorted((*a, *(x*t for x in a)))
    probes = walls+[(x+y)/2 for x, y in zip([Q(0)]+walls, walls+[walls[-1]+1], strict=True)]
    for mu in probes:
        p, q = flags[bisect_left(a, mu/t)], flags[bisect_left(a, mu)]
        hits = [i for i, x in enumerate(a) if x < mu <= t*x]
        if hits:
            i, = hits
            check(position(p, q) == legs[i] and (p, q) == (flags[i], flags[i+1]), "leg")
        else:
            check(p == q, "drift")
    return len(probes)


def crossings():
    # Compact 2D coordinate profile: span of active x and y intervals INSIDE a box.
    # X=1,2,3,4 and Y=1,2,3,4. Exterior bands are zero.
    z = (0, 0)
    def face(i, j):
        return (int(i == 2), int(j == 2)) if i in (1, 2, 3) and j in (1, 2, 3) else z
    def delta(p, q):
        return tuple(y-x for x, y in zip(p, q, strict=True))
    def add(a, b):
        return tuple(x+y for x, y in zip(a, b, strict=True))
    active = 0
    for i, j in product(range(4), repeat=2):
        p, a, b, c = face(i,j), face(i+1,j), face(i,j+1), face(i+1,j+1)
        x, y, u, v = delta(p,a), delta(a,c), delta(p,b), delta(b,c)
        check(add(x,y) == add(u,v) == delta(p,c), "nonflat square")
        for old, new in [(p,a), (a,c), (p,b), (b,c)]:
            check(position(jet(old), jet(new)) == tuple(sorted(delta(old,new))), "edge type")
        active += int(any(x) and any(u))
    # No compatible final flag, although degrees commute and each route is legal.
    up,side = half((0,2),(-1,1)),half((1,1),(-1,1))
    check(up.keys()=={(1,1)} and side.keys()=={(0,2)}, "square obstruction")
    print("2D degree-flat square IMPOSSIBLE: disjoint terminal profiles",list(up),list(side))
    # Same edge types, different endpoints under two orders of shear transports.
    a, b = ((1,1),(0,1)), ((1,0),(1,1))
    def line(x):
        return jet((1,0), (x, (-x[1], x[0])))
    x = (1,1)
    paths = [(x, mv(g,x), mv(f,mv(g,x))) for f,g in [(a,b),(b,a)]]
    for path in paths:
        check(all(position(line(p), line(q)) == (-1,1) for p,q in zip(path,path[1:])),
              "line change")
    check(line(paths[0][-1]) != line(paths[1][-1]), "false flatness")
    # Genuine noncommutative braid repair, R(a,b)=(aba^-1,a).
    def braid(t, order, repair):
        t = list(t)
        for k in order:
            f, g = t[k:k+2]
            t[k:k+2] = (mul(mul(f,g), inv(f)) if repair else mul(f,g), f)
        return tuple(t)
    def word(t):
        return mul(mul(*t[:2]), t[2])
    examples = (a,b,inv(a),inv(b),eye(2))
    for t in product(examples, repeat=3):
        u = braid(t, (0,1,0), True)
        check(u == braid(t, (1,0,1), True) and word(u) == word(t), "braid law")
    t = a,b,a
    check(braid(t,(0,1,0),False) != braid(t,(1,0,1),False), "false YB rule")
    print("2D: 16 squares, simultaneous outgoing changes", active,
          "equal-type holonomy COUNTEREXAMPLE", [p[-1] for p in paths],
          "Hurwitz YB PASS 125, naive product YB COUNTEREXAMPLE")


def reference(n, m, limit):
    """Independent enumeration by one-dimensional excursions, not by leg matchings."""
    walks = [w for w in product(range(-limit,limit+1), repeat=m)
             if sum(w) == 0 and min(accumulate(w)) >= 0]
    return {tuple(tuple(sorted(v)) for v in legs)
            for cols in combinations_with_replacement(walks, n)
            for legs in (tuple(zip(*cols, strict=True)),) if all(map(any, legs))}


def census(n, m, catalog):
    alphabet = [a for a in combinations_with_replacement(range(-2,3), n) if any(a)]
    starts = [a for a in alphabet if a[0] >= 0]
    ends = defaultdict(list)
    for a in starts:
        ends[sum(a)].append(neg(a))
    oracle = reference(n, m, 2)
    seen = set()
    counts = Counter()
    for seq in product(starts, *([alphabet]*(m-2))):
        for last in ends[sum(map(sum, seq))]:
            legs = seq+(last,)
            p = meet(legs)
            h = horn(legs, p)
            if p:
                check(h is not None, "Horn false negative")
                certify(p, legs)
                seen.add(legs)
                kind = "YES"
            else:
                kind = "GAP" if h is not None else "HORN_NO"
            counts[kind] += 1
            if catalog:
                print(json.dumps([legs,kind,p], separators=(',',':')), file=catalog)
    check(seen == oracle, "excursion oracle")
    total = len(alphabet)**m
    print(n, m, total, total-sum(counts.values()), counts["HORN_NO"], counts["GAP"], counts["YES"])
    return total


def regressions():
    z = jet((0,0))
    a,b,c = (jet((1,0), (v, (-v[1],v[0]))) for v in [(1,0),(0,1),(1,Q(2,3))])
    labels = ((0,1),(-1,1),(-1,1),(-1,0))
    flags = z,a,b,c,z
    cells = sum(windows((1,2,4,5), flags, labels, t)
                for t in (Q(1001,1000), Q(6,5), Q(1249,1000)))
    check(len(set(flags[1:-1])) == 3, "three distinct lines")
    split = tuple(map(jet,solve(labels)))
    check([position(p,q) for p,q in zip(split,split[1:])] == list(labels), "split positions")
    check(not same_orbit(flags,split) and same_orbit(flags,(z,c,a,b,z)), "GL orbit separation")
    for n in (2,3,4):
        depths = tuple(range(n))
        change = tuple(tuple(int(i==j)+int(j==i+1) for j in range(n)) for i in range(n))
        chain = (jet(depths),jet(depths[::-1]))
        image = (jet(depths,change),jet(depths[::-1],change))
        check(same_orbit(chain,image) and position(*chain)==position(*image), "orbit invariance")
    for n in (2,3,4):
        def pad(x):
            return tuple(sorted(x+(0,)*(n-2)))
        for m in (3,4):
            def family(mid):
                v = tuple(sorted(mid+(1,)*(n-2)))
                end = tuple(sorted((-5,-1)+(-1,)*(n-2)))
                return (pad((0,4)),v)+((end,) if m == 3 else ((1,)*n, tuple(x-1 for x in end)))
            left,right,gap = map(family, [(1,1),(-3,5),(-1,3)])
            check(all(2*c == a+b for x,y,z0 in zip(left,right,gap,strict=True)
                      for a,b,c in zip(x,y,z0,strict=True)), "midpoint")
            check(solve(left) and solve(right) and not solve(gap) and horn(gap) is not None,
                  "nonconvex Horn gap")
        huge = ((0,)*(n-1)+(10**20,), (-10**20,)+(0,)*(n-1))
        check(solve(huge) and horn(huge), "binary input")
        print("rank",n,"Horn rows",dict(Counter(len(i) for i,j,k in horn_indices(n))))
    check(solve(labels) and solve(((1,), (2,), (-1,), (1,), (-3,))), "long path")
    for bad in [((0,), (0,)), ((1,2),(-3,)), ((True,),(-1,))]:
        try:
            solve(bad)
        except ValueError:
            continue
        raise ValueError("malformed input accepted")
    print("PASS dilation cells", cells, "nonsplit flags, 6 nonconvex midpoint gaps, invalid input guards")
    crossings()


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--solve":
        legs = validate(json.loads(sys.argv[2]))
        p = meet(legs)
        if p:
            certify(p, legs)
        print(json.dumps({"answer": "YES" if p else "IMPOSSIBLE", "path":p,
                          "PSD_Horn":horn(legs) if len(legs)<=4 else "not run"}, default=str))
        return
    regressions()
    print("n m total sign_or_trace_reject Horn_reject Horn_only jet_yes")
    def run(out):
        print("PASS all tuples", sum(census(n,m,out) for n,m in product((2,3,4),repeat=2)))
    if len(sys.argv) == 3 and sys.argv[1] == "--catalog":
        with open(sys.argv[2], "w", encoding="utf8") as f:
            run(f)
    else:
        check(len(sys.argv) == 1, "use --solve JSON or --catalog FILE")
        run(None)


if __name__ == "__main__":
    main()
