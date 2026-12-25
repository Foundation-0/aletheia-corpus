#!/usr/bin/env python3
"""Replay exact counted two-track witnesses in arbitrary full rail strips."""
from math import comb, gcd
from random import Random


def parameters(w):
    q = comb(2*w, 2)
    d = min(q-1, 8*w-6)
    c_b = d + d % 2
    c_a = 3*d + 2*w - 1
    c_a += c_a % 2
    return q, c_b, c_a


def thresholds(w):
    if w == 1:
        return 2, 2
    x, y = thresholds(w//2)
    q, c_b, c_a = parameters(w)
    b = 1 << (q*(c_b+1)*x + c_b//2 + 1).bit_length()
    a = 1 << (q*(c_a+1)*max(b, y) + c_a//2 + 1).bit_length()
    return b, a


def edges(m):
    return {(i, v) for i, v in enumerate(m) if i < v}


def matching(w, rng, bipartite):
    p = list(range(w, 2*w)) if bipartite else list(range(2*w))
    rng.shuffle(p)
    m = [-1] * (2*w)
    pairs = enumerate(p) if bipartite else zip(p[::2], p[1::2])
    for u, v in pairs:
        m[u], m[v] = v, u
    assert all(m[m[x]] == x and m[x] != x for x in range(2*w))
    return tuple(m)


def pair_move(pair, m):
    for u, v in (pair, pair[::-1]):
        t = m[u]
        if t != v:
            yield tuple(sorted((t, v))), u, t


def open_routes(rows, cap, targets=None):
    start = min(edges(rows[0]))
    snapshots = [{start: 1}]
    limit = (1 << (cap+1))-1
    high = 1 << cap
    first_stagnant = None
    for i, m in enumerate(rows[1:-1], 1):
        old = snapshots[-1]
        new = dict(old)
        for pair, reach in old.items():
            shift = (reach << 1) & limit
            if shift:
                for nxt, _, _ in pair_move(pair, m):
                    new[nxt] = new.get(nxt, 0) | shift
        snapshots.append(new)
        if new == old and first_stagnant is None:
            first_stagnant = i
        if targets is not None and any(new.get(t, 0) & high for t in targets):
            break
    return start, snapshots, first_stagnant


def extract(rows, exact, rng):
    n = len(rows)-1
    targets = sorted(edges(rows[-1]))
    start, hist, stable = open_routes(rows, exact, targets)
    target = next((e for e in targets if hist[-1].get(e,0) & (1 << exact)), None)
    assert target is not None
    cursor, k, changes = target, exact, {}
    for i in range(len(hist)-1, 0, -1):
        old = hist[i-1]
        if old.get(cursor,0) & (1 << k):
            continue
        assert k > 0
        previous, u, v = next((p,u,v) for p,u,v in pair_move(cursor, rows[i])
                              if old.get(p,0) & (1 << (k-1)))
        changes[i] = (v, u)
        cursor, k = previous, k-1
    assert cursor == start and k == 0 and len(changes) == exact
    t = list(start)
    paths = [[(0, t[0])], [(0, t[1])]]
    for i in range(1, n+1):
        for j in (0, 1):
            paths[j].append((i, t[j]))
        if i in changes:
            u, v = changes[i]
            j = t.index(u)
            assert v not in t
            t[j] = v
            paths[j].append((i, v))
    assert tuple(sorted(t)) == target
    witness = paths[0] + paths[1][::-1]
    assert len(witness) == 2*n+exact+2 and len(set(witness)) == len(witness)
    # Check the actual graph after independent labellings of every level;
    # no edge validator uses the stored move itinerary.
    names = []
    for m in rows:
        a = list(range(len(m)))
        rng.shuffle(a)
        names.append(a)
    graph = set()
    for i, m in enumerate(rows):
        for u, v in edges(m):
            graph.add(frozenset(((i, names[i][u]), (i, names[i][v]))))
        if i:
            for x in range(len(m)):
                graph.add(frozenset(((i-1, names[i-1][x]), (i, names[i][x]))))
    actual = [(i, names[i][x]) for i, x in witness]
    assert len(actual) == len(set(actual))
    assert all(frozenset((u, v)) in graph for u, v in zip(actual, actual[1:]+actual[:1]))
    return len(actual), stable


def independent_static(adj, start, cap):
    states = {start}
    for _ in range(cap):
        states = {tuple(sorted((nbr, fixed))) for st in states
                  for x, fixed in (st, st[::-1])
                  for nbr in adj[x] if nbr != fixed}
    return states


def closure_audit(rng):
    counts = [0, 0]
    for w in range(2, 8):
        q, c_b, c_a = parameters(w)
        for bip in (True, False):
            cap = c_b if bip else c_a
            for _ in range(10):
                window = [matching(w, rng, bip) for _ in range(9)]
                adj = [set(m[i] for m in window) for i in range(2*w)]
                color = {0: 0}
                visit = [0]
                odd = False
                for x in visit:
                    for y in adj[x]:
                        if y not in color:
                            color[y] = 1-color[x]
                            visit.append(y)
                        elif color[x] == color[y]:
                            odd = True
                if len(visit) != 2*w or (not bip and not odd):
                    continue
                rng.shuffle(window)
                opening = matching(w, rng, bip)
                start = min(edges(opening))
                static = independent_static(adj, start, cap)
                if bip:
                    assert static == {(a,b) for a in range(w) for b in range(w,2*w)}
                else:
                    assert len(static) == q
                    assert len(independent_static(adj, start, cap+1)) == q
                # Reorder the same edges between windows, so the procedure
                # cannot assume that any specified matching occurs first.
                row = [opening]
                for _ in range(cap+2):
                    rng.shuffle(window)
                    row.extend(window)
                row.append(window[0])
                _, hist, _ = open_routes(row, cap)
                assert {p for p,mask in hist[-1].items() if mask & (1 << cap)} == static
                counts[not bip] += 1
    assert all(counts)
    return counts


def distance(adj, roots, lim, skip=()):
    d = {x: 0 for x in roots}
    q = list(roots)
    for x in q:
        if d[x] == lim:
            continue
        for y in adj[x]:
            if y not in d and (not skip or {x,y} != skip):
                d[y] = d[x] + 1
                q.append(y)
    return d


def cactus_fixture(cap, w, rng):
    h, s = 32, cap+1
    t = 2*s
    assert s%2 and min(s,h-2*s)>cap
    width = 2*w
    count = h*width
    phase = lambda x: x//width
    successor = lambda x: (x+width)%count
    mate = [-1]*count
    for i in range(h):
        a = list(range(w,2*w))
        rng.shuffle(a)
        if i in (0,s,t):
            j = a.index(w)
            a[0],a[j] = a[j],a[0]
        for x,y in enumerate(a):
            u,v = i*width+x,i*width+y
            mate[u],mate[v] = v,u
    adj = [{(x+width)%count,(x-width)%count,mate[x]} for x in range(count)]
    protect = {i*width for i in (0,s,t)}
    def rewire(x,u,y,v):
        for a,b in ((x,u),(y,v)):
            adj[a].remove(b)
            adj[b].remove(a)
        for a,b in ((x,v),(y,u)):
            assert b not in adj[a]
            adj[a].add(b)
            adj[b].add(a)
            mate[a],mate[b] = b,a
    repairs = 0
    for g in range(4,cap+1,2):
        for i in range(h):
            for a in range(w):
                x = i*width+a
                if x in protect:
                    continue
                y = mate[x]
                dx = distance(adj,[x],g-1,{x,y})
                if y not in dx:
                    continue
                assert dx[y] == g-1
                near = distance(adj,[x,y],cap)
                u = next((i*width+b for b in range(w)
                          if i*width+b not in protect and i*width+b not in near
                          and mate[i*width+b] not in near),None)
                if u is None:
                    return None
                rewire(x,y,u,mate[u])
                repairs += 1
    def check_girth():
        for x in range(count):
            assert len(adj[x]) == 3
            for y in adj[x]:
                assert (phase(x)+(x%width>=w)-phase(y)-(y%width>=w))%2
                if x<y:
                    assert y not in distance(adj,[x],cap-1,{x,y})
    check_girth()
    component = set(distance(adj,[0],count))
    def period():
        reps = sorted({min(x,mate[x]) for x in component})
        digraph = {x: set() for x in reps}
        for x in component:
            y = successor(x)
            digraph[min(x,mate[x])].add(min(y,mate[y]))
        depths = distance(digraph,[reps[0]],len(reps))
        assert len(depths) == len(reps)
        g = 0
        for x, ys in digraph.items():
            for y in ys:
                g = gcd(g, depths[x]+1-depths[y])
        return g
    assert period()==h
    u,v=s*width,s*width+w
    assert mate[0]==w and mate[u]==v and mate[t*width]==t*width+w
    rewire(0,w,v,u)  # creates 0-u and w-v
    assert set(distance(adj,[0],count))==component
    assert period()==1
    assert sum(phase(x)!=phase(mate[x]) for x in range(count))==4
    check_girth()
    return repairs


def robust_phase_audit():
    passed, repairs = 0, 0
    for cap,w in ((4,12),(6,24),(8,48)):
        count = 0
        for seed in range(2):
            n = cactus_fixture(cap,w,Random(6432+seed))
            if n is not None:
                count += 1
                repairs += n
        assert count
        passed += count
    print(f"{passed} bipartite period-one near-phase graphs, "
          f"two bad rungs each; {repairs} within-phase repairs")


def main():
    rng = Random(642126)
    witnesses = [0, 0, 0]
    stable = 0
    for w in range(2, 10):
        _, c_b, c_a = parameters(w)
        for bip in (True, False):
            c = c_b if bip else c_a
            # Directly test much shorter actual histories than the theorem's
            # uniform worst-case threshold. Those computations are checks.
            half = 1 << (max(32, 3*c)).bit_length()
            n = half - c//2 - 1
            for _ in range(7):
                seq = [matching(w, rng, bip) for _ in range(n+1)]
                length, layer = extract(seq, c, rng)
                assert length == 2*half and length & (length-1) == 0
                witnesses[not bip] += 1
                stable += layer is not None
                if not bip:
                    length, _ = extract(seq, c+1, rng)
                    assert length == 2*half+1
                    witnesses[2] += 1
    stats = closure_audit(rng)
    a = [thresholds(w) for w in range(1, 33)]
    assert all(x&(x-1)==0 and y&(y-1)==0 for x,y in a)
    assert all(x<=y and s<=t for (x,s),(y,t) in zip(a,a[1:]))
    print(f"Physical witnesses: {witnesses[0]} bipartite dyadic, "
          f"{witnesses[1]} arbitrary-rung dyadic, {witnesses[2]} odd; "
          f"{stable} histories with a stationary step")
    print(f"Static-vs-temporal full-state closure: {stats[0]} bipartite, "
          f"{stats[1]} nonbipartite connected shuffled-window checks")


if __name__ == "__main__":
    main()
    robust_phase_audit()
