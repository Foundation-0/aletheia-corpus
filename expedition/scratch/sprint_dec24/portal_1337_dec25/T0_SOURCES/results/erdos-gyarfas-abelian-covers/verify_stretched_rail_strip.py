#!/usr/bin/env python3
"""Witness replay for unequal vertical lengths and signed rung returns."""
from math import comb
from random import Random


def edge(u, v):
    return tuple(sorted((u, v)))


def make(v, types, levels, seed):
    rng = Random(seed)
    rows, a = [], []
    for i in range(levels):
        x, y, sign = types[i % len(types)]
        rows.append(edge(x, y))
        delta = [rng.randrange(3) for _ in range(v)] if i else [0]*v
        if i:
            delta[y] = (1 + delta[x] - sign) % 2 + 2*rng.randrange(2)
        a.append([5*i + q for q in delta])
    return rows, a


def move_sign(a, i, x, y):
    return 1+a[i][x]-a[i][y]


def static_paths(start, adj):
    parent = {start: None}
    q = list(parent)
    for s in q:
        for x in s:
            for y in adj[x]:
                if y not in s:
                    nxt = edge(next(u for u in s if u != x), y)
                    if nxt not in parent:
                        parent[nxt] = (s, x, y)
                        q.append(nxt)
    return parent


def moves(parent, end):
    p = []
    while parent[end] is not None:
        end, x, y = parent[end]
        p.append((x,y))
    return p[::-1]


def ordered_cycle(cycle, occupied):
    m = len(cycle)
    need = [set() for _ in cycle]
    for i,x in enumerate(cycle):
        before = (i-1)%m
        if x in occupied:
            need[before].add(i)
        else:
            need[i].add(before)
    out, done = [],set()
    while len(done)<m:
        i = next(j for j in range(m) if j not in done and need[j]<=done)
        done.add(i)
        out.append((cycle[i],cycle[(i+1)%m]))
    return out


def schedule(rows, a, begin, plan):
    route = []
    for x,y,sign in plan:
        begin = next(j for j in range(begin,len(rows)) if rows[j]==edge(x,y)
                     and (sign is None or move_sign(a,j,x,y)%2==sign))
        route.append((begin,x,y))
        begin += 1
    return route,begin


def span(rows,a,begin,group,pair):
    seen={}
    for j in range(begin,min(begin+group,len(rows))):
        x,y=rows[j]
        if (x in pair)==(y in pair):
            continue
        if y in pair:
            x,y=y,x
        key=(x,y,a[j][x]-a[j][y])
        if key in seen:
            return [(seen[key],x,y),(j,y,x)]
        seen[key]=j
    raise AssertionError("no repeated clock difference in this fixture window")


def expands(rows,a,terminal,all_moves):
    s = list(rows[0])
    given = {i:(x,y) for i,x,y in all_moves}
    assert len(given)==len(all_moves)
    paths = [[(x,a[0][x])] for x in s]
    legal_rungs=set()
    for i in range(terminal+1):
        x,y=rows[i]
        legal_rungs.add(frozenset(((x,a[i][x]),(y,a[i][y]))))
        if i==0:
            continue
        for j,x in enumerate(s):
            paths[j].extend((x,k) for k in range(a[i-1][x]+1,a[i][x]+1))
        if i in given:
            x,y=given[i]
            assert y not in s and rows[i]==edge(x,y)
            j=s.index(x)
            paths[j].append((y,a[i][y]))
            s[j]=y
    assert edge(*s)==rows[terminal]
    witness=paths[0]+paths[1][::-1]
    assert len(set(witness))==len(witness)
    for x,y in zip(witness,witness[1:]+witness[:1]):
        assert (x[0]==y[0] and abs(x[1]-y[1])==1) or frozenset((x,y)) in legal_rungs
    formula=sum(a[terminal][x] for x in s)+2+sum(move_sign(a,*m) for m in all_moves)
    assert len(witness)==formula
    return len(witness)


def audit(mode,seed):
    if mode=="balanced":
        # Unsigned triangle, balanced signed triangle.
        v=3
        types=[(0,1,1),(1,2,1),(0,2,0)]
        parity_cycle=None
    elif mode=="spanning":
        # Even spanning rail cycle with odd signed sum, no parking rail.
        v=4
        types=[(0,1,0),(1,2,0),(2,3,0),(0,3,1)]
        parity_cycle=(0,1,2,3)
    else:
        # Underlying simple rung graph is a path; one edge has opposite types.
        v=4
        types=[(0,1,0),(0,1,1),(1,2,0),(2,3,0)]
        parity_cycle=(0,1)
    K,D,gap=8,3,1
    d=comb(v,2)-1
    q=d+1
    extra=(2*d+v)*(D+1) if parity_cycle else 0
    M=2+2*D+d*(D+1)+extra
    budget=K*gap+M
    t=2*(v-2)*(2*D+1)
    b=len(types)
    windows=budget*(t+1)+q
    start_terminal=1+windows*b+50
    if parity_cycle:
        start_terminal+=150
    dyadic = 1 << (10*start_terminal+M+10).bit_length()
    rows,a=make(v,types,dyadic//10+M+100,seed)
    assert all(max(row)-min(row)<=D for row in a)
    assert all(1<=a[i+1][x]-a[i][x]<=K for i in range(len(a)-1) for x in range(v))
    seen_parity={(x,y):s for x,y,s in types} if not parity_cycle else None
    if seen_parity is not None:
        assert all(move_sign(a,j,*e)%2==seen_parity[e] for j,e in enumerate(rows))
    adj=[set() for _ in range(v)]
    sign={}
    for x,y,s in types:
        adj[x].add(y);adj[y].add(x);sign[edge(x,y)]=s
    lower=rows[0]
    parent=static_paths(lower,adj)
    assert len(parent)==q
    loops=[span(rows,a,1+j*(t+1)*b,(t+1)*b,lower) for j in range(budget)]
    assert all(sum(move_sign(a,*move) for move in loop)==2 for loop in loops)
    cursor=1+budget*(t+1)*b
    odd=[]
    if parity_cycle:
        hold=edge(parity_cycle[0], next(x for x in range(v) if x not in parity_cycle)) \
            if len(parity_cycle)==2 else edge(*parity_cycle[:2])
        approach=[(x,y,sign[edge(x,y)]) for x,y in moves(parent,hold)]
        return_plan=[(y,x,s) for x,y,s in approach[::-1]]
        mid=[(0,1,0),(1,0,1)] if len(parity_cycle)==2 else [
            (x,y,sign[edge(x,y)]) for x,y in ordered_cycle(parity_cycle,hold)]
        odd,cursor=schedule(rows,a,cursor,approach+mid+return_plan)
        assert sum(move_sign(a,*move) for move in odd)%2==1
    plans={}
    for r in set(rows):
        route,finish=schedule(rows,a,cursor,[(x,y,None) for x,y in moves(parent,r)])
        assert finish<start_terminal
        if not parity_cycle:
            assert finish<=cursor+q*b  # explicit finite preparation window
        plans[r]=route
    lengths={}
    choices=(0,1) if parity_cycle else (0,)
    for target_parity in choices:
        cand=[]
        for n in range(start_terminal,len(rows)):
            r=rows[n]
            route=plans[r]
            base=a[n][r[0]]+a[n][r[1]]+2+sum(move_sign(a,*k) for k in route)
            use=bool(base%2!=target_parity)
            assert not use or odd
            if use:
                base+=sum(move_sign(a,*k) for k in odd)
            assert base%2==target_parity and abs(base-2*a[n][0])<=M
            cand.append((base,n,use))
        tests = list(range(cand[0][0],cand[0][0]+19,2))
        if target_parity == 0:
            tests.append(dyadic)
        for want in tests:
            j=next(i for i,q in enumerate(cand) if q[0]>want)
            base,n,use=cand[j-1]
            num=(want-base)//2
            assert 0<=num<=budget
            use_moves=[k for ll in loops[:num] for k in ll]
            if use:
                use_moves+=odd
            use_moves+=plans[rows[n]]
            assert expands(rows,a,n,use_moves)==want
            lengths[want]=num
    assert dyadic in lengths
    return len(lengths),sum(x>0 for x in lengths.values())


def main():
    for name in ("balanced","spanning","parallel"):
        out=[audit(name,s) for s in range(3)]
        print(f"{name}: {sum(x for x,y in out)} expanded cycles, "
              f"{sum(y for x,y in out)} with optional two-edge returns")


if __name__=="__main__":
    main()
