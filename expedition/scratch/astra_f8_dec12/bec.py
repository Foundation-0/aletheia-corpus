"""Exhaustive unlabeled degree-two inputs, labelled boards and carrier arithmetic."""
from itertools import permutations, product
from collections import Counter
from fractions import Fraction as Q
from math import isqrt


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def pieces(n, least=(1, 0)):
    if n == 0:
        yield ()
    for size in range(least[0], n + 1):
        for circular in range(int(size >= 3) + 1):
            if (size, circular) >= least:
                for tail in pieces(n - size, (size, circular)):
                    yield ((size, circular),) + tail


def red(parts):
    result = []
    start = 0
    for size, cycle in parts:
        result.extend((i, i + 1) for i in range(start, start + size - 1))
        if cycle:
            result.append((start, start + size - 1))
        start += size
    return result


def blue(l, wires):
    return [(2*i, 2*i+1) for i in range(l)] + [
        (2*x+b, 2*y+(b ^ t)) for x, y, t in wires for b in range(2)]


def disjoint(n, edges, obstacle):
    graph = [0] * n
    forbidden = [0] * n
    for board, items in ((graph, edges), (forbidden, obstacle)):
        for x, y in items:
            board[x] |= 1 << y
            board[y] |= 1 << x
    assignments = [-1]*n

    def search(unused):
        if not unused:
            return True
        best = n+1
        for i in range(n):
            if assignments[i] >= 0:
                continue
            domain = unused
            for j, v in enumerate(assignments):
                if v >= 0 and graph[i] >> j & 1:
                    domain &= ~forbidden[v]
            if domain.bit_count() < best:
                chosen, allowed, best = i, domain, domain.bit_count()
                if not best:
                    return False
        while allowed:
            b = allowed & -allowed
            allowed -= b
            assignments[chosen] = b.bit_length()-1
            if search(unused ^ b):
                return True
            assignments[chosen] = -1
        return False

    if not search((1 << n)-1):
        return False
    check(len(set(assignments)) == n and all(
        not (forbidden[assignments[i]] >> assignments[j] & 1) for i,j in edges), assignments)
    return True


def small():
    for l in (4, 6):
        cases = []
        if l == 4:
            cases.extend([("path", [(i,i+1,0) for i in range(3)]),
                          ("star", [(0,i,0) for i in range(1,4)])])
        for bit in range(2):
            cases.append((f"C{l}/{bit}", [(i, (i+1)%l, bit if i==l-1 else 0) for i in range(l)]))
        if l == 6:
            for x,y in ((0,0),(0,1),(1,1)):
                cases.append((f"2C3/{x}{y}", [(0,1,0),(1,2,0),(2,0,x),(3,4,0),(4,5,0),(5,3,y)]))
        examples = list(pieces(2*l))
        for name, wires in cases:
            b = blue(l, wires)
            fail = [a for a in examples if not disjoint(2*l, red(a), b)]
            print(name, "tested", len(examples), "failures", len(fail), fail[:3])
    # At L=s+1=3, a full identity product gives a prism. A red triangle
    # cannot fit because the complement of the prism is a six-cycle.
    check(not disjoint(6, red(((3,1),(3,1))), blue(3,[(0,1,0),(1,2,0),(2,0,0)])), "slack")


def boards():
    for s in (2,3,4):
        choices = [sum(1<<(s*i+j) for i,j in enumerate(p)) for p in permutations(range(s))]
        lines = [((1<<s)-1) << (s*i) for i in range(s)] + [
            sum(1<<(i+s*j) for j in range(s)) for i in range(s)]
        bad = Counter()
        for mask in range(1<<(s*s)):
            if any(not mask & m for m in choices):
                continue
            star = any((mask & v) == v for v in lines)
            cost = mask.bit_count()
            check(cost >= (s if star else 2*(s-1)), (s,mask))
            if not star and cost == 2*(s-1):
                a,b = [sum(bool(mask & v) for v in block) for block in (lines[:s],lines[s:])]
                check(sorted((a,b))==[2,s-1] and a*b==cost, mask)
            bad[star,cost] += 1
        print("boards",s,1<<(s*s),sum(bad.values()),"nonstar equality",bad[False,2*(s-1)])
    # Two one-slot columns both force row zero, and the chord forbids
    # pairing them. Exhaust all compatible products, not just their signs.
    for s in (3,4,5):
        p = list(permutations(range(s)))
        ways = {tuple(inv[c[a[i]]] for i in range(s))
                for a in p if a[0]==0 for inv in p if inv[0]==0 for c in p if c[0]!=0}
        check(ways == {a for a in p if a[0]!=0}, len(ways))
        print("thin collision",s,len(ways),len(p))


def arithmetic():
    count = 0
    for p in range(8, 101):
        for q in range(8, p+1):
            use = lambda c: {0:0,1:1,c:0,**dict.fromkeys(range(3,c-1),2)}
            possible = {i+j for i,x in use(p).items() for j,y in use(q).items() if x+y<=4}
            check(set(range(2,p+q-1)) <= possible, (p,q))
            count += p+q-3
    print("two-carrier quota tests",count)
    for p in range(3,65):
        for plus in range(p):
            residues = {0}
            for i in range(p-1):
                residues |= {(x+(1 if i<plus else -1))%p for x in residues}
            check(len(residues)==p,p)
    for s in range(4,100002,2):
        k, w, r = s//2, 2*(s-1), s//1000
        check((k+2)*w-3*(s-2)==s*s+2 and s+k*w==s*s,s)
        check(Q(4*(s+2),5)*(3*s-2)>2*(s*s+r*w),s)
        if s>=1000:
            check(k-24*(2*r)>0 and k-r-s//32-s//100-1-Q(s,10)>Q(s,3),s)
    for t in (10**4, 10**6, 10**9):
        s = t**6
        d,h,b,r = t**4,3*t*t,s//10**8,s//1000
        check(isqrt(s)*100<d and 38*(r+b)+8*d+8*h+1000<Q(s,25),s)
        check(64*(r+b+1)<Q(65*s,1000),s)
    for e in (Q(1),Q(1,10**5),Q(1,10**9),Q(1,10**12),Q(1,10**18)):
        sigma, beta = min(Q(1,10**11),e/100), min(Q(1,10**6),e/24)
        check(sigma<=Q(24,100)*beta and 8*beta+2*sigma<e/2,e)
    print("cut identities, hub scales, reserve endpoints and signed residues passed")


small()
boards()
arithmetic()
