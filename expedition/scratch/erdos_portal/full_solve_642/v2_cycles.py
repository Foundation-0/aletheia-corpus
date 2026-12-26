#!/usr/bin/env python3
"""Independent verifier V2 (no shared code with V1/C).
Enumerates every simple cycle explicitly (DFS from its least vertex, one orientation)
and counts chords = edges of G joining two cycle vertices that are not cycle edges.
A graph is GOOD iff every cycle C has chords < |C|.  Integer arithmetic only."""
import sys
from itertools import combinations

def first_bad_cycle(n, edges):
    nb = [set() for _ in range(n)]
    for u, v in edges:
        if u == v or v in nb[u]:
            raise ValueError("not a simple graph")
        nb[u].add(v); nb[v].add(u)
    for s in range(n):
        path = [s]; onpath = {s}
        stack = [iter(sorted(w for w in nb[s] if w > s))]
        while stack:
            nxt = next(stack[-1], None)
            if nxt is None:
                stack.pop(); onpath.discard(path.pop()); continue
            if nxt in onpath:
                continue
            path.append(nxt); onpath.add(nxt)
            k = len(path)
            if k >= 3 and s in nb[nxt] and path[1] < nxt:   # closes a cycle, count each once
                vs = path
                induced = sum(1 for i in range(k) for j in range(i + 1, k) if vs[j] in nb[vs[i]])
                chords = induced - k
                if chords >= k:
                    return list(vs), chords
            stack.append(iter(sorted(w for w in nb[nxt] if w > s and w not in onpath)))
    return None

def parse(line):
    head, _, body = line.partition(':')
    toks = dict(t.split('=') for t in head.split() if '=' in t)
    n = int(toks['n'])
    edges = [tuple(int(x) for x in p.split('-')) for p in body.split()]
    return toks.get('name', '?'), n, edges, toks.get('expect')

if __name__ == '__main__':
    ok = True
    for line in open(sys.argv[1]):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        name, n, edges, expect = parse(line)
        r = first_bad_cycle(n, edges)
        verdict = 'GOOD' if r is None else 'BAD'
        match = (expect is None) or (expect == verdict)
        ok = ok and match
        print(f"{name} n={n} e={len(edges)} {verdict} {'' if r is None else r} {'OK' if match else 'MISMATCH'}")
    print("V2_ALL_MATCH" if ok else "V2_FAILURE")
    sys.exit(0 if ok else 1)
