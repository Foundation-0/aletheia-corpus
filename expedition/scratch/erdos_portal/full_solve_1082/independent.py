"""Independent residue-plane exclusion: bound occupied slots around one or two anchors."""

import json
from itertools import count
from math import isqrt


def screen(n, budget, target=None):
    if not budget < n <= 2*budget+1:
        raise ValueError("unsupported regular core")
    need = (2*budget+2 if target is None else target) - n
    q = next(h for h in count(1+2*n, 2*n)
             if h > 4000 and not any(h % a == 0 for a in range(2, isqrt(h)+1)))
    w = next(x for x in range(2, q) if pow(x, 2*n, q) == 1
             and all(pow(x, f, q) != 1 for f in range(1, n+1) if 2*n % f == 0))
    coeff = next(z for z in range(2, q) if pow(z, (q-1)//2, q) == q-1)

    def product(x, y):
        a, b = x
        c, d = y
        return ((a*c+coeff*b*d) % q, (a*d+b*c) % q)

    def site(a, b, j):
        return tuple((a*s % q, b*s % q) for s in (pow(w, j, q), pow(w, -j, q)))

    def normdiff(x, y):
        return product((x[0][0]-y[0][0], x[0][1]-y[0][1]),
                       (x[1][0]-y[1][0], x[1][1]-y[1][1]))

    base = [site(1, 0, 2*i) for i in range(n)]
    D = {normdiff(base[0], v) for v in base[1:]}
    if need <= 0 or (n % 2 and need == 1 and len(D | {(1, 0)}) <= budget):
        return True
    offset = 1 - n % 2
    # For a nonreal candidate a+b*t the imaginary part of one squared
    # distance vanishes, hence 2a is the trace of an angular difference.
    traces = {(pow(w, j, q)+pow(w, -j, q)) % q
              for j in range(offset, 2*n+offset, 2)}
    chord = {a for a, _ in D}
    radii = [(a, 0) for a in range(1, q) if (a != 1 or offset)]
    for h in traces:
        a = (h * ((q+1)//2)) % q
        radii.extend((a, b) for b in range(1, q)
                     if (1-a*a+coeff*b*b) % q in chord)
    groups = {}
    for a, b in radii:
        if b == 0 and not any((a*a-h*a+1) % q in chord for h in traces):
            continue
        x = site(a, b, offset)
        G = D.union(normdiff(x, v) for v in base)
        if len(G) <= budget:
            groups[a, b] = G

    # Each bucket is one radial line. Two *real* points may reduce to
    # the same site: a reusable candidate and a slot count, not deduplication.
    limit = 1+offset
    buckets = [[(site(*r, offset+2*j), g) for r, g in groups.items()]
               for j in range(n//limit)]

    def compatible(anchor, palette, x, g):
        return palette | g | {normdiff(anchor, x)}

    def fill(left, rooms, domains):
        if left <= 0:
            return True
        live = [j for j, (s, row) in enumerate(zip(rooms, domains)) if s and row]
        if sum(rooms[j] for j in live) < left:
            return False
        pivot = min(live, key=lambda j: len(domains[j]))
        reduced = rooms[:]
        reduced[pivot] = 0
        if fill(left, reduced, domains):
            return True
        reduced[pivot] = rooms[pivot]-1
        for a, A in domains[pivot]:
            remaining = [[(z, C) for z, G in row
                          if len(C := compatible(a, A, z, G)) <= budget]
                         if reduced[j] else [] for j, row in enumerate(domains)]
            if fill(left-1, reduced, remaining):
                return True
        return False

    for x, g in buckets[0]:
        if need == 1:
            return True
        single = [[(y, H) for y, f in bucket
                   if len(H := compatible(x, g, y, f)) <= budget] for bucket in buckets]
        room = [limit - int(i == 0) for i in range(len(buckets))]
        if 1 + sum(s for s, bucket in zip(room, single) if bucket) < need:
            continue
        for j, bucket in enumerate(single):
            if not room[j]:
                continue
            for y, H in bucket:
                rooms = room[:]
                rooms[j] -= 1
                domains = [[(z, C) for z, J in others
                            if len(C := compatible(y, H, z, J)) <= budget]
                           if rooms[h] else [] for h, others in enumerate(single)]
                if fill(need-2, rooms, domains):
                    return True  # Inconclusive, not a real configuration.
    return False


if __name__ == "__main__":
    print(json.dumps([[k, m, screen(m, k)] for k in range(7, 17)
                      for m in range(k+1, 2*k+2)], separators=(",", ":")))
