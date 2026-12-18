"""One-sided exact regular-core extension search; see REPORT.md for lifting direction."""

import json
from itertools import count
from math import isqrt


def isprime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def case(m, k, target=None):
    if not k < m <= 2 * k + 1:
        raise ValueError("need a core strictly larger than the distance budget")
    target = 2 * k + 2 if target is None else target
    p = next(v for j in count(1) if (v := 2*m*j + 1) > 1024 and isprime(v))
    w = next(v for g in range(2, p) if (v := pow(g, (p-1)//(2*m), p)) != 1
             and all(pow(v, j, p) != 1 for j in range(1, 2*m)))
    tr = [(pow(w, i, p) + pow(w, -i, p)) % p for i in range(2*m)]
    sq = {y*y % p: y for y in range(p)}
    d = next(x for x in count(2) if x not in sq)
    half = pow(2, -1, p)

    # a+p*b denotes a+b*sqrt(d); only multiplication mixes the two digits.
    def pack(a, b):
        return a % p + p * (b % p)

    def mul(x, y):
        a, b, c, e = x % p, x // p, y % p, y // p
        return pack(a*c + d*b*e, a*e + b*c)

    def dist(x2, y2, xy, h):
        return pack(x2 % p + y2 % p - h*(xy % p),
                    x2 // p + y2 // p - h*(xy // p))

    even = m % 2 == 0
    b = int(even)
    core = frozenset((2 - tr[2*j]) % p for j in range(1, m//2 + 1))
    coeffs = set(tr[(2*j-b) % (2*m)] for j in range(m))
    rs = set()
    for u in coeffs:
        for v in core:
            delta = (u*u - 4*(1-v)) % p
            if delta in sq:
                t = sq[delta]
                rs.update((half*(u+s*t) % p for s in (-1, 1)))
            else:
                t = sq[delta*pow(d, -1, p) % p]
                rs.update(pack(half*u, half*s*t) for s in (-1, 1))
    rs.discard(0)
    if not even:
        rs.discard(1)

    labels = {}
    squares = {}
    for r in sorted(rs):
        rr = mul(r, r)
        label = core | {dist(rr, 1, r, u) for u in coeffs}
        if len(label) <= k:
            labels[r] = label
            squares[r] = rr

    lines = m//2 if even else m
    cap = 2 if even else 1
    want = target - m
    # A centre in odd order consumes the other slot on every vertex axis.
    if want <= 0 or (not even and want == 1 and len(core | {1}) <= k):
        return True, len(labels)

    def extend(chosen, available, palette, counts):
        if len(chosen) >= want:
            return True
        if len(available) < want-len(chosen):
            return False
        for pos, (i, r) in enumerate(available):
            if len(available)-pos < want-len(chosen):
                break
            joined = palette | labels[r]
            if len(joined) > k:
                continue
            for j, s in chosen:
                joined = joined | {dist(squares[r], squares[s], mul(r, s), tr[2*(i-j)])}
                if len(joined) > k:
                    break
            else:
                counts[i] += 1
                later = [(j, s) for j, s in available[pos+1:] if counts[j] < cap
                         and len(joined | labels[s]) <= k]
                if extend(chosen + [(i, r)], later, joined, counts):
                    return True
                counts[i] -= 1
        return False

    # Duplicate slots are distinct even when their reductions coincide.
    slots = [(j, r) for j in range(lines) for r in labels for _ in range(cap)]
    for r, lab in labels.items():
        counts = [0]*lines
        counts[0] = 1
        eligible = [(j, s) for j, s in slots if counts[j] < cap and
                    len(lab | labels[s] |
                        {dist(squares[r], squares[s], mul(r, s), tr[2*j])}) <= k]
        if extend([(0, r)], eligible, lab, counts):
            return True, len(labels)
    return False, len(labels)


def main():
    result = []
    for k in range(7, 17):
        for m in range(k+1, 2*k+2):
            survives, size = case(m, k)
            result.append(dict(k=k, m=m, axial_residues=size, survives=survives))
    print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
