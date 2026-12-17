"""Finite checks for WINDINGS.md. The general arguments are in the note.

Every quantity is an exact integer or fraction. Run from the repository root:

    python3 research/three-difference-windings/check.py
"""
from fractions import Fraction as Q
from hashlib import sha256
import json


def require(test, *detail):
    if not test:
        raise ArithmeticError(repr(detail))


def digest(values):
    return sha256(json.dumps(values, sort_keys=True, default=str).encode()).hexdigest()


def rotation(k, s):
    """Haralambis value for {1,k,k+s} by brute force over rational times.

    By the three-difference theorem the optimum is attained at a time whose
    denominator is a pair sum, so it suffices to scan those denominators.
    """
    a = k + s
    best = Q(0)
    for n in (k + 1, a + 1, a + k):
        top = 0
        for j in range(n // 2 + 1):
            b, c = k * j % n, a * j % n
            top = max(top, min(j, b, n - b, c, n - c))
        best = max(best, Q(top, n))
    return best


def F(k, s, u, w):
    return max(Q(u, k + 1), Q(u + w, k + s + 1), Q(abs(s * u - k * w), 2 * k + s))


def sector(k, s, w):
    """Minimum of F_w over the two admissible neighbours of the centre."""
    j = (k - 1) * w // (s + 2)
    j -= (j - k + 1) % 2
    return min((F(k, s, u, w), u) for u in (j, j + 2) if u >= 0)


def loss(k, s):
    """E = 1-2mu with a minimizing (u,w), scanning w <= (s+2)e_{w0}."""
    w0 = s % 2
    best, u = sector(k, s, w0)
    win = w0
    for w in range(w0 + 2, int((s + 2) * best) + 1, 2):
        e, v = sector(k, s, w)
        if e < best:
            best, u, win = e, v, w
    x = max(Q(0), (u - best) / k, (u + win - best) / (k + s))
    require(x <= best and abs(x * k - u) <= best and abs(x * (k + s) - u - win) <= best,
            'rotation witness', k, s)
    return best, u, win


def last(s):
    if s % 2 == 0:
        m = s // 2
        return max(0, m * (m - m % 2) - 2)
    if s <= 5:
        return 0
    a, r = divmod(s, 6)
    return s * (a - 1) + 2 if r == 1 else s * a - 2


def words(n, forbidden):
    states = [0]
    for i in range(n):
        mask = sum(1 << (i - d) for d in forbidden if d <= i)
        states += [x | (1 << i) for x in states if x & mask == 0]
    return states


def graph_bound(forbidden, bound):
    """Independent upper bound and attainment for the density of a set avoiding
    `forbidden`, on the de Bruijn graph of admissible windows.

    A feasible potential rules out every cycle of positive cost, so the density
    is at most `bound`. A cycle of tight edges gives a periodic set attaining it.
    """
    n = max(forbidden)
    nodes = words(n, forbidden)
    mask = (1 << n) - 1
    stop = sum(1 << (d - 1) for d in forbidden)
    edges = [(x, (2 * x + b) & mask, b * bound.denominator - bound.numerator)
             for x in nodes for b in range(1 if x & stop else 2)]
    h = dict.fromkeys(nodes, 0)
    for _ in nodes:
        old = h.copy()
        for x, y, cost in edges:
            h[y] = max(h[y], h[x] + cost)
        if h == old:
            break
    require(all(h[y] >= h[x] + c for x, y, c in edges), 'positive cycle', forbidden, bound)
    live = set(nodes)
    while live:
        new = {x for x, y, c in edges if y in live and h[y] == h[x] + c}
        if new == live:
            break
        live = new
    require(live, 'unattained', forbidden, bound)
    return len(nodes)


def formula_against_rotation():
    cases, graphs, states, table = [], 0, 0, {}
    for s in range(1, 41):
        exceptions = []
        for k in range(1, max(126, last(s) + 6)):
            e, u, w = loss(k, s)
            require((1 - e) / 2 == rotation(k, s), 'winding formula', k, s)
            if w != s % 2:
                exceptions.append(k)
            if k + s <= 12:
                states += graph_bound({1, k, k + s}, (1 - e) / 2)
                graphs += 1
            cases.append([k, s, str(e), u, w])
        require(max(exceptions, default=0) == last(s), 'last exception', s)
        if s % 2 == 0:
            m = s // 2
            listed = sorted(2 * m * j + r for j in range(m // 2) for r in range(2, 2 * m, 2))
            require(exceptions == listed and len(listed) == (m - 1) * (m // 2),
                    'even exceptions', s)
        table[s] = [len(exceptions), last(s)]
    return dict(pairs=len(cases), tuples_sha256=digest(cases), graph_certificates=graphs,
                graph_states=states, exceptions_and_last=table)


def odd_cutoff():
    # Exact margins at k = K(s) for every odd s from 7 to 1001.
    for s in range(7, 1002, 2):
        k = last(s)
        a, r = divmod(s, 6)
        v = 3 * a - 2 if r == 1 else 3 * a - 1
        b = a - 2
        expected = {1: (4, 12 * b + 18, -6 * b - 7), 3: (12 * b + 22, 4, 6 * b + 9),
                    5: (12 * b * b + 70 * b + 90, 12 * b * b + 70 * b + 102, 6 * b + 11)}
        require(((s - 2) * (k + 1) - v * (2 * k + s), (s - 2) * (k + s + 1) - (v + 3) * (2 * k + s),
                 3 * k - s * v) == expected[r], 'margins', s)
        require(min(expected[r][:2]) > 0 and abs(expected[r][2]) == abs(s - 6), 'signs', s)
    onsets = 0
    for s in range(4, 1002):
        k = last(s)
        if k:
            require(sector(k, s, s % 2 + 2)[0] < sector(k, s, s % 2)[0], 'exception at K(s)', s)
            for j in (k + 1, k + 2, k + s, s * s, s * s + 1):
                require(loss(j, s)[2] == s % 2, 'no later exception', j, s)
                onsets += 1
    small = {1: [], 3: [], 5: [], 7: [2], 9: [2, 4, 7], 11: [2, 4, 7, 9]}
    for s, bad in small.items():
        require([k for k in range(1, s * s + 2) if loss(k, s)[2] != 1] == bad, 'small gap', s)
    return dict(margins_through=1001, later_samples=onsets, small_odd={s: v for s, v in small.items()})


def gap_seven():
    for k in range(14, 2000, 9):
        e = loss(k, 7)[0]
        u = (k + 13) // 9
        require(max(Q(u, k + 1), Q(u + 1, k + 8)) == e and Q(abs(7 * u - k), 2 * k + 7) <= e
                and Q(2 * k + 35, 9 * (2 * k + 7)) == Q(abs(7 * (u - 2) - k), 2 * k + 7) >= e,
                'active terms', k)
        require((1 - e) / 2 == min(Q(4 * k - 2, 9 * (k + 1)), Q(4 * k + 25, 9 * (k + 8))),
                'residue five', k)
    require(rotation(50, 7) == Q(25, 58) and rotation(2, 7) == Q(3, 10), 'gap seven values')
    require((1 - sector(2, 7, 1)[0]) / 2 == Q(3, 11), 'restricted winding')
    return {k: str(rotation(k, 7)) for k in (2, 14, 23, 32, 41, 50, 59)}


def late_minimiser():
    out = {}
    for q in range(5, 14, 2):
        k = 4 * q + 1
        s = q * k + 2
        E = Q(k - 4, 2 * k + s)
        e, u, w = loss(k, s)
        require((e, u, w) == (E, 2, 2 * q + 1), 'late minimiser', q)
        require((1 - E) / 2 == rotation(k, s), 'late value', q)
        # Uniqueness over every admissible pair with w <= (s+2)E.
        hits = [(v, x) for x in range(1, int((s + 2) * E) + 1, 2)
                for v in range(0, k + 2, 2) if F(k, s, v, x) <= E]
        require(hits == [(2, 2 * q + 1)], 'unique pair', q, hits)
        require((k - 4) * (k + 1) - 2 * (2 * k + s) == 8 * q * q - 22 * q - 14 and
                (k - 4) * (k + s + 1) - (2 * q + 3) * (2 * k + s) == 8 * q ** 3 - 22 * q * q - 34 * q - 24,
                'margins', q)
        out[q] = [k, s, str(E)]
    return out


def main():
    record = dict(formula=formula_against_rotation(), odd=odd_cutoff(), gap_seven=gap_seven(),
                  late=late_minimiser())
    raw = json.dumps(record, sort_keys=True, default=str).encode()
    print('windings: E formula equals the rotation value for 1<=s<=40 and every k below '
          'max(126,K(s)+6);', record['formula']['pairs'], 'pairs,',
          record['formula']['graph_certificates'], 'graph certificates')
    print('windings: K(s) margins and later samples through s=1001; unique late minimiser for q=5..13')
    print('PASS', sha256(raw).hexdigest())


if __name__ == '__main__':
    main()
