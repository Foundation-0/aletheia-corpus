#!/usr/bin/env python3
"""Exact Taletskii bounds on degree 4/5/6 cores without 5--6 edges.

The degree-six local bound is universal. See PROOF.md for the reduction,
the scope of the integrated estimate and two distinct mixed-graph checks.
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, lcm, prod
from pathlib import Path
import json


LIMIT = Q(17319194, 10**8)
LOG_LOWER = sum(Q(1, 2 * (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(8))
SIX_INDIRECT = 6  # thousandths per low--low--six path
SIX_TOLL = Q(11, 1000)  # per low--six edge, after integration


def check(truth, why):
    if not truth:
        raise RuntimeError(why)


def adjacency(n, edges):
    a = [0] * n
    for u, v in edges:
        check(0 <= u < n and 0 <= v < n and u != v and not (a[u] >> v & 1), "bad edge")
        a[u] |= 1 << v
        a[v] |= 1 << u
    return tuple(a)


def graphs(n):
    edges = list(combinations(range(n), 2))
    seen = set()
    for mask in range(1 << len(edges)):
        if mask in seen:
            continue
        a = adjacency(n, (e for i, e in enumerate(edges) if mask >> i & 1))
        for p in permutations(range(n)):
            seen.add(sum(1 << j for j, (u, v) in enumerate(edges) if a[p[u]] >> p[v] & 1))
        yield a


def parts(indices):
    if not indices:
        yield ()
        return
    x = 1 << indices[0]
    for tail in parts(indices[1:]):
        yield (x,) + tail
        for i, y in enumerate(tail):
            yield tail[:i] + (x | y,) + tail[i + 1 :]


def exterior(a, vertices):
    for st in product(*[(0,) if a[i].bit_count() == 5 else (0, 1, 2) for i in vertices]):
        ext = [0] * len(a)
        for i, v in zip(vertices, st):
            ext[i] = v
        for partition in parts([i for i in vertices if ext[i] == 1]):
            group = [next((m for m in partition if m >> i & 1), 0) for i in range(len(a))]
            yield ext, group


def samples(a, ext, group, banned):
    """Local weights and full states conditional on the outside sample."""
    for mask in range(1 << len(a)):
        if mask & banned:
            continue
        used = [i for i in range(len(a)) if mask >> i & 1]
        if any((mask & group[i]).bit_count() > 1 for i in used):
            continue
        degree = [(b & mask).bit_count() + x for b, x in zip(a, ext)]
        if any(degree[i] > 1 for i in used):
            continue
        power = sum(degree[i] + ext[i] for i in used) // 2
        states = []
        for i, b in enumerate(a):
            if mask >> i & 1:
                state = degree[i]
            elif degree[i] == 0:
                state = 2
            elif degree[i] > 1:
                state = 4
            elif b & mask:
                state = 3 + degree[(b & mask).bit_length() - 1]
            else:
                state = 3 + int(bool(group[i] & mask))
            states.append(state)
        yield power, states


def put(row, name, power, value):
    check(0 <= power <= 5, "unexpected degree or inexact division by mu")
    row[name, power] += value


def edge(row, label, d, s, t):
    i = {(0, 4): 0, (1, 4): 1, (2, 3): 2}.get((min(s, t), max(s, t)))
    if i is not None:
        put(row, "E" + label + str(i), d - int(i == 1), 1 if s < t else -1)


def local(a, ext, group, banned, roots, cuts, category):
    row = defaultdict(int)
    for d, st in samples(a, ext, group, banned):
        put(row, category, d, 2 * len(roots))
        matched = sum(st[i] == 1 for i in roots)
        if matched:
            put(row, "target", d - 1, -matched)
        for i, j, label in cuts:
            edge(row, label, d, st[i], st[j])
    return row


def normal():
    for n in range(6):
        for h in graphs(n):
            if any(all(h[i] >> j & 1 for i, j in combinations(c, 2)) for c in combinations(range(n), 4)):
                continue
            a = tuple(b | 1 << n for b in h) + ((1 << n) - 1,)
            cat = "Uo%d_%d" % (n, sum(x.bit_count() for x in h) // 2)
            labels = []
            for b in h:
                t = b.bit_count()
                links = sum((v & b).bit_count() for i, v in enumerate(h) if b >> i & 1) // 2
                labels.append("%d%d" % (t, links))
            for ext, group in exterior(a, range(n)):
                q = ext[:n].count(0)
                for blocked in range(1 + int(n < 5)):
                    ext[n] = 2 * blocked
                    cuts = [(n, i, label) for i, label in enumerate(labels) if label[0] != "4"]
                    row = local(a, ext, group, blocked << n, [n], cuts, cat)
                    if n < 5:
                        for j in range(n + 1):
                            put(
                                row,
                                "P" + cat + str(j),
                                0,
                                (5 - n if not blocked else -8) * 2 ** min(j, q),
                            )
                    if cat == "Uo3_3":
                        put(row, "q" + str(q) + str(blocked), 0, 1)
                    yield row
                    # Optional marked triangle: x is adjacent to three vertices of a K5.
                    for tri in combinations(range(n if n > 3 else 0), 3):
                        bits = sum(1 << i for i in tri)
                        if not all(h[i] == bits ^ (1 << i) for i in tri):
                            continue
                        if len({ext[i] for i in tri}) > 1 or (
                            ext[tri[0]] == 1 and any((group[i] & bits) != bits for i in tri)
                        ):
                            continue
                        marked = row.copy()
                        for (name, d), v in row.items():
                            if name.startswith("E21"):
                                put(marked, "EM" + name[-1], d, v)
                            if name == cat:
                                put(marked, "M", d, 3 * v)
                        yield marked


def fans():
    a = adjacency(6, list(combinations(range(5), 2)) + [(i, 5) for i in range(3)])
    for mask in range(8):
        ext = [0] * 3 + [2 * (mask >> i & 1) for i in range(3)]
        yield local(a, ext, [0] * 6, 0, range(6), [], "Ux")


def diamonds():
    # K6 minus one edge. Outside low endpoints are fixed, high endpoints resampled.
    core = list(combinations(range(6), 2))[1:]
    for count in range(3):
        for shared in range(1 + int(count == 2)):
            m = 6 + count - shared
            for joined in range(1 + int(m == 8)):
                edges = core + [(i, 6 + i - shared * i) for i in range(count)]
                a = adjacency(m, edges + [(6, 7)] * joined)
                cuts = [(u, v, "00") for u, v in edges if v >= 6]
                for ext, group in exterior(a, range(6, m)):
                    for low in product((0, 2), repeat=2 - count):
                        ext[count:2] = low
                        yield local(a, ext, group, 0, range(6), cuts, "Ud" + str(count))


def share(h, l, f, b, state):
    return "R%d%d%d%d%s" % (h, l, f, b, state)


def cliques():
    for h in range(6):
        k = 5 - h
        for l in range(k + 1):
            for f in range(h + 1):
                for b in range(h + 1 - f):
                    a = l + f
                    c = comb(a, 2)
                    row = defaultdict(int)
                    put(row, "Uc" + str(h), 0, 10 * (1 + a))
                    put(row, "Uc" + str(h), 1, 10 * (c + b))
                    put(row, "target", 0, -2 * c - b)
                    for state, mult in zip("fbu", (f, b, h - f - b)):
                        if mult:
                            put(row, share(h, l, f, b, state), 0, -mult)
                    if k:
                        put(
                            row,
                            "loss" + str(h),
                            0,
                            2 * (654 * l + 1000 * l * (a - 1) - 852 * (k * a - l)),
                        )
                        put(row, "base" + str(h), 0, -2 * k)
                        for j in range(h + 1):
                            put(row, "Pl%d%d" % (h, j), 0, (9 * l - 8 * k) * comb(f, j))
                    yield row


def port_values(t, l, f, b, e, j):
    """x covers last t+1 slots. State e=1 means x can match an exterior singleton.
    Exactly j other ports lead to that singleton. Other unavailable slots need no labels.
    """
    for use in range(1 + int(e != 2)):
        types = [0] * (l + f) + [1] * (b - use * j) + [2] * (4 - t - l - f - b + use * j)
        types += [0 if not use else 1 + e] * (1 + t)
        for mask in range(32):
            r = mask.bit_count()
            nx = (mask >> (4 - t)).bit_count()
            if r > 2 or (use and nx + e > 1):
                continue
            if any(mask >> i & 1 and types[i] + r > 2 for i in range(5)):
                continue
            solo = r == 1 and types[mask.bit_length() - 1] == 0
            d = use * e + int(r == 2 or (r == 1 and not solo))
            if mask >> 4:
                sv = int(r == 2 or use)
            elif r + use == 0:
                sv = 2
            elif r + use == 1 and (solo or (use and e == 0)):
                sv = 3
            else:
                sv = 4
            if use:
                sx = int(nx + e > 0)
            elif nx + e == 0:
                sx = 2
            elif (nx == 1 and not e and solo) or (
                e == 1 and not nx and not ((mask >> (l + f + b - j)) & ((1 << j) - 1))
            ):
                sx = 3
            else:
                sx = 4
            yield d, sv, sx


def ports():
    for h in range(1, 6):
        for t in range(min(h, 3)):
            for l in range(6 - h):
                for f in range(h - t):
                    for b in range(h - t - f):
                        for e in range(3):
                            for j in range(1 + (b if e == 1 else 0)):
                                row = defaultdict(int)
                                for d, sv, sx in port_values(t, l, f, b, e, j):
                                    edge(row, ("00", "10", "21")[t], d, sv, sx)
                                    if h == 3 and t == 2:
                                        edge(row, "M", d, sv, sx)
                                        put(row, "M", d, -2)
                                put(row, share(h, l, f + t + 1, b, "f"), 0, 1)
                                if e != 2:
                                    put(row, share(h, l, f, b - j + (1 - e) * (t + 1), "bu"[e]), e, 1)
                                # Weighted insertion at x after deleting the whole clique.
                                for i in range(6 - h):
                                    for m in range(h - t):
                                        name = "Pa%d%d%d" % (h, i, m)
                                        w = comb(l, i) * comb(f, m)
                                        if w:
                                            put(row, name, 0, w)
                                            if e != 2:
                                                put(row, name, e, -w * (1 << (4 - t)))
                                yield row


def raw_rows():
    for generator, expected in ((normal, 5606), (diamonds, 20), (fans, 5), (cliques, 126), (ports, 443)):
        types = {tuple(sorted((name, d, v) for (name, d), v in row.items() if v)) for row in generator()}
        check(len(types) == expected, "row coverage " + generator.__name__)
        yield from sorted(types)


@cache
def clique_ratio(mu, g, deleted):
    """Upper bound for restoring g clique vertices incident with a vacant low vertex."""
    if g == 0:
        return Q(1)
    best = Q(0)
    for a in range(1, g + 1):
        for p in range(deleted + 1):
            m = 5 - a - p
            r = 1 + (a + mu * (comb(a, 2) + Q(a * m, 2))) / (1 + Q(m, 2) + mu * Q(comb(m, 2), 4))
            best = max(best, r * clique_ratio(mu, g - a, deleted - p))
    return best


@cache
def low_product(L, pair):
    factors = []
    for t, e, m in L:
        a = max(0, 3 - t - pair)
        # Of the surviving neighbors take the largest vacancy bounds first.
        six = min(m, a)
        five = min(e, a - six)
        factors.append(1 + Q(32, 33) ** six * Q(16, 17) ** five * Q(8, 9) ** (a - six - five))
    # When two are adjacent, delete any third one first, then use at most three choices.
    return max(prod(factors), 3 * max(factors) if len(L) == 3 else 3 if len(L) == 2 else 0)


@cache
def vacancy(mu, g, b, L, kind):
    v = 2**b * clique_ratio(mu, g, int(kind == 2)) * low_product(L, int(kind > 0))
    return v / (1 + v)


def low_worst(mu, price, indirect):
    # Units are thousandths. m=0 throughout L gives the original {4,5} case.
    beta = 852
    ans = [0] * 5
    types = [(t, e, m) for t in range(4) for e in range(4 - t) for m in range(4 - t - e)]
    for s in range(1, 5):
        for g in range(5 - s):
            k = s + g
            for b in range(5 - k):
                for L in combinations_with_replacement(types, 4 - k - b):
                    t_sum = sum(t for t, e, m in L)
                    if t_sum + s > 5:
                        continue
                    x = (
                        b * (price - (3 - k) * indirect)
                        + sum(e * indirect + m * SIX_INDIRECT for t, e, m in L)
                    ) / k
                    check(0 <= x and s * x <= 654, "charge range")

                    def add(kind, neighbors):
                        z = 1000 * vacancy(mu, g, b, neighbors, kind) - beta - x
                        return max(z, z / 2)

                    v = (654 + (s - 1) * (1000 - beta) - s * x) * vacancy(mu, g, b, L, 0) - x
                    v += sum(t * add(1, L[:i] + L[i + 1 :]) for i, (t, e, m) in enumerate(L) if t)
                    for h in range(6 - s - t_sum):
                        z = v + (5 - s - h - t_sum) * add(1, L) + h * add(2, L)
                        ans[h] = max(ans[h], z)
    return tuple(ans)


def deletion_factor(mu, i):
    return max(Q(9, 5), 1 + mu + (1 - mu) * Q(16, 17) ** (3 - i), 1 + Q(16, 17) ** (2 - i))


@cache
def boost(mu, k):
    # In the modified star the three artificial neighbors have activity 4/5.
    z = clique_ratio(mu, k, 0)
    for i in range(3 - k):
        z *= deletion_factor(mu, i)
    return 1 / z


def boost_loss(mu):
    """Loss per incidence of a sixth-degree neighbor in a Q insertion."""
    direct_loss = via_loss = Q(0)
    for k in range(3):
        for j in range(3 - k):
            old = deletion_factor(mu, j)
            direct = 1 + mu + (1 - mu) * Q(32, 33) ** (4 - j)
            direct_loss = max(direct_loss, boost(mu, k) * (1 - old / direct))
            for a in range(1, 3 - j):
                via_low = 1 + Q(16, 17) ** (2 - j - a) * Q(32, 33) ** a
                via_loss = max(via_loss, boost(mu, k) * (1 - old / via_low) / a)
    check(max(direct_loss, via_loss) <= Q(1, 200), "boost loss")
    return direct_loss, via_loss


@cache
def bin_data(i, bins):
    mu = Q(i + 1, bins)
    price = Q(16 if 4 * mu <= 2 else 18 if 4 * mu <= 3 else 20)
    indirect = Q(5, 2)
    worst = low_worst(mu, price, indirect)
    dvals = tuple(-(-z.numerator * 10 // z.denominator) for z in worst)
    check(all(z <= Q(d, 10) for z, d in zip(worst, dvals)), "low rounding")
    return mu, price, indirect, dvals


def labels(raw):
    return sorted({name for row in raw for name, d, v in row if name[0] == "U"})


def auxiliary_checks():
    """Small scalar inequalities used to pass from graphs to local rows."""
    # With the low neighbor deleted, insertion of a clique vertex has
    # odds >= 1/8. In a triangle of Q neighbors allow one more factor 2.
    for size, factor in ((4, 1), (3, 2)):
        for free in range(size + 1):
            for mu in (0, 1):
                z = 1 + free + mu * (comb(free, 2) + size - free)
                check(factor * z <= 8 * (1 + mu * free), "clique insertion")
    for q in range(4):
        check(Q(9, 5) ** q / (2 + q) <= Q(9, 5) ** 3 / 5, "unblocked Q normalization")
    # The exceptional overlap of a restored clique and a Q triangle.
    for mu in (0, 1):
        check(1 + Q(1 + mu, 1) / Q(9, 5) ** 3 <= clique_ratio(Q(mu), 1, 0), "triangle overlap")
    for i in range(16):
        _, price, indirect, _ = bin_data(i, 16)
        for k in range(4):
            direct = price - (3 - k) * indirect if k else 0
            check(direct + (3 - k) * indirect <= price, "ordinary charge")
            check(direct + (3 - k) * SIX_INDIRECT <= price + 3 * (SIX_INDIRECT - indirect), "six charge")


def full_rows(raw, settings):
    mu, price, indirect, ds = settings
    for row in raw:
        special = next((s for s, d, v in row if s[0] == "q"), None)
        if special:
            q, blocked = map(int, special[1:])
            for k, l in combinations_with_replacement(range(4), 2):
                cat = "Uq%d%d" % (k, l)
                tmp = []
                for s, d, v in row:
                    if s[0] == "q":
                        # Two distinct blockers and their joint occurrence, or adjacent blockers.
                        total = boost(mu, k) + boost(mu, l) + max(boost(mu, k), boost(mu, l)) / 8
                        total = min(total, Q(1, 2))
                        z = Q(9, 5) ** q * (-1 if blocked else total)
                        tmp.append(("P" + cat, d, z))
                    else:
                        tmp.append((s.replace("Uo3_3", cat), d, v))
                yield tuple(tmp)
        else:
            tmp = []
            for s, d, v in row:
                if s.startswith("loss"):
                    tmp.append(("W" + s[-1], d, Q(v, 1000)))
                elif s.startswith("base"):
                    tmp.append(("W" + s[-1], d, Q(v * ds[int(s[-1])], 10000)))
                else:
                    tmp.append((s, d, v))
            yield tuple(tmp)


def charges(cat, settings):
    mu, price, indirect, ds = settings
    if cat == "Ux":
        return 2 * price
    if cat.startswith("Uq"):
        return sum(price - (3 - int(k)) * indirect for k in cat[2:] if k != "0")
    if cat.startswith("Uo"):
        return (5 - int(cat[2])) * price
    return 0


def seam_checks(totals):
    """Root in a high K5 with one low exit w. Count all possible ties to w."""
    bounds = {}
    for size in range(1, 5):
        # The root has four mutually adjacent high neighbors and w.
        ne = comb(4, 2) + size - 1
        groups = ["Uc" + str(h) for h in range(6 - size)]
        if size <= 2:
            groups += ["Ux"]
        if size == 1:
            groups += ["Ud0", "Ud1"]
        check(all(c in totals and totals[c] < LIMIT for c in groups), "clique bound")
        bounds[ne] = str(max(totals[c] for c in groups))
    check(set(bounds) == {6, 7, 8, 9}, "low exit coverage")
    return bounds


def check_certificate(raw, cert):
    check(type(cert) is dict and set(cert) == {"scale", "names", "weights"}, "certificate keys")
    den, names, weights = (cert[k] for k in ("scale", "names", "weights"))
    check(type(den) is int and den > 0, "denominator")
    check(type(weights) is list and 0 < len(weights) <= 128, "interval count")
    intervals = len(weights)
    check(len(raw) == 6200, "raw enumeration")
    totals = defaultdict(Q)
    six_fee = Q(0)
    minimum = None
    count = 0
    for i, w in enumerate(weights):
        setting = bin_data(i, intervals)
        rows = list(full_rows(raw, setting))
        check(len(rows) == 6380, "local types")
        needed = sorted({s for row in rows for s, d, x in row if s != "target"})
        check(needed == names, "column mismatch")
        check(type(w) is list and len(w) == 2, "endpoints")
        for side in w:
            check(
                type(side) is list and len(side) == len(names) and all(type(x) is int for x in side),
                "integer vector",
            )
            check(all(x >= 0 for s, x in zip(names, side) if s[0] in "PW"), "multiplier sign")
        left, right = (dict(zip(names + ["target"], side + [den])) for side in w)
        height = max(left["W" + str(h)] + right["W" + str(h)] for h in range(5))
        # A low--six edge can pay directly and for at most 3-k other lows.
        _, price, indirect, _ = setting
        edge_price = price + 3 * (SIX_INDIRECT - indirect)
        w_fee = Q(edge_price * height, 1000) / (1 + Q(5 * i, 7 * intervals))
        # At most three direct and nine indirect appearances in Q stars.
        q_height = max(left[s] + right[s] for s in names if s.startswith("PUq") and len(s) == 5)
        direct, via = boost_loss(setting[0])
        q_fee = q_height * (3 * direct + 9 * via) * Q(9, 8) * Q(9, 5) ** 3 / 10
        six_fee += (w_fee + q_fee) / (2 * den * intervals)
        for cat in labels(rows):
            fee = Q(charges(cat, setting) * height, 1000) / (1 + Q(5 * i, 7 * intervals))
            totals[cat] += (left[cat] + right[cat] + fee) / Q(2 * den * intervals)
        # 10*K^5 times the m-th Bernstein coefficient of mu^d in degree 5.
        B = [
            [
                sum(
                    (10 // comb(5, t)) * comb(m, t) * comb(d, t) * i ** (d - t) * intervals ** (5 - d)
                    for t in range(min(d, m) + 1)
                )
                for d in range(6)
            ]
            for m in range(6)
        ]
        for index, row in enumerate(rows):
            common = lcm(*(x.denominator for s, d, x in row if type(x) is Q))
            L = [0] * 6
            R = [0] * 6
            for name, d, x in row:
                coef = x * common if type(x) is int else x.numerator * (common // x.denominator)
                L[d] += left[name] * coef
                R[d] += right[name] * coef
            # Multiplication by the endpoint shape functions (1-t) and t.
            bern = [0] * 7
            for m, vec in enumerate(B):
                a, b, c, d, e, f = vec
                bern[m] += (6 - m) * (a * L[0] + b * L[1] + c * L[2] + d * L[3] + e * L[4] + f * L[5])
                bern[m + 1] += (m + 1) * (
                    a * R[0] + b * R[1] + c * R[2] + d * R[3] + e * R[4] + f * R[5]
                )
            lo = min(bern)
            check(lo >= 0, f"Bernstein interval {i}, row {index}, minimum {lo}")
            minimum = lo if minimum is None else min(minimum, lo)
            count += 7
    bound = max(totals.values())
    check(len(totals) == 42 and count == 6380 * 7 * intervals, "incomplete certificate")
    check(bound < LIMIT < Q(17328, 100000) < LOG_LOWER, "log integral " + str(bound))
    check(six_fee <= Q(10183, 10**6) < SIX_TOLL, "six fee")
    return dict(
        intervals=intervals,
        raw=len(raw),
        rows=len(rows),
        groups=len(totals),
        checks=count,
        minimum_scaled=minimum,
        maximum=str(bound),
        max_group=max(totals, key=totals.get),
        lower_series=str(LOG_LOWER),
        low_exits=seam_checks(totals),
        six_fee_ceil_millionths=-(-six_fee.numerator * 10**6 // six_fee.denominator),
    )


# Interval ceilings from core456_mixed_k5. Rebuild the polynomials independently.
V6_U = (
    18750,
    16407,
    15124,
    14495,
    14283,
    14417,
    14772,
    15741,
    16646,
    17470,
    18204,
    18842,
    19384,
    19830,
    20185,
    20455,
)


def sixth_rows():
    """Enumerate all colorings, without quotienting by color symmetries."""
    universal = set()
    separated = [set() for _ in range(7)]
    for k, orbits in enumerate((0, 1, 2, 4, 11, 34, 156)):
        if not k:
            continue
        neighborhoods = list(graphs(k))
        check(len(neighborhoods) == orbits, "six graph orbits")
        for a in neighborhoods:
            patterns = []
            for mask in range(1 << k):
                degs = [(a[j] & mask).bit_count() if mask >> j & 1 else 0 for j in range(k)]
                if max(degs) > 2:
                    continue
                one = sum(1 << j for j, d in enumerate(degs) if d)
                two = sum(1 << j for j, d in enumerate(degs) if d == 2)
                patterns.append((mask, mask.bit_count(), sum(degs) // 2, one, two))
            # 0: free six, 1: six with one occupied external neighbor, 2: free five.
            for colors in product(range(3), repeat=k):
                external = sum(1 << j for j, c in enumerate(colors) if c == 1)
                five = sum(1 << j for j, c in enumerate(colors) if c == 2)
                limited = external | five
                z = [0] * 7
                num = [0] * 7
                pairs = 0
                for mask, size, edges, one, two in patterns:
                    if two & limited:
                        continue
                    hits = (mask & external).bit_count()
                    if hits >= 2:
                        # Only nonadjacent pairs can contribute with the root in.
                        pairs += int(size == 2 and not edges)
                        continue
                    d = edges + hits
                    z[d] += 1
                    if size <= 2 and not two and not (one & limited):
                        z[d + size] += 1
                        if size:
                            num[d + size - 1] += size
                row = tuple(z), tuple(num)
                universal.add(row)
                if not five:
                    separated[k].add(row)
                if pairs:
                    z[2] += pairs
                    z[4] += pairs
                    num[3] += 2 * pairs
                    row = tuple(z), tuple(num)
                    universal.add(row)
                    if not five:
                        separated[k].add(row)
    check(len(universal) == 19169, "universal row coverage")
    return sorted(universal), separated


def sixth_bounds(rows, separated, ceilings=V6_U):
    """Bernstein test of 4 U Z - N. Also optimize ceilings by active count."""
    check(len(ceilings) == 16 and all(type(x) is int for x in ceilings), "six vector")
    check(len(rows) == 19169, "six enumeration")
    check([len(group) for group in separated] == [0, 2, 6, 20, 78, 368, 2390], "six subclasses")
    # A row can occur at several sizes. Use the least required number of neighbors.
    sizes = {r: k for k in range(6, 0, -1) for r in separated[k]}
    classified = [(z, n, sizes.get((z, n), 7)) for z, n in rows]
    check(sizes.keys() <= set(rows), "six inclusion")
    totals = [0] * 7
    minimum = None
    for i, u in enumerate(ceilings):
        needed = [0] * 8
        for m in range(7):
            B = [
                sum(
                    (60 // comb(6, t)) * comb(m, t) * comb(d, t) * i ** (d - t) * 16 ** (6 - d)
                    for t in range(min(m, d) + 1)
                )
                for d in range(7)
            ]
            a, b, c, d, e, f, g = B
            for z, n, k in classified:
                lhs = 4 * (a * z[0] + b * z[1] + c * z[2] + d * z[3] + e * z[4] + f * z[5] + g * z[6])
                rhs = 100000 * (
                    a * n[0] + b * n[1] + c * n[2] + d * n[3] + e * n[4] + f * n[5] + g * n[6]
                )
                slack = u * lhs - rhs
                check(lhs > 0 and slack >= 0, "six Bernstein")
                if minimum is None or slack < minimum:
                    minimum = slack
                if rhs > lhs * needed[k]:
                    needed[k] = -(-rhs // lhs)
        for k in range(7):
            totals[k] += max(needed[: k + 1])
    universal = Q(sum(ceilings), 1600000)
    check(universal == Q(55001, 320000) < LOG_LOWER, "six universal integral")
    separated_bounds = [Q(t, 1600000) for t in totals]
    charged = max(2 * q + (6 - k) * SIX_TOLL for k, q in enumerate(separated_bounds))
    check(charged < 2 * LIMIT, "six charged integral")
    return dict(
        rows=len(rows),
        checks=len(rows) * 16 * 7,
        minimum_scaled=minimum,
        universal=str(universal),
        separated=list(map(str, separated_bounds)),
        charged_per_unit=str(charged / 2),
    )


def port_oracle():
    """Independent realization on a clique, its guest and occupied external witnesses."""
    count = 0
    for h in range(1, 6):
        for t in range(min(h, 3)):
            for l in range(6 - h):
                for f in range(h - t):
                    for b in range(h - t - f):
                        for e in range(3):
                            for j in range(1 + (b if e == 1 else 0)):
                                # x is vertex 5. Occupied outside vertices start at 6.
                                edges = list(combinations(range(5), 2)) + [
                                    (5, i) for i in range(4 - t, 5)
                                ]
                                rest = 6
                                for i in range(l + f, 4 - t):
                                    if i < l + f + b - j:
                                        edges.append((i, rest))
                                        rest += 1
                                    elif i >= l + f + b:
                                        edges.extend(((i, rest), (i, rest + 1)))
                                        rest += 2
                                edges.extend((i, rest) for i in range(l + f + b - j, l + f + b))
                                edges.extend((5, rest + i) for i in range(e))
                                a = adjacency(rest + e, edges)
                                results = []
                                for mask in range(64):
                                    sample = mask | (((1 << len(a)) - 1) ^ 63)
                                    deg = [(v & sample).bit_count() for v in a]
                                    used = [i for i in range(len(a)) if sample >> i & 1]
                                    if any(deg[i] > 1 for i in used):
                                        continue

                                    def state(i):
                                        if sample >> i & 1:
                                            return deg[i]
                                        if deg[i] == 0:
                                            return 2
                                        if deg[i] == 1 and not deg[(sample & a[i]).bit_length() - 1]:
                                            return 3
                                        return 4

                                    results.append((sum(deg[i] for i in used) // 2, state(4), state(5)))
                                check(
                                    sorted(results) == sorted(port_values(t, l, f, b, e, j)),
                                    "port states",
                                )
                                count += 1
    check(count == 443, "port coverage")
    return count


def count_graph(a):
    """Exact counts by branching with monotone pruning, allowing degree six."""
    n = len(a)
    caps = [b.bit_count() - 4 for b in a]
    check(all(0 <= x <= 2 for x in caps), "degree range")
    reached = 1
    while True:
        old = reached
        for i in range(n):
            if reached >> i & 1:
                reached |= a[i]
        if old == reached:
            break
    check(reached == (1 << n) - 1, "disconnected test")

    def visit(i, used, full, independent):
        if i == n:
            return 1, int(independent)
        D, I = visit(i + 1, used, full, independent)
        nb = a[i] & used
        if nb & full or nb.bit_count() > caps[i]:
            return D, I
        include = used | 1 << i
        newfull = full | ((1 << i) if nb.bit_count() == caps[i] else 0)
        todo = nb
        while todo:
            bit = todo & -todo
            u = bit.bit_length() - 1
            if (a[u] & include).bit_count() == caps[u]:
                newfull |= bit
            todo ^= bit
        d, j = visit(i + 1, include, newfull, independent and not nb)
        return D + d, I + j

    return visit(0, 0, 0, True)


def brute(a):
    D = I = 0
    for mask in range(1 << len(a)):
        used = [b for i, b in enumerate(a) if mask >> i & 1]
        D += all((b & ~mask).bit_count() >= 4 for b in used)
        I += all(not b & mask for b in used)
    return D, I


def witness():
    """The vertex-count exponent fails, even though the surplus exponent holds."""
    edges = [
        (i + 7 * b, j + 7 * b)
        for b in range(2)
        for i, j in combinations(range(7), 2)
        if (i, j) != (0, 1) and (b or (i, j) != (0, 2))
    ] + [(1, 7)]
    a = adjacency(14, edges)
    check({b.bit_count() for b in a} == {4, 5, 6}, "witness degrees")
    D, I = brute(a)
    check((D, I) == count_graph(a) == (1732, 86) and D**4 > 2**14 * I**4, "mixed counterexample")
    surplus = sum(b.bit_count() - 4 for b in a)
    check(surplus == 24 and D**4 < 2**surplus * I**4, "normalization")
    return dict(n=len(a), surplus=surplus, D=D, I=I)


def interface():
    """Two K6's with their special vertices attached to the ends of K5-e."""
    edges = [(6 * b + i, 6 * b + j) for b in range(2) for i, j in combinations(range(6), 2)]
    edges += [(12 + i, 12 + j) for i, j in combinations(range(5), 2) if (i, j) != (0, 1)]
    a = adjacency(17, edges + [(5, 12), (11, 13)])
    D, I = count_graph(a)
    check((D, I) == brute(a) == (2896, 316) and D**4 < 2**14 * I**4, "interface graph")
    # For each possible state of the low endpoint enumerate (Z, matched v / mu).
    for size in (5, 6):
        choices = [mask for mask in range(1 << size) if mask.bit_count() <= 2]
        z0 = sum(m.bit_count() < 2 for m in choices)
        z1 = len(choices) - z0
        matched = sum(m.bit_count() == 2 and m & 1 for m in choices)
        # matched/(2Z) >= 1/(3+6mu) coefficient by coefficient.
        check(3 * matched >= 2 * z0 and 6 * matched >= 2 * z1, "five budget obstruction")
    check(3**2 > 2**3, "strict log obstruction")
    return dict(n=len(a), D=D, I=I)


def seam_examples():
    """Two K5s, s exits per block to a common low vertex, other exits matched."""
    counts = {}
    for s in range(1, 5):
        edges = [(5 * b + i, 5 * b + j) for b in range(2) for i, j in combinations(range(5), 2)]
        edges += [(i, 5 + i) for i in range(s, 5)]
        edges += [(5 * b + i, 10 + b) for b in range(2) for i in range(s)]
        if s == 1:
            n = 18
            edges += list(product(range(12, 15), range(15, 18)))
        elif s == 2:
            n = 16
            edges += list(combinations(range(12, 16), 2))
        elif s == 3:
            n = 17
            edges += list(combinations(range(12, 17), 2))[1:]
        else:
            n = 12
        edges += [(10 + b, 12 + b * (4 - s) + i) for b in range(2) for i in range(4 - s)]
        a = adjacency(n, edges)
        check([m.bit_count() for m in a] == [5] * 10 + [4] * (n - 10), "seam degrees")
        ne = sum((a[0] & a[i]).bit_count() for i in range(n) if a[0] >> i & 1) // 2
        D, I = count_graph(a)
        check(ne == 5 + s and (D, I) == brute(a) and D**4 < 2**10 * I**4, "seam witness")
        counts[ne] = [D, I]
    return counts


def pad_score(a, blocks, mixed, D, I):
    # Every added cross-edge promotes two vertices from degree 5 to 6.
    offset = 5 * blocks
    degrees = [b.bit_count() for b in a]
    check(
        sorted(degrees[:offset]) == [5] * (offset - 2 * mixed) + [6] * (2 * mixed)
        and all(d == 4 for d in degrees[offset:]),
        "pad degrees",
    )
    surplus = sum(d - 4 for d in degrees)
    check(surplus == offset + 2 * mixed, "pad surplus")
    check(D**4 < 2**surplus * I**4, "pad inequality")
    return Q(D**4, 2**surplus * I**4)


def graph_checks():
    from itertools import combinations as choose

    pads = {
        "K4-e": (4, list(choose(range(4), 2))[1:]),
        "K33-e": (6, list(product(range(3), range(3, 6)))[1:]),
        "K44-e": (8, list(product(range(4), range(4, 8)))[1:]),
        "K34": (7, list(product(range(3), range(3, 7)))),
        "C5": (5, [(i, (i + 1) % 5) for i in range(5)]),
    }
    results = {}
    seeds = []
    for name, (size, pad) in pads.items():
        ends = [x for x, b in enumerate(adjacency(size, pad)) for _ in range(4 - b.bit_count())]
        for blocks in (2, 4):
            # A chain of two cliques, or a cycle of four, with extra parallel
            # connections between different vertices when few pad stubs remain.
            if blocks == 4 and len(ends) < 6:
                continue
            offset = 5 * blocks
            n = offset + size
            E = [(u + 5 * j, v + 5 * j) for j in range(blocks) for u, v in choose(range(5), 2)]
            E += [(offset + u, offset + v) for u, v in pad]
            pairs = (offset - len(ends)) // 2
            slots = [list(range(5 * i, 5 * i + 5)) for i in range(blocks)]
            for p in range(pairs):
                E.append((slots[p % blocks].pop(), slots[(p + 1) % blocks].pop()))
            spare = [s[i] for i in range(5) for s in slots if i < len(s)]
            check(len(ends) == len(spare), "unfilled pad")
            for j in range(len(ends)):
                edges = E + [(y, offset + ends[(i + j) % len(ends)]) for i, y in enumerate(spare)]
                if j == 0 and blocks == 2:
                    seeds.append((n, edges))
                for mixed in (0, 1):
                    extra = []
                    if mixed:
                        extra = [
                            next(
                                (u, v)
                                for u in range(5)
                                for v in range(5, 10)
                                if (u, v) not in edges and (v, u) not in edges
                            )
                        ]
                    a = adjacency(n, edges + extra)
                    D, I = count_graph(a)
                    score = pad_score(a, blocks, mixed, D, I)
                    if j == 0 and n <= 16:
                        check((D, I) == brute(a), "pad count")
                    key = name, blocks, mixed, j
                    results[key] = score
    # Fixed-seed degree-preserving simulated annealing on mixed graphs.
    # A worsening move has probability (new ratio/old ratio)^inverse_temperature.
    seed = 4560123

    def pick(n):
        nonlocal seed
        seed = (1664525 * seed + 1013904223) % (1 << 32)
        return (seed * n) >> 32

    tested = 0
    top = Q(0)
    for n, E in seeds:
        for mixed in (0, 1):
            edges = E.copy()
            if mixed:
                edges.append(
                    next(
                        (u, v)
                        for u in range(5)
                        for v in range(5, 10)
                        if (u, v) not in E and (v, u) not in E
                    )
                )
            D, I = count_graph(adjacency(n, edges))
            for step in range(64):
                i, j = pick(len(edges)), pick(len(edges))
                u, v = edges[i]
                x, y = edges[j]
                if pick(2):
                    x, y = y, x
                if len({u, v, x, y}) < 4 or any(e in edges for e in ((u, x), (x, u), (v, y), (y, v))):
                    continue
                nxt = edges.copy()
                nxt[i], nxt[j] = (u, x), (v, y)
                a = adjacency(n, nxt)
                d, b = count_graph(a)
                score = pad_score(a, 2, mixed, d, b)
                top = max(top, score)
                tested += 1
                r = Q(d * I, b * D)
                if r >= 1 or Q(pick(1 << 32), 1 << 32) < r ** (1 + step // 4):
                    D, I, edges = d, b, nxt
    check(len(results) == 108 and tested == 289, "stress coverage")
    return dict(
        pads=len(results), pad_max=str(max(results.values())), switches=tested, switch_max=str(top)
    )


def rejected(f, message):
    try:
        f()
    except RuntimeError as exc:
        check(str(exc).startswith(message), "unrelated rejection " + str(exc))
        return
    raise RuntimeError("fault survived " + message)


def tests(raw, cert, six, subclasses):
    from copy import deepcopy

    failures = []

    def reject(f, reason):
        rejected(f, reason)
        failures.append(reason)

    edits = [("Uc" + str(h), -10 * cert["scale"], "Bernstein") for h in range(6)]
    for name, val, reason in edits + [
        ("E000", -100 * cert["scale"], "Bernstein"),
        ("W0", -1, "multiplier sign"),
        ("Pa100", -1, "multiplier sign"),
        ("Ud0", True, "integer vector"),
    ]:
        bad = deepcopy(cert)
        bad["weights"][0][0][bad["names"].index(name)] = val
        reject(lambda: check_certificate(raw, bad), reason)
    bad = deepcopy(cert)
    bad["names"][0] = "unknown"
    reject(lambda: check_certificate(raw, bad), "column mismatch")
    reject(lambda: check_certificate(raw[:-1], cert), "raw enumeration")
    reject(lambda: check_certificate(raw, dict(cert, scale=0)), "denominator")
    # An actual K6 inserted into the ordinary high-degree class.
    illegal = local(adjacency(6, combinations(range(6), 2)), [0] * 6, [0] * 6, 0, [5], [], "Uo5_8")
    row = tuple((s, d, v) for (s, d), v in illegal.items())
    reject(lambda: check_certificate([row] + raw[1:], cert), "Bernstein")
    # Making U larger preserves local feasibility but must fail the integral.
    bad = deepcopy(cert)
    bad["weights"][-1][1][bad["names"].index("Uc0")] += cert["scale"]
    reject(lambda: check_certificate(raw, bad), "log integral")
    reject(lambda: parse(b'{"a":1,"a":2}'), "duplicate JSON key")
    reject(lambda: parse(b"1e0"), "non-integer JSON")
    reject(lambda: parse(b"NaN"), "non-integer JSON")
    reject(lambda: sixth_bounds(six[:-1], subclasses), "six enumeration")
    reject(lambda: sixth_bounds(six, subclasses[:-1]), "six subclasses")
    reject(lambda: sixth_bounds(six, subclasses, (V6_U[0] - 1,) + V6_U[1:]), "six Bernstein")
    # At surplus 12 the synthetic ratio 8 is equality. An exponent of 14
    # would accept it. Also reject a mismatched degree profile.
    edges = [(5 * b + i, 5 * b + j) for b in range(2) for i, j in combinations(range(5), 2)]
    a = adjacency(10, edges + [(i, i + 5) for i in range(5)] + [(0, 6)])
    reject(lambda: pad_score(a, 2, 1, 8, 1), "pad inequality")
    reject(lambda: pad_score(a, 2, 0, 1, 1), "pad degrees")
    check(len(failures) == 23, "fault coverage")
    return len(failures)


def no_number(_):
    raise RuntimeError("non-integer JSON")


def unique(pairs):
    value = dict(pairs)
    check(len(pairs) == len(value), "duplicate JSON key")
    return value


def parse(data):
    return json.loads(data, parse_float=no_number, parse_constant=no_number, object_pairs_hook=unique)


def main():
    data = Path(__file__).with_name("cert_mixed_45.json").read_bytes()
    cert = parse(data)
    check([len(list(graphs(i))) for i in range(6)] == [1, 1, 2, 4, 11, 34], "graph orbits")
    check(len(list(parts(list(range(5))))) == 52, "Bell number")
    auxiliary_checks()
    raw = list(raw_rows())
    result = check_certificate(raw, cert)
    six, subclasses = sixth_rows()
    result.update(
        ports=port_oracle(),
        seam_examples=seam_examples(),
        degree_six=sixth_bounds(six, subclasses),
        interface=interface(),
        vertex_exponent_counterexample=witness(),
        faults=tests(raw, cert, six, subclasses),
        stress=graph_checks(),
        certificate_sha256=sha256(data).hexdigest(),
    )
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
