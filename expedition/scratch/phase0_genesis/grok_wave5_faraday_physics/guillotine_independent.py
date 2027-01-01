#!/usr/bin/env python3
"""Independent exact falsifier. No shared routines with the miner or foundry labs.

Integer and fractions.Fraction only. No asserts. No floats.
"""

from __future__ import annotations

from fractions import Fraction
from math import gcd


def die(msg: str) -> None:
    raise SystemExit(msg)


def det_frac(rows: list[list[int]]) -> int:
    n = len(rows)
    m = [[Fraction(x) for x in row] for row in rows]
    sign = 1
    for col in range(n):
        piv = None
        for i in range(col, n):
            if m[i][col] != 0:
                piv = i
                break
        if piv is None:
            return 0
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            sign = -sign
        pivot = m[col][col]
        for i in range(col + 1, n):
            if m[i][col] == 0:
                continue
            factor = m[i][col] / pivot
            for j in range(col, n):
                m[i][j] -= factor * m[col][j]
    out = Fraction(sign)
    for i in range(n):
        out *= m[i][i]
    if out.denominator != 1:
        die("non-integral determinant")
    return int(out)


def phi_matrix(n: int, a: int, c: int) -> list[list[int]]:
    rows = [[0] * n for _ in range(n)]
    for i in range(n):
        rows[i][(i + 1) % n] += a
        rows[i][(2 * i) % n] += c
    return rows


def odd_part(n: int) -> tuple[int, int]:
    k = 0
    t = n
    while t % 2 == 0:
        t //= 2
        k += 1
    return k, t


def cycle_lengths_times2(t: int) -> list[int]:
    seen = [False] * t
    lengths = []
    for start in range(t):
        if seen[start]:
            continue
        x = start
        length = 0
        while not seen[x]:
            seen[x] = True
            x = (2 * x) % t
            length += 1
        lengths.append(length)
    return lengths


def det_formula(n: int, a: int, c: int) -> int:
    """Miner/foundry closed form: product over *2-cycles of the odd part,
    times one global minus and a power of a when 2 divides n."""
    k, t = odd_part(n)
    prod = 1
    for length in cycle_lengths_times2(t):
        sign = 1 if length % 2 == 1 else -1
        prod *= a**length + sign * (c**length)
    if k >= 1:
        prod = -(a ** (n - t)) * prod
    return prod


def formula_holds_for_n(n: int) -> tuple[bool, str]:
    """Both sides are homogeneous of degree n. The slice a=1 determines
    every coefficient, so agreement at c=0..n is an identity proof for this n."""
    for c in range(n + 1):
        got = det_frac(phi_matrix(n, 1, c))
        want = det_formula(n, 1, c)
        if got != want:
            return False, "n=%d c=%d det=%d formula=%d" % (n, c, got, want)
    # off-slice witnesses, including a collision-heavy pair
    for a, c in ((0, 0), (0, 1), (5, -3), (4, 4), (-2, 7), (3, 1)):
        got = det_frac(phi_matrix(n, a, c))
        want = det_formula(n, a, c)
        if got != want:
            return False, "n=%d a=%d c=%d det=%d formula=%d" % (n, a, c, got, want)
    return True, "identity"


class Z2:
    """Element x + y*sqrt(2) in Q(sqrt(2))."""

    __slots__ = ("x", "y")

    def __init__(self, x: Fraction, y: Fraction) -> None:
        self.x = x
        self.y = y

    def __add__(self, other: "Z2") -> "Z2":
        return Z2(self.x + other.x, self.y + other.y)

    def __sub__(self, other: "Z2") -> "Z2":
        return Z2(self.x - other.x, self.y - other.y)

    def __neg__(self) -> "Z2":
        return Z2(-self.x, -self.y)

    def __mul__(self, other: "Z2") -> "Z2":
        return Z2(self.x * other.x + 2 * self.y * other.y, self.x * other.y + self.y * other.x)

    def is_zero(self) -> bool:
        return self.x == 0 and self.y == 0

    def inv(self) -> "Z2":
        norm = self.x * self.x - 2 * self.y * self.y
        if norm == 0:
            die("zero inverse in Q(sqrt(2))")
        return Z2(self.x / norm, -self.y / norm)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Z2) and self.x == other.x and self.y == other.y

    def __repr__(self) -> str:
        return "(%s+%s*sqrt2)" % (self.x, self.y)


def det_z2(n: int, a: Z2, c: Z2) -> Z2:
    rows: list[list[Z2]] = [[Z2(Fraction(0), Fraction(0)) for _ in range(n)] for _ in range(n)]
    one = Z2(Fraction(1), Fraction(0))
    for i in range(n):
        rows[i][(i + 1) % n] = rows[i][(i + 1) % n] + a
        rows[i][(2 * i) % n] = rows[i][(2 * i) % n] + c
    sign = 1
    for col in range(n):
        piv = None
        for i in range(col, n):
            if not rows[i][col].is_zero():
                piv = i
                break
        if piv is None:
            return Z2(Fraction(0), Fraction(0))
        if piv != col:
            rows[col], rows[piv] = rows[piv], rows[col]
            sign = -sign
        pivot = rows[col][col]
        inv_p = pivot.inv()
        for i in range(col + 1, n):
            if rows[i][col].is_zero():
                continue
            factor = rows[i][col] * inv_p
            for j in range(col, n):
                rows[i][j] = rows[i][j] - factor * rows[col][j]
    out = Z2(Fraction(sign), Fraction(0))
    for i in range(n):
        out = out * rows[i][i]
    return out


def formula_z2(n: int, a: Z2, c: Z2) -> Z2:
    k, t = odd_part(n)
    prod = Z2(Fraction(1), Fraction(0))
    for length in cycle_lengths_times2(t):
        sign = 1 if length % 2 == 1 else -1
        term = a
        acc_a = Z2(Fraction(1), Fraction(0))
        acc_c = Z2(Fraction(1), Fraction(0))
        for _ in range(length):
            acc_a = acc_a * a
            acc_c = acc_c * c
        term = acc_a + (acc_c if sign == 1 else -acc_c)
        prod = prod * term
    if k >= 1:
        acc = Z2(Fraction(1), Fraction(0))
        for _ in range(n - t):
            acc = acc * a
        prod = (-acc) * prod
    return prod


def f2_nullity_shift_dilate(n: int) -> int:
    rows = [[0] * n for _ in range(n)]
    for i in range(n):
        rows[i][(i + 1) % n] ^= 1
        rows[i][(2 * i) % n] ^= 1
    rank = 0
    col = 0
    row = 0
    while row < n and col < n:
        piv = None
        for i in range(row, n):
            if rows[i][col]:
                piv = i
                break
        if piv is None:
            col += 1
            continue
        rows[row], rows[piv] = rows[piv], rows[row]
        for i in range(n):
            if i != row and rows[i][col]:
                rows[i] = [rows[i][j] ^ rows[row][j] for j in range(n)]
        rank += 1
        row += 1
        col += 1
    return n - rank


def s3_elements() -> list[tuple[int, ...]]:
    out = [(0, 1, 2)]
    raw = [list(out[0])]
    # heap-free adjacent transpositions generate all 6
    gens = [(0, 1), (1, 2)]
    seen = {out[0]}
    frontier = [out[0]]
    while frontier:
        cur = frontier.pop()
        seq = list(cur)
        for i, j in gens:
            nxt = seq[:]
            nxt[i], nxt[j] = nxt[j], nxt[i]
            tup = tuple(nxt)
            if tup not in seen:
                seen.add(tup)
                frontier.append(tup)
                out.append(tup)
    return out


def mul_perms(elems: list[tuple[int, ...]]) -> tuple[list[list[int]], int]:
    index = {p: i for i, p in enumerate(elems)}
    n = len(elems)
    table = [[0] * n for _ in range(n)]
    width = len(elems[0])
    for i, left in enumerate(elems):
        for j, right in enumerate(elems):
            table[i][j] = index[tuple(left[right[t]] for t in range(width))]
    ident = index[tuple(range(width))]
    return table, ident


def q8_mul() -> tuple[list[list[int]], int]:
    # (sign bit, unit) with units 0,1,2,3 = 1,i,j,k and i^2=j^2=k^2=-1, ij=k.
    names = [(s, u) for s in (0, 1) for u in (0, 1, 2, 3)]
    # rebuild in a fixed order matching a hand presentation
    names = [(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (1, 2), (0, 3), (1, 3)]
    # unit product, sign bit separate: 1*x=x, i^2=j^2=k^2=-1, ij=k, ji=-k, jk=i, kj=-i, ki=j, ik=-j
    unit = {
        (1, 1): (1, 0),
        (1, 2): (0, 3),
        (1, 3): (1, 2),
        (2, 1): (1, 3),
        (2, 2): (1, 0),
        (2, 3): (0, 1),
        (3, 1): (0, 2),
        (3, 2): (1, 1),
        (3, 3): (1, 0),
    }
    idx = {nm: i for i, nm in enumerate(names)}
    table = [[0] * 8 for _ in range(8)]
    for i, (sa, ua) in enumerate(names):
        for j, (sb, ub) in enumerate(names):
            if ua == 0:
                sg, w = 0, ub
            elif ub == 0:
                sg, w = 0, ua
            else:
                sg, w = unit[(ua, ub)]
            table[i][j] = idx[((sa + sb + sg) % 2, w)]
    return table, idx[(0, 0)]


def heis_mul(mod: int) -> tuple[list[list[int]], int, list[tuple[int, int, int]]]:
    elems = [(x, y, z) for x in range(mod) for y in range(mod) for z in range(mod)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    table = [[0] * n for _ in range(n)]
    for i, (x, y, z) in enumerate(elems):
        for j, (xp, yp, zp) in enumerate(elems):
            table[i][j] = idx[((x + xp) % mod, (y + yp) % mod, (z + zp + x * yp) % mod)]
    return table, 0, elems


def pow_g(table: list[list[int]], ident: int, g: int, exp: int) -> int:
    acc = ident
    base = g
    e = exp
    while e:
        if e & 1:
            acc = table[acc][base]
        base = table[base][base]
        e >>= 1
    return acc


def count_power_eq(table: list[list[int]], ident: int, exp: int, target_is_self: bool) -> int:
    n = len(table)
    cnt = 0
    for g in range(n):
        got = pow_g(table, ident, g, exp)
        if target_is_self:
            if got == g:
                cnt += 1
        else:
            if got == ident:
                cnt += 1
    return cnt


def miner_scale_prediction(table: list[list[int]], ident: int, n: int) -> int:
    """Their odd-n prediction: product over *2 cycle lengths L of |{g : g^(2^L-1) = g}|."""
    prod = 1
    for length in cycle_lengths_times2(n):
        prod *= count_power_eq(table, ident, (1 << length) - 1, True)
    return prod


def true_odd_scale_count(table: list[list[int]], ident: int, n: int) -> int:
    """On odd n the sites split into *2 cycles and h(2i)=h(i)^2 forces g^(2^L)=g."""
    if n % 2 == 0:
        die("true_odd_scale_count requires odd n")
    prod = 1
    for length in cycle_lengths_times2(n):
        prod *= count_power_eq(table, ident, (1 << length) - 1, False)
    return prod


def brute_scale_count(table: list[list[int]], n: int, budget: int = 2_000_000) -> int:
    size = len(table)
    assign = [0] * n
    count = [0]
    left = [budget]

    def rec(pos: int) -> None:
        if left[0] <= 0:
            return
        if pos == n:
            count[0] += 1
            return
        for g in range(size):
            left[0] -= 1
            if left[0] <= 0:
                return
            assign[pos] = g
            good = True
            for i in range(pos + 1):
                j = (2 * i) % n
                if j <= pos and assign[j] != table[assign[i]][assign[i]]:
                    good = False
                    break
            if good:
                rec(pos + 1)

    rec(0)
    if left[0] <= 0:
        return -1
    return count[0]


def median3(a: int, b: int, c: int) -> int:
    if a > b:
        a, b = b, a
    if b > c:
        b, c = c, b
    if a > b:
        a, b = b, a
    return b


def median_cycle_spectrum(n: int, mod: int) -> dict[int, int]:
    total = 1
    for _ in range(n):
        total *= mod
    succ = [0] * total
    for code in range(total):
        u = [0] * n
        x = code
        for i in range(n):
            u[i] = x % mod
            x //= mod
        vcode = 0
        place = 1
        for i in range(n):
            val = median3(u[i], u[(2 * i) % n], u[(i + 1) % n]) % mod
            vcode += val * place
            place *= mod
        succ[code] = vcode
    seen = [False] * total
    hist: dict[int, int] = {}
    for start in range(total):
        if seen[start]:
            continue
        trail = []
        pos = {}
        cur = start
        while cur not in pos and not seen[cur]:
            pos[cur] = len(trail)
            trail.append(cur)
            cur = succ[cur]
        if not seen[cur]:
            length = len(trail) - pos[cur]
            hist[length] = hist.get(length, 0) + 1
            for node in trail[pos[cur] :]:
                seen[node] = True
        for node in trail:
            seen[node] = True
    return hist


def z2_sign_arch(x: Fraction, y: Fraction) -> int:
    """Sign of x+y*sqrt(2) in R. Returns -1, 0, 1. Exact."""
    if x == 0 and y == 0:
        return 0
    if y == 0:
        return 1 if x > 0 else -1
    if x == 0:
        return 1 if y > 0 else -1
    # compare |x| and |y|*sqrt(2) via squares
    square_gap = x * x - 2 * y * y
    if x > 0 and y > 0:
        return 1
    if x < 0 and y < 0:
        return -1
    if x > 0 and y < 0:
        # positive iff x^2 > 2 y^2
        if square_gap > 0:
            return 1
        if square_gap < 0:
            return -1
        return 0
    # x < 0 < y: negative iff x^2 > 2 y^2
    if square_gap > 0:
        return -1
    if square_gap < 0:
        return 1
    return 0


def z2_median_period(n: int, bound: int) -> tuple[int, tuple | None]:
    """States are n-tuples of (p,q) with p,q in -bound..bound.
    Median uses the archimedean order. Returns (max period, example or None)."""
    coords = []
    for p in range(-bound, bound + 1):
        for q in range(-bound, bound + 1):
            coords.append((p, q))
    radix = len(coords)
    # only feasible tiny boxes
    total = radix**n
    if total > 20000:
        die("z2 median box too big")

    def decode(code: int) -> list[tuple[int, int]]:
        u = []
        for _ in range(n):
            u.append(coords[code % radix])
            code //= radix
        return u

    def encode(u: list[tuple[int, int]]) -> int:
        code = 0
        place = 1
        for p, q in u:
            code += coords.index((p, q)) * place
            place *= radix
        return code

    def med_z(a, b, c):
        trip = [a, b, c]
        trip.sort(key=lambda pq: (z2_sign_arch(Fraction(pq[0]), Fraction(pq[1])), pq[0], pq[1]))
        # sort by actual order: compare pairwise exactly
        def less(u, v) -> bool:
            return z2_sign_arch(Fraction(u[0] - v[0]), Fraction(u[1] - v[1])) < 0

        aa, bb, cc = a, b, c
        if less(bb, aa):
            aa, bb = bb, aa
        if less(cc, bb):
            bb, cc = cc, bb
        if less(bb, aa):
            aa, bb = bb, aa
        return bb

    succ = [0] * total
    for code in range(total):
        u = decode(code)
        v = []
        for i in range(n):
            v.append(med_z(u[i], u[(2 * i) % n], u[(i + 1) % n]))
        succ[code] = encode(v)
    best = 1
    example = None
    seen = [False] * total
    for start in range(total):
        if seen[start]:
            continue
        trail = []
        pos = {}
        cur = start
        while cur not in pos and not seen[cur]:
            pos[cur] = len(trail)
            trail.append(cur)
            cur = succ[cur]
        if not seen[cur]:
            length = len(trail) - pos[cur]
            if length > best:
                best = length
                example = tuple(decode(trail[pos[cur]]))
            for node in trail[pos[cur] :]:
                seen[node] = True
        for node in trail:
            seen[node] = True
    return best, example


def shell_step(s: list[int]) -> list[int]:
    L = len(s)
    v = [0] * L
    v[0] = s[0] + s[1] // 2
    for k in range(1, L - 1):
        v[k] = (s[k] - s[k] // 2) + (s[k + 1] // 2)
    v[L - 1] = s[L - 1] - s[L - 1] // 2
    return v


def ring_step_odd(u: list[int]) -> list[int]:
    n = len(u)
    inv2 = pow(2, -1, n)
    delta = [0] * n
    for i in range(n):
        gap = u[i] - u[(2 * i) % n]
        if gap > 0:
            delta[i] = gap // 2
    v = u[:]
    for i in range(n):
        parent = (i * inv2) % n
        v[i] = u[i] - delta[i] + delta[parent]
    return v


def ring_search(ns: list[int], heights: list[int]) -> dict:
    bad_sum = []
    slow = []
    checked = 0
    for n in ns:
        for H in heights:
            total = H**n
            if total > 250000:
                continue
            for code in range(total):
                u = []
                x = code
                for _ in range(n):
                    u.append(x % H)
                    x //= H
                v = ring_step_odd(u)
                checked += 1
                if sum(v) != sum(u):
                    bad_sum.append((n, H, tuple(u), tuple(v)))
                    if len(bad_sum) > 3:
                        return {"checked": checked, "bad_sum": bad_sum, "slow": slow}
                w = ring_step_odd(v)
                if w != v:
                    # keep stepping
                    cur = w
                    hit = False
                    for _t in range(2, 6):
                        nxt = ring_step_odd(cur)
                        if nxt == cur:
                            hit = True
                            slow.append((n, H, tuple(u), _t))
                            break
                        cur = nxt
                    if not hit:
                        slow.append((n, H, tuple(u), None))
                    if len(slow) > 5:
                        return {"checked": checked, "bad_sum": bad_sum, "slow": slow}
    return {"checked": checked, "bad_sum": bad_sum, "slow": slow}


def kink_step(a: int, b: int) -> tuple[int, int]:
    d = 2 * a - b
    if d < 0:
        d = -d
    return b, d


def kink_has_exotic_cycle_in_box(box: int, cap: int) -> tuple | None:
    for a0 in range(box + 1):
        for b0 in range(box + 1):
            a, b = a0, b0
            seen = {}
            for t in range(cap):
                if a == b:
                    break
                if (a, b) in seen:
                    return (a0, b0, t - seen[(a, b)], a, b)
                seen[(a, b)] = t
                if a > 10**6 or b > 10**6:
                    break
                a, b = kink_step(a, b)
    return None


def mass_ratio_counterexample(box: int) -> tuple | None:
    """Condenser whose locked mass / gcd is not a power of two. None if the det±2 lemma holds in the box."""
    for a0 in range(box + 1):
        for b0 in range(box + 1):
            a, b = a0, b0
            seen = set()
            for _ in range(80):
                if a == b:
                    g = gcd(a0, b0)
                    if g == 0:
                        ratio = a
                    else:
                        if a % g != 0:
                            return (a0, b0, a, g, "not divisible")
                        ratio = a // g
                    # power of two?
                    if ratio <= 0 or (ratio & (ratio - 1)) != 0:
                        return (a0, b0, a, g, ratio)
                    break
                if (a, b) in seen or max(a, b) > 10**6:
                    break
                seen.add((a, b))
                a, b = kink_step(a, b)
    return None


def conjugate_abs_cycle(bound: int) -> tuple | None:
    """Kink on Z[sqrt(2)] with the sign flip taken from the conjugate embedding
    x - y*sqrt(2), not the archimedean one. Search small coefficients for a cycle."""

    def csign(x: int, y: int) -> int:
        return z2_sign_arch(Fraction(x), Fraction(-y))

    def step(ax, ay, bx, by):
        # 2a - b
        dx, dy = 2 * ax - bx, 2 * ay - by
        if csign(dx, dy) < 0:
            dx, dy = -dx, -dy
        return bx, by, dx, dy

    for ax in range(-bound, bound + 1):
        for ay in range(-bound, bound + 1):
            for bx in range(-bound, bound + 1):
                for by in range(-bound, bound + 1):
                    seen = {}
                    x1, y1, x2, y2 = ax, ay, bx, by
                    for t in range(12):
                        key = (x1, y1, x2, y2)
                        if key in seen:
                            per = t - seen[key]
                            if per > 1:
                                return (ax, ay, bx, by, per, key)
                            break
                        # fixed points of the folded map are not exotic
                        seen[key] = t
                        if max(abs(x1), abs(y1), abs(x2), abs(y2)) > 40:
                            break
                        x1, y1, x2, y2 = step(x1, y1, x2, y2)
    return None


def tetra_nonsgroup_count() -> dict:
    elems = s3_elements()
    table, ident = mul_perms(elems)
    n = len(table)
    inv = [0] * n
    for g in range(n):
        for h in range(n):
            if table[g][h] == ident:
                inv[g] = h
                break
    order2 = []
    for g in range(n):
        if table[g][g] == ident:
            order2.append(g)
    S = set(order2)

    def inS(g: int) -> bool:
        return g in S

    cnt = 0
    for g12 in range(n):
        for g13 in range(n):
            for g23 in range(n):
                h123 = table[table[g12][g23]][inv[g13]]
                if inS(g12) and inS(g13) and inS(g23) and inS(h123):
                    cnt += 1
    # center check: only identity in S3
    center = []
    for g in range(n):
        if all(table[g][h] == table[h][g] for h in range(n)):
            center.append(g)
    return {
        "order2_size": len(S),
        "order2_cube": len(S) ** 3,
        "hol_count": cnt,
        "center_size": len(center),
        "center_cubed": len(center) ** 3,
    }


def prism_central_count(table: list[list[int]], ident: int) -> dict:
    n = len(table)
    inv = [0] * n
    for g in range(n):
        for h in range(n):
            if table[g][h] == ident:
                inv[g] = h
                break
    center = [g for g in range(n) if all(table[g][h] == table[h][g] for h in range(n))]
    Z = set(center)
    cnt = 0
    for g20 in range(n):
        for g34 in range(n):
            for g45 in range(n):
                for g53 in range(n):
                    h_bot = g20
                    h_top = table[table[g34][g45]][g53]
                    h_s0 = inv[g34]
                    h_s1 = inv[g45]
                    h_s2 = table[g20][inv[g53]]
                    if h_bot in Z and h_top in Z and h_s0 in Z and h_s1 in Z and h_s2 in Z:
                        cnt += 1
    return {"count": cnt, "center": len(Z), "center_to_4": len(Z) ** 4}


def smith_invariants(rows: list[list[int]]) -> list[int]:
    """Elementary-divisor diagonal via integer row/column ops. Returns nonzero diagonals
    sorted so each divides the next, after a final gcd repair."""
    A = [row[:] for row in rows]
    n = len(A)
    m = len(A[0])
    r = 0
    while r < n and r < m:
        guard = 0
        while guard < 10000:
            guard += 1
            piv = None
            best = None
            for i in range(r, n):
                for j in range(r, m):
                    if A[i][j] != 0 and (best is None or abs(A[i][j]) < best):
                        best = abs(A[i][j])
                        piv = (i, j)
            if piv is None:
                r = n
                break
            i0, j0 = piv
            if i0 != r:
                A[r], A[i0] = A[i0], A[r]
            if j0 != r:
                for row in A:
                    row[r], row[j0] = row[j0], row[r]
            if A[r][r] < 0:
                for j in range(m):
                    A[r][j] = -A[r][j]
            pivv = A[r][r]
            progressed = False
            cleared = True
            for i in range(r + 1, n):
                q = A[i][r] // pivv
                rem = A[i][r] - q * pivv
                if q:
                    for j in range(m):
                        A[i][j] -= q * A[r][j]
                    progressed = True
                if rem != 0 or A[i][r] != 0:
                    A[r], A[i] = A[i], A[r]
                    progressed = True
                    cleared = False
                    break
            if not cleared:
                continue
            for j in range(r + 1, m):
                q = A[r][j] // pivv
                if q:
                    for i in range(n):
                        A[i][j] -= q * A[i][r]
                    progressed = True
                if A[r][j] != 0:
                    for row in A:
                        row[r], row[j] = row[j], row[r]
                    progressed = True
                    cleared = False
                    break
            if not cleared:
                continue
            bad = False
            for i in range(r + 1, n):
                for j in range(r + 1, m):
                    if A[i][j] % pivv != 0:
                        for jj in range(m):
                            A[r][jj] += A[i][jj]
                        bad = True
                        progressed = True
                        break
                if bad:
                    break
            if bad:
                continue
            if not progressed:
                break
        else:
            die("snf guard")
        if r < n:
            r += 1
    diags = []
    for i in range(min(n, m)):
        if A[i][i] != 0:
            diags.append(abs(A[i][i]))
    changed = True
    while changed:
        changed = False
        for i in range(len(diags) - 1):
            if diags[i + 1] % diags[i] != 0:
                g = gcd(diags[i], diags[i + 1])
                diags[i + 1] = diags[i] // g * diags[i + 1]
                diags[i] = g
                changed = True
    return diags


def signed_doubling_matrix(n: int, signs: list[int]) -> list[list[int]]:
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][i] = 1
        M[i][(2 * i) % n] -= signs[i]
    return M


def doubling_cycles_sites(n: int) -> list[list[int]]:
    seen = [False] * n
    cycles = []
    for start in range(n):
        if seen[start]:
            continue
        cyc = []
        x = start
        while not seen[x]:
            seen[x] = True
            cyc.append(x)
            x = (2 * x) % n
        cycles.append(cyc)
    return cycles


def main() -> None:
    print("SELF det [[1,2],[3,4]]", det_frac([[1, 2], [3, 4]]))
    if det_frac([[1, 2], [3, 4]]) != -2:
        die("2x2 det")
    snf_diag = smith_invariants([[2, 0], [0, 4]])
    print("SELF snf diag", snf_diag)
    if snf_diag != [2, 4]:
        die("snf diag")
    q8_table, q8_ident = q8_mul()
    if any(q8_table[q8_ident][g] != g or q8_table[g][q8_ident] != g for g in range(8)):
        die("q8 identity")
    # (-1)*(-1)=1, i*i=-1
    if q8_table[1][1] != 0 or q8_table[2][2] != 1:
        die("q8 squares")
    if det_formula(1, 3, 5) != 8:
        die("n=1 formula")
    if det_formula(2, 3, 5) != -3 * (3 + 5):
        die("n=2 formula hand")
    if det_frac(phi_matrix(4, 3, 5)) != -(3**3) * (3 + 5):
        die("n=4 hand det")

    print("=== DET FORMULA identity slice ===")
    det_fail = []
    for n in list(range(1, 25)) + [27, 32]:
        ok, info = formula_holds_for_n(n)
        print("det n=%d %s" % (n, "OK" if ok else info), flush=True)
        if not ok:
            det_fail.append(info)
    a = Z2(Fraction(1), Fraction(1))  # 1+sqrt2
    c = Z2(Fraction(1), Fraction(-1))  # 1-sqrt2
    for n in (1, 2, 3, 4, 5, 6, 8, 9):
        got = det_z2(n, a, c)
        want = formula_z2(n, a, c)
        match = got == want
        print("z2 n=%d match=%s got=%s want=%s" % (n, match, got, want), flush=True)
        if not match:
            det_fail.append("z2 n=%d" % n)
    print("DET_FAILS", len(det_fail))

    print("=== F2 NULLITY vs odd-part cycle count ===")
    f2_fail = []
    for n in range(1, 81):
        k, t = odd_part(n)
        cyc = len(cycle_lengths_times2(t))
        nul = f2_nullity_shift_dilate(n)
        if nul != cyc:
            f2_fail.append((n, nul, cyc))
    print("f2_mismatches", f2_fail[:12], "count", len(f2_fail))

    print("=== SCALE-SQUARE ===")
    s3, s3_id = mul_perms(s3_elements())
    q8, q8_id = q8_mul()
    h3, h3_id, _ = heis_mul(3)
    h4, h4_id, _ = heis_mul(4)
    # S3 n=1
    pred = miner_scale_prediction(s3, s3_id, 1)
    truth = true_odd_scale_count(s3, s3_id, 1)
    brute = brute_scale_count(s3, 1)
    print("S3 n=1 miner_pred=%d true=%d brute=%d" % (pred, truth, brute))
    # S3 n=3
    pred3 = miner_scale_prediction(s3, s3_id, 3)
    truth3 = true_odd_scale_count(s3, s3_id, 3)
    brute3 = brute_scale_count(s3, 3)
    print("S3 n=3 miner_pred=%d true=%d brute=%d" % (pred3, truth3, brute3))
    # even n=2 S3: odd-part reduction is false
    brute_even = brute_scale_count(s3, 2)
    odd_reduction = true_odd_scale_count(s3, s3_id, 1)  # t=1
    print("S3 n=2 brute=%d odd_part_reduction=%d" % (brute_even, odd_reduction))
    # Heisenberg mod 4 (composite, non-abelian), n=1
    pred_h4 = miner_scale_prediction(h4, h4_id, 1)
    brute_h4 = brute_scale_count(h4, 1)
    print("Heis4 n=1 |G|=%d miner_pred=%d brute=%d" % (len(h4), pred_h4, brute_h4))
    # Heisenberg mod 3, n=7: do not enumerate 27^7; count both products exactly
    pred_h = miner_scale_prediction(h3, h3_id, 7)
    truth_h = true_odd_scale_count(h3, h3_id, 7)
    print("Heis3 n=7 miner_pred=%d true_cycle_product=%d" % (pred_h, truth_h))
    # verify true formula against brute on Heis3 n=3
    brute_h3 = brute_scale_count(h3, 3)
    truth_h3 = true_odd_scale_count(h3, h3_id, 3)
    pred_h3 = miner_scale_prediction(h3, h3_id, 3)
    print("Heis3 n=3 miner=%d true=%d brute=%d" % (pred_h3, truth_h3, brute_h3))
    # Q8 n=5
    pred_q = miner_scale_prediction(q8, q8_id, 5)
    truth_q = true_odd_scale_count(q8, q8_id, 5)
    brute_q = brute_scale_count(q8, 5)
    print("Q8 n=5 miner=%d true=%d brute=%d" % (pred_q, truth_q, brute_q))

    print("=== MEDIAN SPECTRUM ===")
    median_bad = []
    jobs = []
    for n in range(1, 9):
        for mod in (2, 3, 4, 5):
            if mod**n <= 200000:
                jobs.append((n, mod))
    for n, mod in ((9, 2), (10, 2), (12, 2), (6, 5)):
        jobs.append((n, mod))
    for n, mod in jobs:
        hist = median_cycle_spectrum(n, mod)
        extra = {L: c for L, c in hist.items() if L != 1}
        print("median n=%d m=%d hist=%s" % (n, mod, dict(sorted(hist.items()))), flush=True)
        if extra:
            median_bad.append((n, mod, extra))

    print("=== Z2 MEDIAN ===")
    per, ex = z2_median_period(2, 1)
    print("z2 median n=2 bound=1 max_period=%d example=%s" % (per, ex))
    if per > 1:
        median_bad.append(("z2", 2, per, ex))
    per3, ex3 = z2_median_period(3, 1)
    print("z2 median n=3 bound=1 max_period=%d example=%s" % (per3, ex3))
    if per3 > 1:
        median_bad.append(("z2", 3, per3, ex3))

    print("=== SHELL ===")
    seed = [0, 1]
    stuck = shell_step(seed)
    print("shell (0,1) -> %s stuck=%s" % (stuck, stuck == seed))
    seed2 = [0, 0, 2]
    orbit = [seed2]
    cur = seed2
    for _ in range(8):
        cur = shell_step(cur)
        orbit.append(cur[:])
    print("shell (0,0,2) orbit %s" % orbit)

    print("=== RING ===")
    ring = ring_search([3, 5, 7, 9], [2, 3, 4, 5])
    print("ring", ring)

    print("=== KINK ===")
    exotic = kink_has_exotic_cycle_in_box(40, 60)
    print("kink exotic in box", exotic)
    ratio_bad = mass_ratio_counterexample(30)
    print("kink mass ratio counterexample", ratio_bad)
    conj = conjugate_abs_cycle(2)
    print("conjugate-abs cycle", conj)

    print("=== TETRA / PRISM ===")
    tet = tetra_nonsgroup_count()
    print("tetra", tet)
    prism_s3 = prism_central_count(s3, s3_id)
    prism_q8 = prism_central_count(q8, q8_id)
    print("prism S3", prism_s3, "Q8", prism_q8)

    print("=== SIGNED DOUBLING SNF ===")
    snf_notes = []
    for n in (5, 7, 9, 15):
        cycles = doubling_cycles_sites(n)
        # one negative sign on first site of first k cycles
        for kneg in (0, 1, len(cycles)):
            signs = [1] * n
            for ci in range(kneg):
                signs[cycles[ci][0]] = -1
            facts = smith_invariants(signed_doubling_matrix(n, signs))
            pred_ones = n - len(cycles)
            pred = [1] * pred_ones + [2] * kneg
            # nullity predicted = positive cycles = len(cycles)-kneg
            match = facts == pred
            snf_notes.append((n, kneg, facts == pred, facts[-4:], pred[-4:]))
            print("snf n=%d kneg=%d match=%s tail=%s" % (n, kneg, match, [d for d in facts if d > 1]))
        # two minuses on ONE cycle: product of signs returns to +1, should NOT be two factors of 2
        signs = [1] * n
        if len(cycles[1]) >= 2:
            signs[cycles[1][0]] = -1
            signs[cycles[1][1]] = -1
            facts = smith_invariants(signed_doubling_matrix(n, signs))
            print("snf double-flip n=%d facts_gt1=%s" % (n, [d for d in facts if d > 1]))
    # even n is not a permutation; record SNF against the odd-style prediction
    for n in (4, 6, 8):
        signs = [1] * n
        facts = smith_invariants(signed_doubling_matrix(n, signs))
        print("snf even n=%d all-plus facts=%s" % (n, facts))

    print("DONE")


if __name__ == "__main__":
    main()
