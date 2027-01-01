#!/usr/bin/env python3
"""Pattern hunt on training data only. Prints exact integer diagnostics."""
from __future__ import annotations

from collections import deque
from fractions import Fraction
from math import gcd


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit(msg)


def bareiss_det(A):
    n = len(A)
    if n == 0:
        return 1
    M = [row[:] for row in A]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            piv = None
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    piv = i
                    break
            if piv is None:
                return 0
            M[k], M[piv] = M[piv], M[k]
            sign = -sign
        pivv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = pivv * M[i][j] - M[i][k] * M[k][j]
                check(num % prev == 0, "bareiss")
                M[i][j] = num // prev
            M[i][k] = 0
        prev = pivv
    return sign * M[-1][-1]


def mix_matrix(n):
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][i] += 1
        M[i][(2 * i) % n] -= 1
        M[i][(i + 1) % n] += 1
        M[i][(i - 1) % n] -= 1
    return M


def torsion_product(A):
    """gcd of all (n-1) minors. Meaningful as coker order when Q-corank is 1."""
    n = len(A)
    g = 0
    for i in range(n):
        for j in range(n):
            minor = [row[:j] + row[j + 1 :] for r, row in enumerate(A) if r != i]
            g = gcd(g, bareiss_det(minor))
            if g == 1:
                return 1
    return abs(g)


def poly_mul(p, q):
    n = len(p)
    r = [0] * n
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            if b == 0:
                continue
            r[(i + j) % n] += a * b
    return r


def poly_sub_one(p):
    r = p[:]
    r[0] -= 1
    return r


def alpha_poly(k, n):
    p = [0] * n
    p[0] += 1
    p[(-k) % n] += 1
    p[k % n] -= 1
    return p


def doubling_cycles(n):
    seen = [False] * n
    cycles = []
    # only valid as permutation cycles when n odd
    for s in range(n):
        if seen[s]:
            continue
        cyc = []
        x = s
        while not seen[x]:
            seen[x] = True
            cyc.append(x)
            x = (2 * x) % n
        cycles.append(cyc)
    return cycles


def eigenvalue_product_guess(n):
    """Product over nonzero doubling cycles of (prod alpha - 1), in Z[x]/(x^n-1)."""
    acc = [0] * n
    acc[0] = 1
    for cyc in doubling_cycles(n):
        if cyc == [0]:
            continue
        block = [0] * n
        block[0] = 1
        for k in cyc:
            block = poly_mul(block, alpha_poly(k, n))
        block = poly_sub_one(block)
        acc = poly_mul(acc, block)
    return acc


def char_linear_coeff(A):
    """Coefficient of t in det(A + t I), via Newton series on integer samples.

    det(A+tI) = prod (lambda_i + t). If 0 is a simple eigenvalue this coefficient
    equals the product of the nonzero eigenvalues.
    binom(t,k) has linear coefficient (-1)^{k-1}/k, so
    c_1 = sum_{k>=1} Delta^k(0) * (-1)^{k-1} / k.
    """
    n = len(A)
    vals = []
    for t in range(n + 1):
        M = [row[:] for row in A]
        for i in range(n):
            M[i][i] += t
        vals.append(bareiss_det(M))
    diffs = vals[:]
    c1 = Fraction(0)
    for k in range(1, n + 1):
        diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
        c1 += Fraction(diffs[0] * ((-1) ** (k - 1)), k)
    check(c1.denominator == 1, "nonintegral c1 %s" % c1)
    return int(c1), vals[0]


def kink_orbit(a, b, cap=200, grow=10**7):
    seen = {}
    max_seen = max(a, b)
    for t in range(cap):
        if a == b:
            return ("condense", t, a, max_seen)
        if max(a, b) > grow:
            return ("escape", t, None, max_seen)
        key = (a, b)
        if key in seen:
            return ("cycle", t - seen[key], None, max_seen)
        seen[key] = t
        a, b = b, abs(2 * a - b)
        if max(a, b) > max_seen:
            max_seen = max(a, b)
    return ("unknown", cap, None, max_seen)


def bfs_condensers(max_m: int, max_coord: int):
    """All nonnegative preimages of (m,m) with coords <= max_coord, m<=max_m."""
    found = {}
    for m in range(max_m + 1):
        q = deque([(m, m, 0)])
        seen = {(m, m)}
        while q:
            x, y, depth = q.popleft()
            if max(x, y) <= max_coord:
                prev = found.get((x, y))
                if prev is None or m < prev[0]:
                    found[(x, y)] = (m, depth)
            for nx, ny in (((x + y) // 2, x), ((x - y) // 2, x)):
                if (x + y) % 2 or (x - y) % 2:
                    # both parities match together; skip if not even sum
                    if (x + y) % 2:
                        continue
                if nx < 0 or ny < 0:
                    continue
                if max(nx, ny) > max_coord * 4 and depth > 2:
                    # allow some growth then stop
                    pass
                if nx > max_coord * 8 or ny > max_coord * 8:
                    continue
                if (nx, ny) in seen:
                    continue
                # only enqueue integer preimages; both formulas need even sum/diff
                seen.add((nx, ny))
                q.append((nx, ny, depth + 1))
    return found


def square_root_count(mul, target_idx_value_fn=None):
    pass


def count_sq_eq(mul, ident, exp_minus=None):
    """|{g: g^e = e}| for e = exp."""
    n = len(mul)
    cnt = 0
    for g in range(n):
        x = ident
        # compute g^exp
        gg = g
        e = exp_minus
        acc = ident
        base = g
        while e:
            if e & 1:
                acc = mul[acc][base]
            base = mul[base][base]
            e >>= 1
        if acc == ident:
            cnt += 1
    return cnt


def all_perms(k):
    if k == 0:
        return [()]
    out = []
    for p in all_perms(k - 1):
        for i in range(k):
            out.append(p[:i] + (k - 1,) + p[i:])
    return out


def mul_perms(elems):
    index = {p: i for i, p in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    for i, a in enumerate(elems):
        for j, b in enumerate(elems):
            mul[i][j] = index[tuple(a[b[t]] for t in range(len(a)))]
    ident = index[tuple(range(len(elems[0])))]
    return mul, ident


def q8_table():
    names = [(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (1, 2), (0, 3), (1, 3)]
    base = {
        (0, 0): (0, 0), (0, 1): (0, 1), (0, 2): (0, 2), (0, 3): (0, 3),
        (1, 0): (0, 1), (1, 1): (1, 0), (1, 2): (0, 3), (1, 3): (1, 2),
        (2, 0): (0, 2), (2, 1): (1, 3), (2, 2): (1, 0), (2, 3): (0, 1),
        (3, 0): (0, 3), (3, 1): (0, 2), (3, 2): (1, 1), (3, 3): (1, 0),
    }
    idx = {nm: i for i, nm in enumerate(names)}
    n = 8
    mul = [[0] * n for _ in range(n)]
    for i, (sa, ua) in enumerate(names):
        for j, (sb, ub) in enumerate(names):
            sg, w = base[(ua, ub)]
            mul[i][j] = idx[((sa + sb + sg) % 2, w)]
    return mul, 0


def heisenberg(p):
    elems = [(x, y, z) for x in range(p) for y in range(p) for z in range(p)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    for i, (x, y, z) in enumerate(elems):
        for j, (xp, yp, zp) in enumerate(elems):
            mul[i][j] = idx[((x + xp) % p, (y + yp) % p, (z + zp + x * yp) % p)]
    return mul, 0


def brute_scale(mul, n, budget=5_000_000):
    N = len(mul)
    h = [0] * n
    count = [0]
    bud = [budget]

    def rec(pos):
        if bud[0] <= 0:
            return
        if pos == n:
            count[0] += 1
            return
        for g in range(N):
            bud[0] -= 1
            if bud[0] <= 0:
                return
            h[pos] = g
            good = True
            for i in range(pos + 1):
                j = (2 * i) % n
                if j <= pos and h[j] != mul[h[i]][h[i]]:
                    good = False
                    break
            if good:
                rec(pos + 1)

    rec(0)
    if bud[0] <= 0:
        return -1
    return count[0]


def pred_odd(mul, ident, n):
    seen = [False] * n
    prod = 1
    parts = []
    for s in range(n):
        if seen[s]:
            continue
        x = s
        L = 0
        while not seen[x]:
            seen[x] = True
            x = (2 * x) % n
            L += 1
        c = count_sq_eq(mul, ident, (1 << L) - 1)
        parts.append((L, c))
        prod *= c
    return prod, parts


def main():
    print("=== MIX torsion vs eigenvalue product (odd n training) ===", flush=True)
    for n in (3, 5, 7, 9, 11, 13, 15):
        A = mix_matrix(n)
        tor = torsion_product(A)
        c1, det0 = char_linear_coeff(A)
        poly = eigenvalue_product_guess(n)
        # compress poly
        nz = [(i, c) for i, c in enumerate(poly) if c]
        print(
            f"n={n:3} det0={det0} torsion={tor} eig_prod_c1={c1} ratio_c1/tor={Fraction(c1, tor) if tor else None}",
            flush=True,
        )
        print(f"   freq_poly_nz={nz[:12]}{'...' if len(nz)>12 else ''} nterms={len(nz)}", flush=True)

    print("=== KINK reclass box 30 ===", flush=True)
    kinds = {"condense": 0, "escape": 0, "cycle": 0, "unknown": 0}
    prim = []
    mass_bad = []
    for a in range(31):
        for b in range(31):
            kind, steps, mass, mx = kink_orbit(a, b, cap=120, grow=10**6)
            kinds[kind] += 1
            if kind == "condense":
                g = gcd(a, b)
                if g == 0:
                    ratio = None
                else:
                    ratio = mass // g if mass % g == 0 else Fraction(mass, g)
                if g and (mass % g != 0 or (mass // g & (mass // g - 1)) != 0):
                    mass_bad.append((a, b, mass, g))
                if 0 < g <= 1 and not (a == b):
                    prim.append((a, b, steps, mass, mx))
    print("kinds", kinds, "mass_not_pow2_times_gcd", mass_bad[:10], "count_bad", len(mass_bad), flush=True)
    print("primitive off-diagonal condensers in box:", flush=True)
    for rec in prim:
        print(" ", rec, flush=True)

    print("=== BFS inverse tree m<=64 coord<=40 sample primitive ===", flush=True)
    # careful BFS
    found = {}
    for m in range(0, 65):
        q = deque([(m, m)])
        seen = {(m, m)}
        while q:
            x, y = q.popleft()
            if x <= 40 and y <= 40:
                if (x, y) not in found:
                    found[(x, y)] = m
            if (x + y) % 2:
                continue
            for nx in ((x + y) // 2, (x - y) // 2):
                ny = x
                if nx < 0 or ny < 0:
                    continue
                if nx > 400 or ny > 400:
                    continue
                if (nx, ny) in seen:
                    continue
                seen.add((nx, ny))
                q.append((nx, ny))
    # compare to forward
    mismatch = []
    for a in range(41):
        for b in range(41):
            kind, steps, mass, mx = kink_orbit(a, b, cap=80, grow=10**6)
            in_tree = (a, b) in found
            if kind == "condense" and not in_tree:
                mismatch.append(("fwd_only", a, b, mass))
            if in_tree and kind != "condense":
                mismatch.append(("tree_only", a, b, found[(a, b)], kind, mass))
            if kind == "condense" and in_tree and mass != found[(a, b)]:
                mismatch.append(("mass", a, b, mass, found[(a, b)]))
    print("tree_size_in_box", len(found), "mismatches", len(mismatch), flush=True)
    for row in mismatch[:15]:
        print(" ", row, flush=True)
    # primitive from tree with mass power of 2?
    prim_tree = []
    bad_pow = []
    for (a, b), m in sorted(found.items()):
        g = gcd(a, b)
        if g == 0:
            continue
        if m % g != 0 or (m // g & ((m // g) - 1)) != 0:
            bad_pow.append((a, b, m, g))
        if g == 1 and a != b:
            prim_tree.append((a, b, m))
    print("bad power mass", bad_pow[:12], "count", len(bad_pow), flush=True)
    print("primitive tree sample", prim_tree[:40], flush=True)

    print("=== scale-square corrected formula vs brute ===", flush=True)
    groups = {
        "S3": mul_perms([p for p in all_perms(3)]),
        "A4": mul_perms([p for p in all_perms(4) if sum(1 for i in range(4) for j in range(i+1,4) if p[i]>p[j]) % 2 == 0]),
        "Q8": q8_table(),
        "Heis3": heisenberg(3),
    }
    for name, (mul, ident) in groups.items():
        print(f"group {name} |G|={len(mul)}", flush=True)
        for n in (1, 3, 5, 7):
            pred, parts = pred_odd(mul, ident, n)
            brute = brute_scale(mul, n)
            print(f"  n={n} pred={pred} parts={parts} brute={brute} match={pred==brute}", flush=True)


if __name__ == "__main__":
    main()
