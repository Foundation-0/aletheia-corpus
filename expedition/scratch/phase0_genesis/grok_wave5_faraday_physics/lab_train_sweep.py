#!/usr/bin/env python3
"""Training-domain exact sweeps. No holdout sizes in the printed laws.

Worlds
  A. Dilation-advection matrix Phi_{a,c}(n): (Phi u)_i = a*u_{i+1} + c*u_{2i} on Z/nZ.
  B. Kink map (a,b) -> (b, |2a-b|) on nonnegative integers.
  C. Scale-square fields h: Z/nZ -> G with h(2i)=h(i)^2.
  D. Ring stress on odd n: excess half-steps along doubling.
  E. Mix operator (Lu)_i = (u_i - u_{2i}) + (u_{i+1} - u_{i-1}), torsion order.
"""
from __future__ import annotations

import json
from collections import Counter, deque
from math import gcd


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit(msg)


def v2(n: int) -> tuple[int, int]:
    n = abs(n)
    k = 0
    while n % 2 == 0 and n > 0:
        n //= 2
        k += 1
    return k, n


def bareiss_det(A: list[list[int]]) -> int:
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
                check(num % prev == 0, "bareiss division")
                M[i][j] = num // prev
            M[i][k] = 0
        prev = pivv
    return sign * M[-1][-1]


def f2_nullity(n: int, a: int, c: int) -> int:
    """Nullity over F2 of Phi with entries reduced mod 2. a,c in {0,1} typically."""
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        A[i][(i + 1) % n] ^= a & 1
        A[i][(2 * i) % n] ^= c & 1
    # row reduce
    rank = 0
    col = 0
    row = 0
    while row < n and col < n:
        piv = None
        for i in range(row, n):
            if A[i][col]:
                piv = i
                break
        if piv is None:
            col += 1
            continue
        A[row], A[piv] = A[piv], A[row]
        for i in range(n):
            if i != row and A[i][col]:
                A[i] = [A[i][j] ^ A[row][j] for j in range(n)]
        rank += 1
        row += 1
        col += 1
    return n - rank


def doubling_cycle_lengths(t: int) -> list[int]:
    """Cycle type of x |-> 2x on Z/tZ. Requires t odd so *2 is bijective."""
    check(t % 2 == 1, "even t")
    seen = [False] * t
    lens = []
    for s in range(t):
        if seen[s]:
            continue
        x = s
        L = 0
        while not seen[x]:
            seen[x] = True
            x = (2 * x) % t
            L += 1
        lens.append(L)
    return lens


def phi_matrix(n: int, a: int, c: int) -> list[list[int]]:
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][(i + 1) % n] += a
        M[i][(2 * i) % n] += c
    return M


def mix_matrix(n: int) -> list[list[int]]:
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][i] += 1
        M[i][(2 * i) % n] -= 1
        M[i][(i + 1) % n] += 1
        M[i][(i - 1) % n] -= 1
    return M


def rank_mod_p(A: list[list[int]], p: int) -> int:
    n = len(A)
    M = [[x % p for x in row] for row in A]
    rank = 0
    col = 0
    row = 0
    while row < n and col < n:
        piv = None
        for i in range(row, n):
            if M[i][col] % p != 0:
                piv = i
                break
        if piv is None:
            col += 1
            continue
        M[row], M[piv] = M[piv], M[row]
        inv = pow(int(M[row][col]), -1, p)
        for j in range(col, n):
            M[row][j] = (M[row][j] * inv) % p
        for i in range(n):
            if i != row and M[i][col] % p != 0:
                f = M[i][col]
                for j in range(col, n):
                    M[i][j] = (M[i][j] - f * M[row][j]) % p
        rank += 1
        row += 1
        col += 1
    return rank


def torsion_order_corank1(A: list[list[int]]) -> int | None:
    """If corank over Q is 1, return |coker torsion| = gcd of (n-1) minors.
    Returns None if corank is not 1. Uses that for corank 1 the gcd of maximal
    minors equals the product of the nonzero invariant factors.
    """
    n = len(A)
    # corank via mod several primes, confirm singular and rank n-1 over Q by
    # checking a prime where rank is n-1 and det=0.
    det = bareiss_det(A)
    if det != 0:
        return None  # full rank, torsion order would be |det| but corank 0
    # find some (n-1) minor nonzero
    g = 0
    # delete one row and one column
    for i in range(n):
        for j in range(n):
            minor = [row[:j] + row[j + 1 :] for r, row in enumerate(A) if r != i]
            d = bareiss_det(minor)
            g = gcd(g, d)
            if g == 1:
                return 1
    return abs(g)


def factor_int(x: int) -> list[int]:
    x = abs(x)
    if x <= 1:
        return []
    out = []
    p = 2
    while p * p <= x:
        while x % p == 0:
            out.append(p)
            x //= p
        p += 1 if p == 2 else 2
    if x > 1:
        out.append(x)
    return out


def world_a(ns: list[int]) -> dict:
    pairs = [(1, 1), (1, -1), (2, 1), (1, 0), (0, 1), (3, 2), (-2, 3), (4, -1)]
    bad = []
    rows = []
    for n in ns:
        k, t = v2(n)
        lens = doubling_cycle_lengths(t)
        for a, c in pairs:
            prod = 1
            for L in lens:
                prod *= (a ** L) + ((-1) ** (L - 1)) * (c ** L)
            if k >= 1:
                prod = -(a ** (n - t)) * prod
            d = bareiss_det(phi_matrix(n, a, c))
            if d != prod:
                bad.append({"n": n, "a": a, "c": c, "det": d, "pred": prod})
        null = f2_nullity(n, 1, 1)
        rows.append({
            "n": n,
            "k": k,
            "t": t,
            "cycles": lens,
            "n_cycles": len(lens),
            "f2_nullity_11": null,
            "f2_matches_cycles": null == len(lens),
        })
        print(
            f"A n={n:3} cycles={lens} f2null={null} match={null == len(lens)}",
            flush=True,
        )
    print(f"A det mismatches {len(bad)}", flush=True)
    for b in bad[:8]:
        print("  ", b, flush=True)
    return {"mismatches": bad, "rows": rows}


def kink_fate(a: int, b: int, cap: int = 80, grow: int = 10**9) -> tuple[str, int, int | None]:
    """Return (kind, steps, locked_mass). kind in condense/cycle/escape/unknown."""
    seen = {}
    for t in range(cap):
        if a == b:
            return ("condense", t, a)
        if max(a, b) > grow:
            return ("escape", t, None)
        key = (a, b)
        if key in seen:
            return ("cycle", t - seen[key], None)
        seen[key] = t
        a, b = b, abs(2 * a - b)
    return ("unknown", cap, None)


def world_b(box: int) -> dict:
    grid = []
    cond = []
    esc = 0
    cyc = 0
    unk = 0
    locked = Counter()
    for a in range(box + 1):
        row = []
        for b in range(box + 1):
            kind, steps, mass = kink_fate(a, b)
            if kind == "condense":
                row.append("C")
                cond.append((a, b, steps, mass))
                locked[mass] += 1
            elif kind == "escape":
                row.append(".")
                esc += 1
            elif kind == "cycle":
                row.append("Y")
                cyc += 1
            else:
                row.append("?")
                unk += 1
        grid.append("".join(row))
    print(f"B box={box} condense={len(cond)} escape={esc} exotic_cycle={cyc} unknown={unk}", flush=True)
    print("B grid rows a=0.. , cols b=0..  C=condense .=escape", flush=True)
    for a, row in enumerate(grid[: min(25, box + 1)]):
        print(f"{a:3} {row[:40]}", flush=True)
    # feature probe on condensing vs escaping, gcd-reduced, a,b<=box
    def feats(a: int, b: int) -> dict:
        g = gcd(a, b)
        return {
            "g": g,
            "sum_mod_3": (a + b) % 3,
            "diff_mod_3": (a - b) % 3,
            "v2_sum": v2(a + b)[0] if a + b else 99,
            "v2_diff": v2(a - b)[0] if a != b else 99,
            "v2_2a_b": v2(2 * a - b)[0] if 2 * a != b else 99,
            "odd_a": v2(a)[1] if a else 0,
            "odd_b": v2(b)[1] if b else 0,
        }

    # print every condensing pair with a<=b<=24 and gcd in 1.. 
    small = [(a, b, s, m) for a, b, s, m in cond if a <= 24 and b <= 24]
    print("B small condensers (a,b,steps,mass)", flush=True)
    for rec in small:
        print(" ", rec, feats(rec[0], rec[1]), flush=True)
    return {
        "box": box,
        "n_condense": len(cond),
        "n_escape": esc,
        "n_exotic_cycle": cyc,
        "n_unknown": unk,
        "condensers": cond,
    }


def mul_perms(elems: list[tuple[int, ...]]):
    index = {p: i for i, p in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    for i, a in enumerate(elems):
        for j, b in enumerate(elems):
            mul[i][j] = index[tuple(a[b[k]] for k in range(len(a)))]
    ident = index[tuple(range(len(elems[0])))]
    return mul, ident


def all_perms(k: int) -> list[tuple[int, ...]]:
    if k == 0:
        return [()]
    out = []
    for p in all_perms(k - 1):
        for i in range(k):
            out.append(p[:i] + (k - 1,) + p[i:])
    return out


def s3_elems():
    return [p for p in all_perms(3) ]


def a4_elems():
    def even(p):
        inv = 0
        for i in range(len(p)):
            for j in range(i + 1, len(p)):
                if p[i] > p[j]:
                    inv += 1
        return inv % 2 == 0
    return [p for p in all_perms(4) if even(p)]


def q8_table():
    """Q8 = {±1, ±i, ±j, ±k}. Indices 0..7: 1,-1,i,-i,j,-j,k,-k."""
    # multiplication table by rules
    # encode as pairs (s, u) s in {0,1} sign, u in {0,1,2,3} for 1,i,j,k
    names = [(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (1, 2), (0, 3), (1, 3)]
    # basis product u*v -> (sign, w)
    # 1*x=x, i*i=-1, j*j=-1, k*k=-1, i*j=k, j*i=-k, j*k=i, k*j=-i, k*i=j, i*k=-j
    base = {
        (0, 0): (0, 0),
        (0, 1): (0, 1),
        (0, 2): (0, 2),
        (0, 3): (0, 3),
        (1, 0): (0, 1),
        (1, 1): (1, 0),
        (1, 2): (0, 3),
        (1, 3): (1, 2),
        (2, 0): (0, 2),
        (2, 1): (1, 3),
        (2, 2): (1, 0),
        (2, 3): (0, 1),
        (3, 0): (0, 3),
        (3, 1): (0, 2),
        (3, 2): (1, 1),
        (3, 3): (1, 0),
    }
    idx = {nm: i for i, nm in enumerate(names)}
    n = 8
    mul = [[0] * n for _ in range(n)]
    for i, (sa, ua) in enumerate(names):
        for j, (sb, ub) in enumerate(names):
            sg, w = base[(ua, ub)]
            s = (sa + sb + sg) % 2
            mul[i][j] = idx[(s, w)]
    return mul, 0


def heisenberg(p: int):
    """Upper-triangular 3x3 over F_p with ones on the diagonal. Order p^3.
    Element (x,y,z) means [[1,x,z],[0,1,y],[0,0,1]].
    Product (x,y,z)*(x',y',z') = (x+x', y+y', z+z'+x*y').
    """
    elems = [(x, y, z) for x in range(p) for y in range(p) for z in range(p)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    for i, (x, y, z) in enumerate(elems):
        for j, (xp, yp, zp) in enumerate(elems):
            mul[i][j] = idx[((x + xp) % p, (y + yp) % p, (z + zp + x * yp) % p)]
    return mul, 0


def borel(p: int):
    """Invertible upper-triangular 2x2 over F_p: [[a,b],[0,d]] a,d != 0. Order (p-1)^2 * p."""
    elems = [(a, b, d) for a in range(1, p) for d in range(1, p) for b in range(p)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mul = [[0] * n for _ in range(n)]
    for i, (a, b, d) in enumerate(elems):
        for j, (ap, bp, dp) in enumerate(elems):
            mul[i][j] = idx[((a * ap) % p, (a * bp + b * dp) % p, (d * dp) % p)]
    return mul, idx[(1, 0, 1)]


def count_power(mul, ident: int, exp: int) -> int:
    n = len(mul)
    cnt = 0
    for g in range(n):
        x = ident
        for _ in range(exp):
            x = mul[x][g]
        # x = g^exp; we need g^exp = g, i.e. g^exp * g^{-1} = e, but easier: g^exp == g
        if x == g:
            cnt += 1
    return cnt


def brute_scale_square(mul, n: int) -> int:
    """Full enumeration with pruning. Returns -1 if aborted."""
    N = len(mul)
    if N ** n > 3_000_000 and n > 4:
        # still try DFS with early checks; bail if node budget exceeded
        pass
    h = [0] * n
    count = [0]
    budget = [2_000_000]

    def rec(pos: int) -> None:
        if budget[0] <= 0:
            return
        if pos == n:
            count[0] += 1
            return
        for g in range(N):
            budget[0] -= 1
            if budget[0] <= 0:
                return
            h[pos] = g
            good = True
            for i in range(n):
                j = (2 * i) % n
                if i <= pos and j <= pos and (i == pos or j == pos):
                    if h[j] != mul[h[i]][h[i]]:
                        good = False
                        break
            if good:
                rec(pos + 1)

    rec(0)
    if budget[0] <= 0:
        return -1
    return count[0]


def product_prediction_odd(mul, ident: int, n: int) -> int:
    check(n % 2 == 1, "odd")
    lens = doubling_cycle_lengths(n)
    prod = 1
    for L in lens:
        prod *= count_power(mul, ident, (1 << L) - 1)
    return prod


def world_c() -> dict:
    groups = {
        "S3": mul_perms(s3_elems()),
        "A4": mul_perms(a4_elems()),
        "Q8": q8_table(),
        "Heis3": heisenberg(3),
    }
    # training odd n and small even n
    odds = [1, 3, 5, 7]
    evens = [2, 4, 6]
    report = {}
    for name, (mul, ident) in groups.items():
        report[name] = {"order": len(mul), "odd": {}, "even": {}}
        print(f"C group {name} order {len(mul)}", flush=True)
        for n in odds:
            pred = product_prediction_odd(mul, ident, n)
            brute = brute_scale_square(mul, n)
            ok = brute == pred
            report[name]["odd"][n] = {"pred": pred, "brute": brute, "match": ok}
            print(f"  odd n={n} pred={pred} brute={brute} match={ok}", flush=True)
        for n in evens:
            brute = brute_scale_square(mul, n)
            report[name]["even"][n] = {"brute": brute}
            print(f"  even n={n} brute={brute}", flush=True)
    return report


def ring_step(u: list[int]) -> list[int]:
    n = len(u)
    check(n % 2 == 1, "odd n")
    inv = pow(2, -1, n)
    delta = [0] * n
    for i in range(n):
        d = u[i] - u[(2 * i) % n]
        if d > 0:
            delta[i] = d // 2
    v = u[:]
    for i in range(n):
        v[i] -= delta[i]
        parent = (i * inv) % n
        v[i] += delta[parent]
    return v


def world_d(ns: list[int], H: int) -> dict:
    out = {}
    for n in ns:
        if H ** n > 20000:
            print(f"D skip n={n} H={H}", flush=True)
            continue
        tau = Counter()
        sum_bad = 0
        not_fixed_after = 0
        total = H ** n
        for k in range(total):
            u = []
            x = k
            for _ in range(n):
                u.append(x % H)
                x //= H
            s0 = sum(u)
            v = ring_step(u)
            if sum(v) != s0:
                sum_bad += 1
            w = ring_step(v)
            if v == u:
                tau[0] += 1
            elif w == v:
                tau[1] += 1
            else:
                # keep going a little
                cur = w
                hit = None
                for t in range(2, 8):
                    nxt = ring_step(cur)
                    if nxt == cur:
                        hit = t
                        break
                    cur = nxt
                if hit is None:
                    tau["long"] += 1
                    not_fixed_after += 1
                else:
                    tau[hit] += 1
        out[n] = {"tau": dict(tau), "sum_bad": sum_bad, "states": total}
        print(f"D n={n} H={H} tau={dict(tau)} sum_bad={sum_bad}", flush=True)
    return out


def world_e(ns: list[int]) -> dict:
    out = {}
    for n in ns:
        A = mix_matrix(n)
        det = bareiss_det(A)
        # rank mod a few primes
        ranks = {p: rank_mod_p(A, p) for p in (2, 3, 5, 7)}
        tor = None
        if det == 0 and all(r == n - 1 or r == n for r in (ranks[2],)):
            # compute torsion only if some prime sees rank n-1
            if any(r == n - 1 for r in ranks.values()):
                tor = torsion_order_corank1(A)
        out[n] = {
            "det": det,
            "ranks": ranks,
            "torsion_order": tor,
            "factors": factor_int(tor) if tor else None,
        }
        print(
            f"E n={n:3} det={det} ranks={ranks} torsion={tor} fac={out[n]['factors']}",
            flush=True,
        )
    return out


def self_test() -> None:
    check(bareiss_det([[1, 2], [3, 4]]) == -2, "det 2x2")
    check(bareiss_det([[2, 0], [0, 3]]) == 6, "det diag")
    check(bareiss_det([[1, 1], [1, 1]]) == 0, "det singular")
    check(bareiss_det([[0, 1], [1, 0]]) == -1, "det swap")
    # known: shift permutation det sign
    # 3-cycle (0->1->2->0) is even? A 3-cycle is even, det of perm matrix is +1? 
    # permutation i -> i+1 sends basis e_i to e_{i-1}? Our matrix has column action.
    print("self-test ok", flush=True)


def main() -> None:
    self_test()
    report = {}
    print("=== A dilation-advection ===", flush=True)
    report["A"] = world_a([1, 3, 5, 7, 9, 15, 21, 2, 4, 6, 8, 10, 12, 14, 16])
    print("=== B kink ===", flush=True)
    report["B"] = world_b(24)
    # store condensers as lists
    report["B"]["condensers"] = [list(t) for t in report["B"]["condensers"]]
    print("=== C scale-square ===", flush=True)
    report["C"] = world_c()
    print("=== D ring ===", flush=True)
    report["D"] = world_d([3, 5, 7, 9], 3)
    print("=== E mix torsion ===", flush=True)
    report["E"] = world_e([3, 5, 7, 9, 11, 13, 15])
    with open("lab_train_receipts.json", "w") as f:
        json.dump(report, f)
    print("wrote lab_train_receipts.json", flush=True)


if __name__ == "__main__":
    main()
