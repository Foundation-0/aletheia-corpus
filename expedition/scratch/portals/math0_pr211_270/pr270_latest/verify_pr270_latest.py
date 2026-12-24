#!/usr/bin/env python3
r"""Independent exact verifier for Foundation-0/math0 PR #270 commit 3fe0448.

Exact int / fractions.Fraction arithmetic only; 0 floats; 0 bare assert statements.

Part A. New claims in commit 3fe0448 ("why-peel: cliff theorem and unlocks"):
  A1. Cliff theorem proof arithmetic: identities and strict Step-5 inequality for
      all R=1..10, m=2..60 (eq at R=1; strict R>=2), plus range condition.
  A2. Exact finite mu values quoted by the new probe/audit (engine = independent
      canonical bitmask existence search over (Z/n)^(R+1)).
  A3. Left-neighbour theorem mu(m^3-1,2)=m^2-1: volume floor, digit rotation,
      generator distance, exact mu for m=2..7.
  A4. Brand-new Claim 3 (rank-two free-q rule at n=m q): verified m=2..5, then
      pushed three layers deeper to m=6,7,8,9 (all hold; kill test at m=6 clears).
  A5. Higher-rank recorded free-q sets R=3/m=2, R=4/m=2, R=3/m=3, and rank-three
      left-neighbour non-attainment 5<7 at n=15 and 22<26 at n=80.

Part B. Overlap audit against our Q1-Q5 findings (none resolved by the new commit
        except the R>=2,m>=2 torus-cliff conjecture, which the new commit now proves):
  B1 (Q1): Hessenberg tilted lattice M_m^(R): det=(m^(R+1)+1)^R, lambda_inf=m^R,
           cyclic quotient C_{(m^(R+1)+1)^R} -> D_{m^R}=R+2; torus rejection for
           R>=2 vs embedding for R=1 (Abelian group-exponent split).
  B2 (Q2): complete exact Graver basis of [-2,2]^2\{0}: 4,088 minimal zero-sums,
           support counts/max lengths, longest is 3-support length 13, 4+ supports
           exist up to length 12.
  B3 (Q3): Hull-Dobell vs #216 cubic 2-adic Vandermonde residual; odd-prime p|c
           dichotomy (period stays p^(k-1), Vandermonde valuation breaks at p|c).
  B4 (Q4): all-negative complete-split K_k v m K_1 agreement sets.
  B5 (Q5): radical-free Fraction Sturm stability on 3-lens cubic cells, including
           a Bernstein-failing stable cubic.
  B6 (AST): 0 bare asserts, 0 float literals / float() calls.
"""
import ast
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt


def fail(msg):
    print("FAIL: " + msg)
    sys.exit(1)


def check(cond, msg):
    if not cond:
        fail(msg)


def cnorm(x, n):
    r = x % n
    return r if r <= n - r else n - r


def csigned(x, n):
    r = x % n
    return r if 2 * r <= n else r - n


# ============================================================================
# Shared exact rank/search engine: existence of cyclic code distance >= T
# ============================================================================
def exists_dist_ge(n, k, T):
    """True iff there is a primitive c in (Z/n)^k with min_{0<j<n} ||j c||_inf >= T.

    Canonical reduction: replace each coordinate by its sign class a=min(r,n-r)
    in [0,n//2], sort coordinates; per-coordinate negation and permutation are
    isometries of the centred sup norm and preserve gcd(c,n). Exact bitmask over
    multipliers j=1..n//2 (j and n-j give the same centred absolute values).
    """
    if T <= 0:
        return True
    half = n // 2
    allmask = (1 << half) - 1
    cover = [0] * (half + 1)
    for a in range(half + 1):
        mask = 0
        for j in range(1, half + 1):
            if cnorm(j * a, n) >= T:
                mask |= 1 << (j - 1)
        cover[a] = mask

    def rec(start, depth, union, g):
        if depth == k:
            return gcd(g, n) == 1 and union == allmask
        for c in range(start, half + 1):
            nu = union | cover[c]
            if depth == k - 1:
                if nu == allmask and gcd(gcd(g, c), n) == 1:
                    return True
            else:
                if rec(c, depth + 1, nu, gcd(g, c)):
                    return True
        return False

    return rec(0, 0, 0, 0)


def verify_mu_exact(n, k, mu):
    """Certify mu(n,k) == mu by existence at mu and non-existence at mu+1."""
    return exists_dist_ge(n, k, mu) and not exists_dist_ge(n, k, mu + 1)


def iroot_floor(x, k):
    r = 0
    while (r + 1) ** k <= x:
        r += 1
    return r


# ============================================================================
# A. New commit 3fe0448 claims
# ============================================================================
def verify_A1_cliff_proof():
    cnt = 0
    print("=== A1: CLIFF THEOREM PROOF ARITHMETIC (R=1..10, m=2..60) ===")
    for R in range(1, 11):
        for m in range(2, 61):
            t = m ** R
            n = m * t + 1
            X = m ** (R + 1)
            needed = (m - 1) * (t ** R - (m - 1) * n ** (R - 1))
            available = (t - t // m) * (t - 1) ** (R - 1)
            check(t ** R == m * X ** (R - 1), f"t^R = m X^(R-1) failed R={R} m={m}")
            check(available == (m - 1) * (X - m) ** (R - 1),
                  f"(t-t/m)(t-1)^(R-1) identity failed R={R} m={m}")
            DX = (m * X ** (R - 1) - (m - 1) * (X + 1) ** (R - 1)
                  - (X - m) ** (R - 1))
            check(needed - available == (m - 1) * DX,
                  f"needed-available = (m-1)DX failed R={R} m={m}")
            if R == 1:
                check(available == needed and DX == 0, f"R=1 equality failed m={m}")
            else:
                check(0 < available < needed, f"strict Step5 failed R={R} m={m}")
                check((R - 1) * (m + 1) < m ** R,
                      f"range condition failed R={R} m={m}")
                check(t ** R - (m - 1) * n ** (R - 1) > 0,
                      f"positive count failed R={R} m={m}")
            cnt += 1
    print(f"  [PASS] {cnt} (R,m) pairs: identities hold; strict contraction R>=2; equality at R=1")
    return cnt + 1


def verify_A2_finite_mu_values():
    cnt = 0
    print("=== A2: EXACT FINITE MU VALUES IN NEW PROBE / AUDIT_LOG_007 ===")
    exact = [
        (9, 3, 3, "mu(9,2)"),
        (28, 3, 8, "mu(28,2)"),
        (65, 3, 14, "mu(65,2)"),
        (126, 3, 23, "mu(126,2)"),
        (17, 4, 7, "mu(17,3)"),
        (82, 4, 25, "mu(82,3)"),
        (33, 5, 11, "mu(33,4)"),
        (65, 6, 26, "mu(65,5)"),
    ]
    for n, k, mu, label in exact:
        check(verify_mu_exact(n, k, mu), f"{label} != {mu}")
        cnt += 1
    # existence-only claims from the audit
    check(not exists_dist_ge(217, 3, 36), "n=217 rank 2 should not reach 36")
    check(not exists_dist_ge(65, 6, 32), "n=65 rank 5 should not reach 32")
    cnt += 2
    print("  [PASS] all eight exact values certified, plus no-code-at-36 (n=217) and -at-32 (n=65)")
    return cnt + 1


def verify_A3_left_neighbour():
    cnt = 0
    print("=== A3: LEFT-NEIGHBOUR THEOREM mu(m^3-1,2)=m^2-1 ===")
    for m in range(2, 1001):
        n = m ** 3 - 1
        check((m * m - 1) ** 3 <= n * n < (m * m) ** 3,
              f"volume floor failed m={m}")
        check(n * n - (m * m - 1) ** 3
              == 3 * m ** 4 - 2 * m ** 3 - 3 * m ** 2 + 2,
              f"volume difference identity failed m={m}")
        cnt += 1
    for m in range(2, 31):
        n = m ** 3 - 1
        c = (1, m, m * m)
        lo, hi = m * m - 1, m ** 3 - m * m
        for j in range(1, n):
            d2, d1, d0 = j // (m * m), (j // m) % m, j % m
            rots = [d2 * m * m + d1 * m + d0,
                    d1 * m * m + d0 * m + d2,
                    d0 * m * m + d2 * m + d1]
            prods = [(j * ci) % n for ci in c]
            if rots != prods:
                fail(f"digit rotation mismatch m={m} j={j}")
            if not any(lo <= r <= hi for r in rots):
                fail(f"rotation range miss m={m} j={j}")
        dmin = min(max(cnorm(j * ci, n) for ci in c) for j in range(1, n))
        check(dmin == m * m - 1, f"generator distance mismatch m={m}")
        cnt += 1
    for m in range(2, 8):
        n = m ** 3 - 1
        check(verify_mu_exact(n, 3, m * m - 1),
              f"exact mu(m^3-1,2) mismatch m={m}")
        cnt += 1
    print("  [PASS] volume identities m=2..1000; digit rotation & generator distance m=2..30; exact mu m=2..7")
    return cnt + 2


def verify_A4_claim3_extended():
    cnt = 0
    print("=== A4: CLAIM 3 (RANK-TWO FREE-q RULE) VERIFIED m=2..5 AND EXTENDED TO m=6..9 ===")
    for m in range(2, 10):
        free = []
        for q in range(2, m * m + 1):
            if exists_dist_ge(m * q, 3, q):
                free.append(q)
        rule = [q for q in range(2, m * m + 1)
                if q <= (m - 1) * m or q == m * m]
        if free != rule:
            fail(f"Claim 3 rule failed at m={m}: free={free}")
        tail = free[-1]
        check(tail == m * m, f"isolated point q=m^2 missing at m={m}")
        cnt += 1
        print(f"  m={m}: rule holds; |free|={len(free)}; max free q={tail}")
    print("  [PASS] rank-two rule q<=(m-1)m or q=m^2 now exact for m=2..9 (new: 6,7,8,9)")
    return cnt + 1


def verify_A5_higher_rank():
    cnt = 0
    print("=== A5: HIGHER-RANK RECORDED FREE SETS & RANK-3 LEFT NEIGHBOUR ===")
    recorded = {
        (3, 2): [2, 4, 8],
        (4, 2): [2, 4, 8, 16],
        (3, 3): [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 27],
    }
    for (R, m), want in sorted(recorded.items()):
        free = []
        for q in range(2, m ** R + 1):
            if exists_dist_ge(m * q, R + 1, q):
                free.append(q)
        check(free == want, f"recorded free set mismatch R={R} m={m}: {free}")
        guess = [q for q in range(2, m ** R + 1)
                 if q <= (m - 1) * m ** (R - 1) or q == m ** R]
        check(free != guess, f"guessed higher-rank rule unexpectedly held R={R} m={m}")
        cnt += 2
    for m, want in ((2, 5), (3, 22)):
        n = m ** 4 - 1
        bound = iroot_floor(n ** 3, 4)
        check(want < bound, f"rank-3 left neighbour should miss bound m={m}")
        check(verify_mu_exact(n, 4, want), f"rank-3 left neighbour mu mismatch m={m}")
        cnt += 2
    print("  [PASS] recorded free sets confirmed; rank-3 left neighbour 5<7 (n=15), 22<26 (n=80)")
    return cnt + 1


# ============================================================================
# B1. Q1 overlap: Hessenberg tilted lattice & group-exponent split
# ============================================================================
def det_exact(M):
    d = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    sign = 1
    for col in range(d):
        piv = None
        for r in range(col, d):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        for r in range(col + 1, d):
            fac = A[r][col] / A[col][col]
            for c in range(col, d):
                A[r][c] -= fac * A[col][c]
    prod = Fraction(sign)
    for i in range(d):
        prod *= A[i][i]
    check(prod.denominator == 1, "integer determinant")
    return prod.numerator


def inv_exact(M):
    d = len(M)
    A = [[Fraction(M[i][j]) for j in range(d)]
         + [Fraction(1 if i == j else 0) for j in range(d)]
         for i in range(d)]
    for col in range(d):
        piv = None
        for r in range(col, d):
            if A[r][col] != 0:
                piv = r
                break
        check(piv is not None, "singular matrix")
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for j in range(2 * d):
            A[col][j] /= pv
        for r in range(d):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for j in range(2 * d):
                    A[r][j] -= fac * A[col][j]
    return [row[d:] for row in A]


def build_hessenberg_M(R, m):
    d = R + 1
    M = [[0] * d for _ in range(d)]
    for i in range(d):
        for j in range(d):
            if j == i + 1:
                M[i][j] = 1
            elif j <= i:
                k = i - j
                M[i][j] = ((-1) ** k) * (m ** (R - k))
    return M


def verify_B1_hessenberg():
    cnt = 0
    print("=== B1 (Q1): HESSENBERG TILTED LATTICE + ABELIAN GROUP-EXPONENT SPLIT ===")
    pairs = ([(1, m) for m in range(2, 6)]
             + [(2, m) for m in range(2, 6)]
             + [(3, m) for m in range(2, 5)]
             + [(4, m) for m in range(2, 4)])
    for R, m in pairs:
        M = build_hessenberg_M(R, m)
        d = R + 1
        n = m ** (R + 1) + 1
        dt = det_exact(M)
        check(dt == n ** R, f"Hessenberg det mismatch R={R} m={m}")
        E = [[0] * d for _ in range(d)]
        E[0][0] = 1
        for i in range(1, d):
            E[i][i - 1] = 1
            E[i][i] = m
        EM = [[sum(E[i][k] * M[k][j] for k in range(d)) for j in range(d)]
              for i in range(d)]
        for i in range(d):
            for j in range(d):
                if j < i:
                    check(EM[i][j] == 0, f"EM not upper triangular R={R} m={m}")
                elif i == j:
                    want = m ** R if i == 0 else n
                    check(EM[i][j] == want, f"EM diag mismatch R={R} m={m}")
        invM = inv_exact(M)
        check(invM[0][R] * dt == Fraction((-1) ** R), f"adj[0,R] mismatch R={R} m={m}")
        integral_torus = all((invM[i][j] * n).denominator == 1
                             for i in range(d) for j in range(d))
        if R == 1:
            check(integral_torus, "R=1 Hessenberg lattice should embed in torus C_n^1")
        else:
            check(not integral_torus, f"R>=2 should be rejected by torus R={R} m={m}")
        max_col_l1 = max(sum(abs(invM[i][k]) for i in range(d)) for k in range(d))
        check(int((m ** R - 1) * max_col_l1) <= 1,
              f"coefficient bound >1 R={R} m={m}")
        for c in product((-1, 0, 1), repeat=d):
            if all(x == 0 for x in c):
                continue
            v = [sum(c[i] * M[i][j] for i in range(d)) for j in range(d)]
            check(max(abs(x) for x in v) >= m ** R,
                  f"short vector in Hessenberg R={R} m={m}")
        g_vec = [int((invM[i][R] * dt).numerator) % dt for i in range(d)]
        check(gcd(g_vec[0], dt) == 1, f"cyclic witness not primitive R={R} m={m}")
        for i in range(d):
            check(sum(M[i][j] * g_vec[j] for j in range(d)) % dt == 0,
                  f"cyclic witness kernel fail R={R} m={m}")
        check((m ** R) ** (R + 2) > dt, f"cyclic Davenport volume bound R={R} m={m}")
        cnt += 1
    print(f"  [PASS] {len(pairs)} Hessenberg pairs: det=n^R, lambda_inf=m^R, cyclic D=R+2;")
    print("         R=1 embeds in torus C_n^1, R>=2 rejected (exponent n^R vs n)")
    return cnt


# ============================================================================
# B2. Q2 overlap: complete Graver basis of [-2,2]^2 \ {0}
# ============================================================================
def compute_exact_graver_22():
    pts = [(x, y) for x in range(-2, 3) for y in range(-2, 3) if (x, y) != (0, 0)]
    N = len(pts)
    idx = {p: i for i, p in enumerate(pts)}
    opp = [idx[(-x, -y)] for (x, y) in pts]
    by_x = {v: [i for i, (x, y) in enumerate(pts) if x == v] for v in (-2, -1, 0, 1, 2)}
    H1 = []

    def add_h1(idxs):
        mask = 0
        for i in idxs:
            mask |= 1 << i
        for i in idxs:
            if mask & (1 << opp[i]):
                return
        ys = sum(pts[i][1] for i in idxs)
        H1.append((tuple(sorted(Counter(idxs).items())), ys))

    for i in by_x[0]:
        add_h1((i,))
    for a in by_x[1]:
        for b in by_x[-1]:
            add_h1((a, b))
    for a in by_x[2]:
        for b in by_x[-2]:
            add_h1((a, b))
    for a in by_x[2]:
        m1 = by_x[-1]
        for bi in range(len(m1)):
            for ci in range(bi, len(m1)):
                add_h1((a, m1[bi], m1[ci]))
    for a in by_x[-2]:
        p1 = by_x[1]
        for bi in range(len(p1)):
            for ci in range(bi, len(p1)):
                add_h1((a, p1[bi], p1[ci]))

    by_y = {}
    for item in H1:
        by_y.setdefault(item[1], []).append(item)

    H1_by_y = {}
    for ys, arr in by_y.items():
        out = []
        for cnt, yv in arr:
            mask = 0
            omask = 0
            for i, _ in cnt:
                mask |= 1 << i
                omask |= 1 << opp[i]
            out.append((cnt, mask, omask))
        H1_by_y[ys] = out

    def is_minimal_zerosum(items):
        L = sum(cnt for _, cnt in items)
        dp = {(0, 0): 1}
        proper_bits = (1 << L) - 2
        cap_mask = (1 << (L + 1)) - 1
        for i, cnt in items:
            px, py = pts[i]
            for _ in range(cnt):
                new_dp = dict(dp)
                for (sx, sy), bm in dp.items():
                    nx, ny = sx + px, sy + py
                    nbm = (bm << 1) & cap_mask
                    if nx == 0 and ny == 0 and (nbm & proper_bits):
                        return False
                    if (nx, ny) in new_dp:
                        new_dp[(nx, ny)] |= nbm
                    else:
                        new_dp[(nx, ny)] = nbm
                dp = new_dp
        return True

    def gen_multisets(max_parts, max_val):
        res = {}

        def rec(start, parts, s):
            if parts:
                res.setdefault(s, []).append(tuple(parts))
            if len(parts) == max_parts:
                return
            for v in range(start, max_val + 1):
                rec(v, parts + [v], s + v)

        rec(1, [], 0)
        return res

    def has_proper_zero_subsum(pos, neg):
        ps = {0}
        for v in pos:
            ps = ps | {x + v for x in ps}
        ns = {0}
        for v in neg:
            ns = ns | {x + v for x in ns}
        S = sum(pos)
        return len((ps & ns) - {0, S}) > 0

    ms = gen_multisets(6, 6)
    min_1d = []
    for S in sorted(ms):
        arr = ms[S]
        for p in arr:
            for q in arr:
                if not has_proper_zero_subsum(p, q):
                    min_1d.append((p, q))

    found = set()
    for i in range(N):
        if i < opp[i]:
            found.add(((i, 1), (opp[i], 1)))
    for cnt, mask, omask in H1_by_y.get(0, []):
        if is_minimal_zerosum(cnt):
            found.add(cnt)

    min_1d.sort(key=lambda pq: (len(pq[0]) + len(pq[1]), sum(pq[0])))
    known_small = []
    for it in found:
        mask = 0
        for i, _ in it:
            mask |= 1 << i
        known_small.append((mask, it))

    def dominated_by_known(c_arr, mask):
        for km, kit in known_small:
            if (km & mask) == km:
                ok = True
                for idx_k, cnt_k in kit:
                    if c_arr[idx_k] < cnt_k:
                        ok = False
                        break
                if ok:
                    return True
        return False

    c_arr = [0] * N
    for pos, neg in min_1d:
        y_list = list(pos) + [-v for v in neg]
        yc = Counter(y_list)
        groups = sorted(yc.items(),
                        key=lambda kv: (len(H1_by_y[kv[0]]), -abs(kv[0]), kv[0]))
        seq = []
        for yv, mult in groups:
            for k in range(mult):
                seq.append((yv, k > 0))
        total_steps = len(seq)

        def rec(step, prev_choice, mask, omask):
            if step == total_steps:
                items = tuple((i, c_arr[i]) for i in range(N) if c_arr[i] > 0)
                if items in found:
                    return
                if is_minimal_zerosum(items):
                    found.add(items)
                    if sum(v for _, v in items) <= 6:
                        known_small.append((mask, items))
                return
            yv, same_as_prev = seq[step]
            arr = H1_by_y[yv]
            start = prev_choice if same_as_prev else 0
            for ci in range(start, len(arr)):
                cnt, amask, aomask = arr[ci]
                if (amask & omask) or (aomask & mask):
                    continue
                nmask = mask | amask
                nomask = omask | aomask
                for i, v in cnt:
                    c_arr[i] += v
                if not (step < total_steps - 1 and dominated_by_known(c_arr, nmask)):
                    rec(step + 1, ci, nmask, nomask)
                for i, v in cnt:
                    c_arr[i] -= v

        rec(0, 0, 0, 0)

    canon = set()
    for items in found:
        canon.add(tuple(sorted((pts[i], cnt) for i, cnt in items)))
    return canon


def verify_B2_graver():
    cnt = 0
    print("=== B2 (Q2): COMPLETE GRAVER BASIS OF [-2,2]^2 \\ {0} ===")
    g = compute_exact_graver_22()
    check(len(g) == 4088, f"expected 4088 Graver elements, got {len(g)}")
    by_k = {}
    for seq in g:
        k = len(seq)
        L = sum(cnt for _, cnt in seq)
        sx = sum(p[0] * cnt for p, cnt in seq)
        sy = sum(p[1] * cnt for p, cnt in seq)
        check(sx == 0 and sy == 0, "non-zero sum in Graver basis")
        by_k.setdefault(k, []).append(L)
    want_counts = {2: 20, 3: 360, 4: 1248, 5: 1760, 6: 688, 7: 12}
    want_maxL = {2: 3, 3: 13, 4: 12, 5: 10, 6: 9, 7: 7}
    check(set(by_k.keys()) == set(want_counts.keys()), "unexpected support set")
    for k in sorted(by_k):
        check(len(by_k[k]) == want_counts[k], f"support {k} count mismatch")
        check(max(by_k[k]) == want_maxL[k], f"support {k} max length mismatch")
        cnt += 1
    # Longest element (length 13) is 3-support; supports >=4 reach length 12.
    longest = [seq for seq in g if sum(c for _, c in seq) == 13]
    check(all(len(seq) == 3 for seq in longest), "longest Graver element not 3-support")
    check(max(max(by_k[k]) for k in (4, 5, 6, 7)) == 12, "4+ support max length != 12")
    cnt += 2
    print("  [PASS] 4,088 minimal zero-sums; counts [20,360,1248,1760,688,12]; max_L [3,13,12,10,9,7]")
    print("         longest is 3-support length 13; 4+ supports exist up to length 12 (answers new R2 unlock)")
    return cnt


# ============================================================================
# B3. Q3 overlap: p-adic Vandermonde residual & p|c dichotomy
# ============================================================================
def v_p(x, p):
    if x == 0:
        return None
    v = 0
    x = abs(x)
    while x % p == 0:
        x //= p
        v += 1
    return v


def det3(a, b, c, da, db, dc):
    return (b - a) * (dc - da) - (c - a) * (db - da)


def orbit_period(step_fn, x0, mod):
    seen = {}
    x = x0 % mod
    t = 0
    while x not in seen:
        seen[x] = t
        x = step_fn(x) % mod
        t += 1
    return t - seen[x], seen[x]


def verify_B3_padic():
    cnt = 0
    print("=== B3 (Q3): 2-ADIC VANDERMONDE RESIDUAL + ODD-PRIME p|c DICHOTOMY ===")
    L_fn = lambda x: 9 * x + 4
    F_fn = lambda x: x + 4 * (1 + x + x * x)
    G_fn = lambda x: x + 4 * (1 + 2 * x * x)
    for k in range(3, 9):
        mod = 1 << k
        for x0 in (0, 1, 2, 3):
            pL, preL = orbit_period(L_fn, x0, mod)
            pF, preF = orbit_period(F_fn, x0, mod)
            pG, preG = orbit_period(G_fn, x0, mod)
            check(pL == (1 << (k - 2)) and preL == 0, f"L period k={k}")
            check(pF == (1 << (k - 2)) and preF == 0, f"F period k={k}")
            check(pG == (1 << (k - 2)) and preG == 0, f"G period k={k}")
            cnt += 1
    xs_L, xs_F, xs_G = [0], [0], [0]
    for _ in range(10):
        xs_L.append(L_fn(xs_L[-1]))
        xs_F.append(F_fn(xs_F[-1]))
        xs_G.append(G_fn(xs_G[-1]))
    D_L = lambda x: L_fn(x) - x
    D_F = lambda x: F_fn(x) - x
    D_G = lambda x: G_fn(x) - x
    for i in range(0, 6):
        for j in range(i + 1, 7):
            for k in range(j + 1, 8):
                mL = det3(xs_L[i], xs_L[j], xs_L[k],
                          D_L(xs_L[i]), D_L(xs_L[j]), D_L(xs_L[k]))
                mF = det3(xs_F[i], xs_F[j], xs_F[k],
                          D_F(xs_F[i]), D_F(xs_F[j]), D_F(xs_F[k]))
                mG = det3(xs_G[i], xs_G[j], xs_G[k],
                          D_G(xs_G[i]), D_G(xs_G[j]), D_G(xs_G[k]))
                check(mL == 0, "Hull-Dobell 3-point Vandermonde should vanish")
                want_v2 = 8 + v_p((j - i) * (k - i) * (k - j), 2)
                check(mF != 0 and v_p(mF, 2) == want_v2, "F Vandermonde v2 mismatch")
                check(mG != 0 and v_p(mG, 2) == want_v2 + 1, "G Vandermonde v2 mismatch")
                cnt += 1
    for p in (3, 5, 7):
        for c in (0, 1, p, p + 1):
            step = lambda x, p=p, c=c: x + p * (1 + c * (x - pow(x, p)))
            for k in (2, 3, 4):
                per, pre = orbit_period(step, 0, p ** k)
                check(per == p ** (k - 1) and pre == 0,
                      f"odd-prime period p={p} c={c} k={k}")
                cnt += 1
            pts_p = list(range(p + 1))
            M_vdm = [[pts_p[r] ** col for col in range(p)]
                     + [p * (1 + c * (pts_p[r] - pts_p[r] ** p))]
                     for r in range(p + 1)]
            d_val = det_exact(M_vdm)
            vdm_prod = 1
            for r1 in range(p + 1):
                for r2 in range(r1 + 1, p + 1):
                    vdm_prod *= pts_p[r2] - pts_p[r1]
            check(d_val == -p * c * vdm_prod, f"Vandermonde identity p={p} c={c}")
            if c % p != 0:
                check(v_p(d_val, p) == 1 + v_p(vdm_prod, p),
                      f"sharp valuation p={p} c={c}")
            else:
                check(d_val == 0 or v_p(d_val, p) > 1 + v_p(vdm_prod, p),
                      f"p|c valuation break p={p} c={c}")
            cnt += 1
    print("  [PASS] Hull-Dobell det==0; #216 v2=8+v2(VdM); even-c v2=9+v2(VdM);")
    print("         odd primes p=3,5,7: period stays p^(k-1) for all c, det=(-pc)*VdM sharp iff p does not divide c")
    return cnt


# ============================================================================
# B4. Q4 overlap: unpaired complete-split slice
# ============================================================================
def all_neg_split(k, m):
    return min(a * (a - 1) // 2 + (k - a) * (k - a - 1) // 2 + m * min(a, k - a)
               for a in range(k + 1))


def F_k3(m):
    return (6 + 3 * m) // 4


def F_k4(m):
    return (24 + 10 * m) // 8 - (1 if m % 4 == 0 else 0)


def F_k5(m):
    return (80 + 25 * m) // 16 - (1 if (m % 16 in (0, 11) or m in (4, 9)) else 0)


def verify_B4_split():
    cnt = 0
    print("=== B4 (Q4): ALL-NEGATIVE COMPLETE-SPLIT SLICE K_k v m K_1 ===")
    eq3 = [m for m in range(25) if all_neg_split(3, m) == F_k3(m)]
    eq4 = [m for m in range(25) if all_neg_split(4, m) == F_k4(m)]
    eq5 = [m for m in range(25) if all_neg_split(5, m) == F_k5(m)]
    check(eq3 == [0, 1, 2, 3], "K3 agreement set mismatch")
    check(eq4 == [0, 1, 2, 3], "K4 agreement set mismatch")
    check(eq5 == [0, 1, 2, 3, 4], "K5 agreement set mismatch")
    cnt += 3
    for m in range(25):
        check(F_k3(m) >= all_neg_split(3, m), f"K3 F<l- m={m}")
        check(F_k4(m) >= all_neg_split(4, m), f"K4 F<l- m={m}")
        check(F_k5(m) >= all_neg_split(5, m), f"K5 F<l- m={m}")
        cnt += 1
    print("  [PASS] all-negative equals F iff K3/K4 m<=3, K5 m<=4; F>=l^- everywhere m<25")
    return cnt


# ============================================================================
# B5. Q5 overlap: radical-free Fraction Sturm on 3-lens cubic cells
# ============================================================================
def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_add(p, q):
    n = max(len(p), len(q))
    return poly_trim([(p[i] if i < len(p) else Fraction(0))
                      + (q[i] if i < len(q) else Fraction(0))
                      for i in range(n)])


def poly_mul(p, q):
    r = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return poly_trim(r)


def poly_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return poly_trim([p[i] * i for i in range(1, len(p))])


def poly_divmod(a, b):
    a, b = poly_trim(a), poly_trim(b)
    check(b != [Fraction(0)], "zero divisor")
    if len(a) < len(b):
        return [Fraction(0)], a
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    r = list(a)
    lb = b[-1]
    while len(r) >= len(b) and any(x != 0 for x in r):
        shift = len(r) - len(b)
        coef = r[-1] / lb
        q[shift] = coef
        for i in range(len(b)):
            r[shift + i] -= coef * b[i]
        r = poly_trim(r)
    return poly_trim(q), poly_trim(r)


def poly_gcd(a, b):
    a, b = poly_trim(a), poly_trim(b)
    while b != [Fraction(0)]:
        _, r = poly_divmod(a, b)
        a, b = b, r
    if a[-1] != 0:
        lc = a[-1]
        a = [c / lc for c in a]
    return a


def eval_poly(p, x):
    acc, xp = Fraction(0), Fraction(1)
    for c in p:
        acc += c * xp
        xp *= x
    return acc


def sturm_chain(p):
    p = poly_trim(p)
    g = poly_gcd(p, poly_deriv(p))
    p0, _ = poly_divmod(p, g)
    if len(p0) <= 1:
        return [p0]
    chain = [p0, poly_deriv(p0)]
    while len(chain[-1]) > 1:
        _, r = poly_divmod(chain[-2], chain[-1])
        if r == [Fraction(0)]:
            break
        chain.append([-c for c in r])
    return chain


def sign_variations(chain, x):
    vals = []
    for p in chain:
        v = eval_poly(p, x)
        if v != 0:
            vals.append(1 if v > 0 else -1)
    return sum(1 for i in range(len(vals) - 1) if vals[i] != vals[i + 1])


def count_distinct_roots_open(p, a, b):
    p = poly_trim(p)
    while eval_poly(p, a) == 0:
        p, _ = poly_divmod(p, [-a, Fraction(1)])
    while eval_poly(p, b) == 0:
        p, _ = poly_divmod(p, [-b, Fraction(1)])
    ch = sturm_chain(p)
    return sign_variations(ch, a) - sign_variations(ch, b)


def odd_mult_part(poly):
    poly = poly_trim(poly)
    if len(poly) <= 1:
        return [Fraction(1)]
    g = poly_gcd(poly, poly_deriv(poly))
    if len(g) <= 1:
        return poly
    f, _ = poly_divmod(poly, g)
    o = odd_mult_part(g)
    c = poly_gcd(f, o)
    f1, _ = poly_divmod(f, c)
    o1, _ = poly_divmod(o, c)
    return poly_mul(f1, o1)


def poly_nonneg_on_interval_exact(p, a, b):
    p = poly_trim(p)
    if p == [Fraction(0)]:
        return True
    if eval_poly(p, a) < 0 or eval_poly(p, b) < 0:
        return False
    q = list(p)
    while eval_poly(q, a) == 0:
        q, _ = poly_divmod(q, [-a, Fraction(1)])
    while eval_poly(q, b) == 0:
        q, _ = poly_divmod(q, [b, Fraction(-1)])
    if eval_poly(q, a) < 0 or eval_poly(q, b) < 0:
        return False
    return count_distinct_roots_open(odd_mult_part(q), a, b) == 0


def mat_mul_poly(A, B):
    C = [[[Fraction(0)], [Fraction(0)]], [[Fraction(0)], [Fraction(0)]]]
    for i in range(2):
        for j in range(2):
            acc = [Fraction(0)]
            for k in range(2):
                acc = poly_add(acc, poly_mul(A[i][k], B[k][j]))
            C[i][j] = acc
    return C


def const_mat(M):
    return [[[Fraction(M[i][j])] for j in range(2)] for i in range(2)]


def shear_mat(sign):
    return [[[Fraction(1)], [Fraction(0)]],
            [[Fraction(0), Fraction(sign)], [Fraction(1)]]]


def cell_trace_3lens(A, B, C):
    M = mat_mul_poly(shear_mat(1), const_mat(A))
    M = mat_mul_poly(M, shear_mat(-1))
    M = mat_mul_poly(M, const_mat(B))
    M = mat_mul_poly(M, shear_mat(1))
    M = mat_mul_poly(M, const_mat(C))
    return poly_add(M[0][0], M[1][1])


def is_square_frac(q):
    if q < 0:
        return False
    rn, rd = isqrt(q.numerator), isqrt(q.denominator)
    return rn * rn == q.numerator and rd * rd == q.denominator


def bernstein_cubic(p, k):
    d = [p[i] * (k ** i) if i < len(p) else Fraction(0) for i in range(4)]
    return [d[0], d[0] + d[1] / 3,
            d[0] + Fraction(2, 3) * d[1] + d[2] / 3,
            d[0] + d[1] + d[2] + d[3]]


def verify_B5_sturm():
    cnt = 0
    print("=== B5 (Q5): 3-LENS CUBIC CELLS + EXACT FRACTION STURM ===")
    Au = [[1, 2], [0, 1]]
    Bu = [[-1, -1], [-1, -2]]
    Cu = [[-1, -1], [1, 0]]
    Tu = cell_trace_3lens(Au, Bu, Cu)
    check(Tu == [Fraction(-1), Fraction(9), Fraction(0), Fraction(-2)],
          "unstable cubic mismatch")
    check(eval_poly(Tu, Fraction(0)) == -1 and eval_poly(Tu, Fraction(2)) == 1,
          "unstable endpoints")
    check(eval_poly(Tu, Fraction(1)) == 6, "unstable midpoint")
    disc = Tu[2] * Tu[2] - 3 * Tu[1] * Tu[3]
    check(disc == Fraction(54) and not is_square_frac(disc),
          "unstable turning point should be irrational")
    check(not poly_nonneg_on_interval_exact(
        poly_add([Fraction(2)], [-x for x in Tu]), Fraction(0), Fraction(2)),
        "Sturm should reject unstable cubic")
    cnt += 4

    D1 = [[1, 1], [0, 1]]
    Td = cell_trace_3lens(D1, D1, D1)
    check(Td == [Fraction(2), Fraction(3), Fraction(-2), Fraction(-1)],
          "drift cubic mismatch")
    check(eval_poly(Td, Fraction(1, 2)) == Fraction(23, 8), "drift midpoint")
    check(not poly_nonneg_on_interval_exact(
        poly_add([Fraction(2)], [-x for x in Td]), Fraction(0), Fraction(1)),
        "Sturm should reject drift cubic")
    cnt += 2

    A2 = [[1, 1], [0, 1]]
    B2 = [[-2, 1], [-1, 0]]
    C2 = [[-1, 2], [0, -1]]
    T2 = cell_trace_3lens(A2, B2, C2)
    check(T2 == [Fraction(1), Fraction(-5), Fraction(6), Fraction(-2)],
          "stable cubic mismatch")
    disc2 = T2[2] * T2[2] - 3 * T2[1] * T2[3]
    check(disc2 == Fraction(6) and not is_square_frac(disc2),
          "stable cubic turning point should be irrational")
    bc2 = bernstein_cubic(T2, Fraction(2))
    check(bc2 == [Fraction(1), Fraction(-7, 3), Fraction(7, 3), Fraction(-1)],
          "Bernstein coefficients mismatch")
    check(any(abs(x) > 2 for x in bc2), "Bernstein box should fail")
    pp2 = poly_add([Fraction(2)], [-x for x in T2])
    pm2 = poly_add([Fraction(2)], T2)
    check(poly_nonneg_on_interval_exact(pp2, Fraction(0), Fraction(2))
          and poly_nonneg_on_interval_exact(pm2, Fraction(0), Fraction(2)),
          "Sturm should certify stable cubic")
    cnt += 4
    print("  [PASS] unstable strict-endpoint cubic rejected; pure-drift cubic rejected;")
    print("         Bernstein-failing stable cubic certified by exact Fraction Sturm on [0,2]")
    return cnt


# ============================================================================
# B6. AST hygiene
# ============================================================================
def verify_B6_ast():
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    floats = [n for n in ast.walk(tree)
              if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    float_calls = [n for n in ast.walk(tree)
                   if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
                   and n.func.id == "float"]
    check(len(asserts) == 0, f"found {len(asserts)} assert nodes")
    check(len(floats) == 0, f"found {len(floats)} float literals")
    check(len(float_calls) == 0, f"found {len(float_calls)} float() calls")
    print("=== B6 (AST): 0 bare asserts, 0 float literals, 0 float() calls ===")
    return 1


def main():
    total = 0
    total += verify_A1_cliff_proof()
    total += verify_A2_finite_mu_values()
    total += verify_A3_left_neighbour()
    total += verify_A4_claim3_extended()
    total += verify_A5_higher_rank()
    total += verify_B1_hessenberg()
    total += verify_B2_graver()
    total += verify_B3_padic()
    total += verify_B4_split()
    total += verify_B5_sturm()
    total += verify_B6_ast()
    print(f"ALL PASS total_checks={total}")


if __name__ == "__main__":
    main()
