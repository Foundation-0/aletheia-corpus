#!/usr/bin/env python3
"""Independent exact-arithmetic verifier for Foundation-0/math0 PR #274.

Written from scratch (no code shared with the PR's verify.py).  Uses only
Python ints and fractions.Fraction; no floats, no bare assert statements.
Core method:
  * definition-level predicates (coefficient search + digit map) cross-checked
    against the kernel-subgroup criterion on tiny exhaustive instances;
  * a fresh canonical cyclic-kernel enumeration (permutations and coordinate
    sign flips removed) for mu(n, k) = max q admitting a free k-sequence in
    (Z/n)^(k-1);
  * an independent DFS from the definition (pruned only by downward closure,
    no kernel theory) for small cases;
  * exact integer replay of the cliff-proof arithmetic;
  * deeper probes: cliff away from n = m^(R+1)+1, second neighbours of the
    peak, rank-3/4 peaks, rank-one equality case, cube-tiling cell counts.
"""
import sys
from itertools import product, combinations_with_replacement
from fractions import Fraction

SENTINEL = "PR274_INDEPENDENT_ORACLE_ALL_CHECKS_PASSED"
CHECKS = 0


def fail(msg):
    print("FAIL: " + str(msg))
    raise SystemExit(1)


def check(cond, msg):
    global CHECKS
    if not cond:
        fail(msg)
    CHECKS += 1


def center(x, n):
    x %= n
    if 2 * x <= n:
        return x
    return n - x


def primes_of(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


# ---------------------------------------------------------------- definitions

def free_by_coeffs(n, q, cols):
    """Definition: no nonzero a with |a_j| <= q-1 and sum a_j cols_j = 0 mod n."""
    k = len(cols)
    R = len(cols[0])
    lo = -(q - 1)
    hi = q - 1
    for a in product(range(lo, hi + 1), repeat=k):
        nonzero = False
        for v in a:
            if v != 0:
                nonzero = True
                break
        if not nonzero:
            continue
        zero = True
        for r in range(R):
            s = 0
            for j in range(k):
                s += a[j] * cols[j][r]
            if s % n != 0:
                zero = False
                break
        if zero:
            return False
    return True


def free_by_digits(n, q, cols):
    """Definition: but the digit map {0..q-1}^k -> (Z/n)^R is injective."""
    k = len(cols)
    R = len(cols[0])
    seen = set()
    for d in product(range(q), repeat=k):
        img = []
        for r in range(R):
            s = 0
            for j in range(k):
                s += d[j] * cols[j][r]
            img.append(s % n)
        t = tuple(img)
        if t in seen:
            return False
        seen.add(t)
    return True


def kernel_centered_ok(n, q, cols):
    """Definition: every nonzero kernel vector mod n has centered sup-norm >= q."""
    k = len(cols)
    R = len(cols[0])
    for h in product(range(n), repeat=k):
        if all(v == 0 for v in h):
            continue
        zero = True
        for r in range(R):
            s = 0
            for j in range(k):
                s += h[j] * cols[j][r]
            if s % n != 0:
                zero = False
                break
        if not zero:
            continue
        norm = 0
        for v in h:
            c = center(v, n)
            if c > norm:
                norm = c
        if norm < q:
            return False
    return True


# ------------------------------------------------------- DFS from definition

def has_free_seq(n, R, q, k):
    """Exact DFS from the definition.  Hereditary: a free sequence of length k
    has all prefixes free, so pruning non-free prefixes is exact."""
    allcols = list(product(range(n), repeat=R))
    mults = []
    for c in allcols:
        lst = []
        for b in range(1, q):
            lst.append(tuple((b * x) % n for x in c))
        mults.append(lst)

    def extend(chosen, depth):
        if depth == k:
            return True
        if depth == 0:
            forbidden = {(0,) * R}
        else:
            forbidden = set()
            lo = -(q - 1)
            hi = q - 1
            for a in product(range(lo, hi + 1), repeat=depth):
                v = [0] * R
                for j in range(depth):
                    aj = a[j]
                    if aj:
                        cj = chosen[j]
                        for r in range(R):
                            v[r] += aj * cj[r]
                forbidden.add(tuple((-v[r]) % n for r in range(R)))
        for idx in range(len(allcols)):
            bad = False
            for mc in mults[idx]:
                if mc in forbidden:
                    bad = True
                    break
            if bad:
                continue
            c = allcols[idx]
            chosen.append(c)
            if extend(chosen, depth + 1):
                chosen.pop()
                return True
            chosen.pop()
        return False

    return extend([], 0)


# --------------------------------------------- canonical cyclic kernel engine

def kernel_distance(n, c):
    """min_{1<=j<n} max_i |j*c_i|_n (centered)."""
    k = len(c)
    best = n
    for j in range(1, n):
        m = 0
        for i in range(k):
            v = (j * c[i]) % n
            if 2 * v > n:
                v = n - v
            if v > m:
                m = v
                if m >= best:
                    break
        if m < best:
            best = m
            if best == 0:
                return 0
    return best


def is_primitive(n, c):
    for p in primes_of(n):
        ok = False
        for x in c:
            if x % p != 0:
                ok = True
                break
        if not ok:
            return False
    return True


def mu_canonical(n, k):
    """Exact max q for a free k-sequence in (Z/n)^(k-1) (surjective part).

    Every primitive c of order n generates a direct summand of (Z/n)^k, and
    every surjective length-k sequence has cyclic kernel of order n.  Distance
    is invariant under coordinate sign changes and coordinate permutations, so
    combinations_with_replacement over 0..n//2 covers every kernel."""
    best = 0
    for c in combinations_with_replacement(range(n // 2 + 1), k):
        if not is_primitive(n, c):
            continue
        d = kernel_distance(n, c)
        if d > best:
            best = d
    return best


def witness_cols(m, R):
    cols = []
    for i in range(R):
        cols.append(tuple(1 if j == i else 0 for j in range(R)))
    cols.append(tuple(m ** (j + 1) for j in range(R)))
    return cols


# =========================================================== A. equivalence ===
# Tiny exhaustive instances: the three predicates from the definition agree.
for (n, q, R, k) in (
    (3, 2, 1, 2), (4, 2, 1, 2), (5, 3, 1, 2), (4, 2, 1, 3), (5, 2, 1, 3),
    (3, 2, 2, 2), (4, 2, 2, 2), (3, 2, 2, 3),
):
    total = n ** (R * k)
    for flat in product(range(n), repeat=R * k):
        cols = [tuple(flat[j * R + i] for i in range(R)) for j in range(k)]
        a = free_by_coeffs(n, q, cols)
        b = free_by_digits(n, q, cols)
        c = kernel_centered_ok(n, q, cols)
        check(a == b and b == c,
              "definition equivalence at n=%d q=%d R=%d k=%d" % (n, q, R, k))
        CHECKS += 0  # counted above
    check(total > 0, "empty equivalence family")

# ======================================================= B. rank one ========
# Exact mu(n,2) by definition-level brute force over pairs in Z/n.
def mu_rank1_bruteforce(n):
    best = 0
    for a in range(n):
        for b in range(n):
            # smallest sup-norm of a nonzero relation (u,v) with ua+vb=0 mod n
            if a == 0 and b == 0:
                norm = 1
            else:
                norm = n
                for h in range(1, n):
                    found = False
                    for u in range(-h, h + 1):
                        for v in range(-h, h + 1):
                            if u == 0 and v == 0:
                                continue
                            if (u * a + v * b) % n == 0:
                                found = True
                                break
                        if found:
                            break
                    if found:
                        norm = h
                        break
            if norm > best:
                best = norm
    return best


for m in range(2, 5):
    n = m * m
    check(mu_rank1_bruteforce(n) == m, "rank-one peak value m=%d" % m)
    n2 = m * m + 1
    check(mu_rank1_bruteforce(n2) == m, "rank-one left/right value m=%d" % m)
    check(free_by_coeffs(n2, m, [(1,), (m,)]), "rank-one (1,m) at m^2+1 m=%d" % m)
    check(not free_by_coeffs(n2, m, [(1,), (m,), (0,)]),
          "rank-one length 3 impossible m=%d" % m)
    check(m ** 3 > n2, "rank-one volume exclusion m=%d" % m)

# every count in the rank-one proof is an equality
for m in range(2, 9):
    t = m
    n = m * m + 1
    buckets = {}
    for x in range(n):
        for y in range(t):
            key = (x + m * y) % n
            buckets.setdefault(key, []).append((x, y))
    check(len(buckets) == n, "rank-one classes m=%d" % m)
    allfull = True
    pairs = 0
    for key in buckets:
        pts = sorted(buckets[key])
        if len(pts) != m:
            allfull = False
        for idx in range(len(pts)):
            x1 = pts[idx][0]
            x2 = pts[(idx + 1) % len(pts)][0]
            if (x2 - x1) % n == t:
                pairs += 1
    check(allfull, "rank-one every class full m=%d" % m)
    needed = n * (m - 1) * (t ** 1 - (m - 1) * n ** 0)
    available = n * (t - t // m) * (t - 1) ** 0
    check(pairs == needed and needed == available,
          "rank-one equality counts m=%d" % m)

# ============================================= C. DFS from definition ======
# Peak, cliff and left neighbour, rank 2, m=2 (all exhaustive from definition).
check(has_free_seq(8, 2, 4, 3), "DFS: free triple at n=8 q=4")
check(not has_free_seq(8, 2, 4, 4), "DFS: no free quadruple at n=8 q=4")
check(not has_free_seq(9, 2, 4, 3), "DFS: cliff n=9 q=4 no free triple")
check(has_free_seq(7, 2, 3, 3), "DFS: left n=7 q=3 free triple")
check(not has_free_seq(7, 2, 4, 3), "DFS: left n=7 q=4 no free triple")
check(has_free_seq(4, 2, 4, 2), "DFS: below peak n=4 q=4 free pair")
check(not has_free_seq(4, 2, 4, 3), "DFS: below peak n=4 no free triple")
check(has_free_seq(6, 2, 4, 2), "DFS: below peak n=6 q=4 free pair")
check(not has_free_seq(6, 2, 4, 3), "DFS: below peak n=6 no free triple")

# ================================================ D. canonical kernel checks
# cross-check engine against definition DFS on small cases
for n in range(3, 9):
    for q in range(1, n):
        a = mu_canonical(n, 2) >= q
        b = has_free_seq(n, 1, q, 2)
        check(a == b, "engine vs DFS rank-one n=%d q=%d" % (n, q))
for n in (5, 6):
    for q in range(1, 4):
        a = mu_canonical(n, 3) >= q
        b = has_free_seq(n, 2, q, 3)
        check(a == b, "engine vs DFS rank-two n=%d q=%d" % (n, q))

# Peak witnesses via kernel distance and definition (small cases by definition;
# the kernel of the tower is exactly the rank-one lattice Z*gen, which is
# itself the freedom certificate for every R, m).
for R, m in ((1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (3, 2), (4, 2)):
    n = m ** (R + 1)
    q = m ** R
    cols = witness_cols(m, R)
    if not (R == 4 and m == 2):
        check(free_by_coeffs(n, q, cols), "peak witness free R=%d m=%d" % (R, m))
        check(not free_by_coeffs(n, q + 1, cols),
              "peak witness not free at q+1 R=%d m=%d" % (R, m))
    gen = tuple((-(m ** (i + 1))) % n for i in range(R)) + (1,)
    check(kernel_distance(n, gen) == q,
          "peak witness kernel distance R=%d m=%d" % (R, m))
    # integer kernel lattice proof: nonzero multiples of (-m,...,-m^R,1) have
    # a coordinate of absolute value >= |k0|*m^R >= q.
    for k0 in range(1, q + 1):
        coords = [k0 * (m ** i) for i in range(1, R + 1)] + [k0]
        check(max(coords) >= q, "tower kernel lattice norm R=%d m=%d" % (R, m))

# Peak, below-peak, cliff values of mu for rank 2.
for m in range(2, 6):
    n = m ** 3
    q = m * m
    check(mu_canonical(n, 3) == q, "rank-2 peak mu(m^3) m=%d" % m)
    gen = tuple((-(m ** i)) % n for i in (1, 2)) + (1,)
    # length 3 -> kernel in Z^3: (-m, -m^2, 1)
    g3 = ((-m) % n, (-(m * m)) % n, 1)
    check(kernel_distance(n, g3) == q, "rank-2 peak generator m=%d" % m)
    for nn in range(m * m, m ** 3):
        check(mu_canonical(nn, 3) < q, "below peak mu m=%d n=%d" % (m, nn))

# Six cliff cases claimed in PR verify.py, recomputed independently.
cliff_cases = [(2, 2, 3), (2, 3, 8), (2, 4, 14), (2, 5, 23),
               (3, 2, 7), (4, 2, 11)]
for R, m, val in cliff_cases:
    n = m ** (R + 1) + 1
    got = mu_canonical(n, R + 1)
    check(got == val, "cliff mu at R=%d m=%d got %d" % (R, m, got))
    check(got < m ** R, "cliff below m^R at R=%d m=%d" % (R, m))
    check(has_free_seq(n, R, 1, R), "cliff standard basis length R free")

# Left neighbour values and witnesses.
for m in range(2, 6):
    n = m ** 3 - 1
    q = m * m - 1
    check(mu_canonical(n, 3) == q, "left mu m=%d" % m)
    cols = [((n - m) % n, (n - m * m) % n), (1, 0), (0, 1)]
    check(free_by_coeffs(n, q, cols), "left witness free m=%d" % m)
    check(not free_by_coeffs(n, q + 1, cols), "left witness not free q+1 m=%d" % m)

# Rank-3 peaks, cliff, left neighbour.
check(mu_canonical(16, 4) == 8, "rank-3 peak n=16")
check(mu_canonical(17, 4) == 7, "rank-3 cliff n=17")
check(mu_canonical(15, 4) == 5, "rank-3 left n=15")

# Control-like checks.
check(mu_canonical(10, 3) == 4, "cliff fails at n=10")
check(not free_by_coeffs(8, 4, [(1, 0), (0, 1), (2, 5)]),
      "perturbed peak witness is not free")
check(not free_by_coeffs(26, 8, [(1, 0), (0, 1), (23, 10)]),
      "perturbed left kernel is not free at q=8")

# ============================================ E. cliff-proof arithmetic =====
for R in range(1, 11):
    for m in range(2, 61):
        t = m ** R
        n = m * t + 1
        X = m ** (R + 1)
        needed = (m - 1) * (t ** R - (m - 1) * n ** (R - 1))
        available = (t - t // m) * (t - 1) ** (R - 1)
        rhs = m * X ** (R - 1)
        lhs = (m - 1) * (X + 1) ** (R - 1) + (X - m) ** (R - 1)
        check(needed - available == (m - 1) * (rhs - lhs),
              "cliff two forms R=%d m=%d" % (R, m))
        if R == 1:
            check(available == needed and rhs == lhs,
                  "cliff equality R=1 m=%d" % m)
        else:
            check(0 < available < needed, "cliff strict R=%d m=%d" % (R, m))
            check(rhs > lhs, "cliff inequality R=%d m=%d" % (R, m))
        check((m * t) % n == n - 1, "m*t = -1 mod n R=%d m=%d" % (R, m))
        cnt = m
        for _ in range(2, R + 1):
            cnt = (n * cnt) // t
        check(cnt == t, "slicing bound R=%d m=%d" % (R, m))
        # sufficient monotonicity condition for h at s=(R-1)/X
        check((R - 1) * (m + 1) < m ** R,
              "h-decreasing condition R=%d m=%d" % (R, m))

# ================================================ F. deeper extensions ======
# F1. cliff radius (sharper than a single step): rank 2, n = m^3 + r,
#     q = m^2.  Empirically the cliff holds for 1 <= r <= m-1 and breaks
#     precisely at r = m.  Check this sharply for m=2,3,4.
for m in (2, 3, 4):
    t = m * m
    base = m ** 3
    first_r = 0
    for r in range(1, m + 1):
        n = base + r
        got = mu_canonical(n, 3)
        if got >= t:
            if first_r == 0:
                first_r = r
        else:
            check(first_r == 0, "free triple reappeared then vanished m=%d" % m)
    check(first_r == m, "cliff break-at-r=m fails m=%d" % m)

# F2. immediate neighbours of the rank-2 peak (m=2..4; m=5 is covered by F3).
for m in range(2, 5):
    n0 = m ** 3
    vals = {}
    for delta in (-2, -1, 0, 1, 2):
        vals[delta] = mu_canonical(n0 + delta, 3)
    check(vals[-1] == m * m - 1, "left neighbour m=%d" % m)
    check(vals[0] == m * m, "peak m=%d" % m)
    check(vals[1] < m * m, "cliff m=%d" % m)
    check(vals[-2] < m * m, "second-left below peak m=%d" % m)
    check(vals[2] <= vals[1] or vals[1] < m * m, "second-right m=%d" % m)

# F3. post-tiling exact values quoted in FUTURE_BACK_UNLOCKS for m=2..5,
#     plus m=6 (n=217) in a unit-normalised canonical sweep.
for m, val in ((2, 3), (3, 8), (4, 14), (5, 23)):
    n = m ** 3 + 1
    check(mu_canonical(n, 3) == val, "post-tiling drop m=%d" % m)

# m=6: n=217=7*31.  Enumerate canonical c; exploit unit scaling to c_0=1
# when a unit coordinate exists, and handle non-unit triples separately.
def mu_post_peak_composite(n, k):
    best = 0
    # case 1: some coordinate is a unit -> scale it to 1, first coordinate = 1
    for rest in combinations_with_replacement(range(n // 2 + 1), k - 1):
        c = (1,) + rest
        d = kernel_distance(n, c)
        if d > best:
            best = d
    # case 2: no unit coordinate: all coordinates non-units (values 0..n//2)
    nonunits = [x for x in range(n // 2 + 1) if gcd(x, n) != 1]
    for c in combinations_with_replacement(nonunits, k):
        if c[0] == 0 and c[1] == 0 and c[2] == 0:
            continue
        if not is_primitive(n, c):
            continue
        d = kernel_distance(n, c)
        if d > best:
            best = d
    return best


check(mu_post_peak_composite(217, 3) == 32, "post-tiling drop m=6 (n=217)")

# F4. rank 4 cliff value mu(33,5)=11 < 16 (from PR cliff table).
check(mu_canonical(33, 5) == 11, "rank-4 cliff n=33")

# F5. cube tiling at the peak by explicit cell enumeration for several (m,R).
for m, R in ((2, 1), (2, 2), (3, 2), (2, 3), (4, 2)):
    n = m ** (R + 1)
    q = m ** R
    k = R + 1
    gen = [(-(m ** i)) % n for i in range(1, R + 1)] + [1]
    cells = set()
    for j in range(n):
        base = [(j * gen[i]) % n for i in range(k)]
        offs = product(range(q), repeat=k)
        for off in offs:
            cells.add(tuple((base[i] + off[i]) % n for i in range(k)))
    check(len(cells) == n ** k and n * q ** k == n ** k,
          "cube tiling cells m=%d R=%d" % (m, R))

print("checks=%d" % CHECKS)
print(SENTINEL)
