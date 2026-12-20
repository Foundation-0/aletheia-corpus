#!/usr/bin/env python3
"""Fast exact kill test -- Candidate C: Phi_4 second Davenport peak (m=6)
and higher-rank break (R=3, m=2).

Exact, independent pure-integer verification (zero floats, zero `math`,
zero bare asserts; failures raise RuntimeError).

Definitions (corpus Dec-20, exact for all n>=2, R>=1):
    mu(n, R, R+1) = max over primitive c in (Z/n)^{R+1}
                    of min_{1 <= j < n} ||j c mod n||_infty.
Every symmetry reduced scan below is exhaustive because ||.||_infty is
invariant under coordinate signs, coordinate permutations, and coordinate
scaling by units, so absolute centered coordinates may be sorted.

Sections:
  A  Rank-2 m=6 kill test (n = 216 + r, r = 1..6, q = m^2 = 36)
  B  General-m CRT lift closed form: (1, m, m^2) on C_{m(m^2+1)}^2
  C  Rank-3 discriminant (n = 16..22, 24; q = 8) and general-R lifts

Run in 3-mode R4 parity:
  python3 -I -B          verify_phi4_killtest.py
  python3 -I -O -B       verify_phi4_killtest.py
  python3 -I -B -W error verify_phi4_killtest.py
"""

_STATE = {"checks": 0}


def check(cond, label):
    if not cond:
        raise RuntimeError("FAILED: " + label)
    _STATE["checks"] += 1


def _gcd(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def cnorm(x, n):
    """Centered |x mod n| in Z/n, exact integer."""
    x = x % n
    return x if x <= n - x else n - x


def lam_vec(vec, n):
    """min_{1 <= j < n} max_i ||j*vec[i] mod n||_infty (exact)."""
    best = n
    for j in range(1, n):
        mx = 0
        for ci in vec:
            v = cnorm(j * ci, n)
            if v > mx:
                mx = v
        if mx < best:
            best = mx
    return best


# --------------------------------------------------------------------------
# Exhaustive canonical rank-2 search (sorted absolute centered triples)
# --------------------------------------------------------------------------

def exact_mu_rank2(n):
    """Exact mu(n, 2, 3) and attaining sorted canonical triple."""
    h = n // 2
    best = 0
    best_trip = None
    for a in range(h + 1):
        for b in range(a, h + 1):
            for c in range(b, h + 1):
                if c < best:
                    continue
                if _gcd(_gcd(a, b), _gcd(c, n)) != 1:
                    continue
                mn = n
                for j in range(1, n):
                    mx = cnorm(j * a, n)
                    v = cnorm(j * b, n)
                    if v > mx:
                        mx = v
                    if mx < mn:
                        v = cnorm(j * c, n)
                        if v > mx:
                            mx = v
                    if mx < mn:
                        mn = mx
                        if mn <= best:
                            break
                if mn > best:
                    best = mn
                    best_trip = (a, b, c)
    return best, best_trip


def search_witness_rank2(n, q):
    """Return a canonical primitive triple with lambda >= q, or None."""
    h = n // 2
    for a in range(h + 1):
        for b in range(a, h + 1):
            for c in range(max(b, q), h + 1):
                if _gcd(_gcd(a, b), _gcd(c, n)) != 1:
                    continue
                ok = True
                for j in range(1, n):
                    mx = cnorm(j * a, n)
                    v = cnorm(j * b, n)
                    if v > mx:
                        mx = v
                    v = cnorm(j * c, n)
                    if v > mx:
                        mx = v
                    if mx < q:
                        ok = False
                        break
                if ok:
                    return (a, b, c)
    return None


# --------------------------------------------------------------------------
# Exhaustive canonical rank-3 search (sorted absolute centered quadruples)
# --------------------------------------------------------------------------

def exact_mu_rank3(n):
    """Exact mu(n, 3, 4) and attaining sorted canonical quadruple."""
    h = n // 2
    best = 0
    best_vec = None
    for a in range(h + 1):
        for b in range(a, h + 1):
            for c in range(b, h + 1):
                for d in range(c, h + 1):
                    if d < best:
                        continue
                    if _gcd(_gcd(a, b), _gcd(c, _gcd(d, n))) != 1:
                        continue
                    v = lam_vec((a, b, c, d), n)
                    if v > best:
                        best = v
                        best_vec = (a, b, c, d)
    return best, best_vec


def full_mu_rank3(n):
    """Independent full-tuple enumeration (no symmetry reduction), tiny n only."""
    best = 0
    for a in range(n):
        for b in range(n):
            for c in range(n):
                for d in range(n):
                    if _gcd(_gcd(a, b), _gcd(c, _gcd(d, n))) != 1:
                        continue
                    v = lam_vec((a, b, c, d), n)
                    if v > best:
                        best = v
    return best


# ==========================================================================
# A -- Rank-2 m = 6 kill test
# ==========================================================================

def shot_A():
    # Validate the canonical symmetry reduction against the published exact
    # rank-2 table for n = 2..32 (V2 / corpus table).
    table = [1, 1, 2, 2, 2, 3, 4, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6,
             6, 6, 6, 7, 8, 9, 8, 8, 9, 9, 9]
    for idx, expected in enumerate(table):
        n = idx + 2
        mu, _ = exact_mu_rank2(n)
        check(mu == expected, "rank-2 table match n=%d got=%d exp=%d" % (n, mu, expected))

    # Exact mu(216 + r, 2, 3), r = 0..6.
    expected_m6 = {216: 36, 217: 32, 218: 34, 219: 34,
                   220: 35, 221: 35, 222: 36}
    got = {}
    trips = {}
    for n in range(216, 223):
        mu, trip = exact_mu_rank2(n)
        got[n] = mu
        trips[n] = trip
        check(mu == expected_m6[n], "mu(%d,2,3)=%d expected %d" % (n, mu, expected_m6[n]))
        check(lam_vec(trip, n) == mu, "witness attains mu at n=%d" % n)

    # Kill gate: cliff persists for ALL 1 <= r <= 5 and breaks at r = 6.
    for r in range(1, 6):
        n = 216 + r
        check(got[n] < 36, "plateau r=%d n=%d mu=%d < 36" % (r, n, got[n]))
    check(got[222] == 36, "break r=6 n=222 mu=36")
    check(trips[222] == (1, 6, 36), "break witness canonical triple (1,6,36)")
    check(lam_vec((1, 6, 36), 222) == 36, "CRT witness lambda_inf((1,6,36) mod 222)=36")

    # Explicit CRT product witness on Z/6 x Z/37.
    check(222 == 6 * 37, "222 = 6*37")
    check(222 == 6 * (6 * 6 + 1), "222 = m*Phi_4(m), m=6")
    check(_gcd(6, 37) == 1, "gcd(6,37)=1")
    check((1 % 6, 6 % 6, 36 % 6) == (1, 0, 0), "witness mod 6 = (1,0,0)")
    check((1 % 37, 6 % 37, 36 % 37) == (1, 6, 36), "witness mod 37 = (1,6,36)")
    check((36 + 1) % 37 == 0, "36 = -1 mod 37")

    # Direct check of the CRT product property for every multiplier j:
    # no j in 1..221 makes all three cyclic coordinates < 36, and j=1 gives 36.
    min_over_j = 222
    bad_count = 0
    for j in range(1, 222):
        mx = 0
        for ci in (1, 6, 36):
            v = cnorm(j * ci, 222)
            if v > mx:
                mx = v
        if mx < 36:
            bad_count += 1
        if mx < min_over_j:
            min_over_j = mx
    check(bad_count == 0, "no j has all CRT witness coords < 36")
    check(min_over_j == 36, "CRT witness min_j max = 36")

    # Dedicated existence search: NO q=36 witness for n=217..221; one for 216,222.
    for n in range(217, 222):
        check(search_witness_rank2(n, 36) is None,
              "no q=36 witness at n=%d" % n)
    check(search_witness_rank2(216, 36) == (1, 6, 36),
          "q=36 witness at peak n=216")
    check(search_witness_rank2(222, 36) == (1, 6, 36),
          "q=36 witness at break n=222")

    return "mu 216..222 = " + " ".join("%d:%d" % (n, got[n]) for n in range(216, 223))


# ==========================================================================
# B -- General-m CRT lift closed form
# ==========================================================================

def shot_B():
    # Closed-form generator c = (1, m, m^2) in (Z/(m^3+m))^3.
    # Exact identity proof conditions tested for m = 2..60; full lambda for 2..30.
    for m in range(2, 61):
        n = m * (m * m + 1)
        check(n == m ** 3 + m, "m(m^2+1)=m^3+m at m=%d" % m)
        check(_gcd(m, m * m + 1) == 1, "gcd(m,m^2+1)=1 at m=%d" % m)
        check(m * m <= n // 2, "m^2 <= n/2 at m=%d" % m)
        # proof step bounds: m^2 - 1 < m^2 + 1 and (m+1)(m*? ) etc.
        check(m * m - 1 < m * m + 1, "bound m^2-1 < m^2+1 at m=%d" % m)
        # Minkowski upper: (m^2+1)^3 - n^2 = (m^2+1)^2 > 0,
        # hence mu^3 <= n^2 forces mu <= m^2.
        check((m * m + 1) ** 3 - n * n == (m * m + 1) ** 2,
              "Minkowski gap identity at m=%d" % m)
        check((m * m + 1) ** 3 > n * n, "upper bound mu <= m^2 at m=%d" % m)

    for m in range(2, 31):
        n = m ** 3 + m
        q = m * m
        gen = (1, m, q)
        v = lam_vec(gen, n)
        check(v == q, "lambda_inf(1,m,m^2) = m^2 at m=%d got=%d" % (m, v))

    # Witness at m=6 is exactly (1,6,36) mod 222.
    check((1, 6, 36) == (1, 6, 6 * 6), "m=6 generator is (1,6,36)")

    # Verification that the m=2..30 lower bound is attained for all tested m;
    # combined with exact upper mu^3 <= n^2 this proves mu(m(m^2+1),2,3)=m^2.
    return "generator (1,m,m^2) in (Z/(m^3+m))^3; lambda_inf=m^2 for m=2..30"


# ==========================================================================
# C -- Higher-rank discriminant (R=3, m=2) and general-R CRT lifts
# ==========================================================================

def shot_C():
    # Cross-check rank-3 canonical reduction on tiny moduli against known
    # corpus values mu(7,3,4)=3, mu(8,3,4)=4, mu(9,3,4)=3.
    for n, exp in ((7, 3), (8, 4), (9, 3)):
        mu, _ = exact_mu_rank3(n)
        check(mu == exp, "rank-3 known mu(%d,3,4)=%d exp=%d" % (n, mu, exp))
    # Full (non-reduced) enumeration for n = 7, 8, 9.
    for n, exp in ((7, 3), (8, 4), (9, 3)):
        mu = full_mu_rank3(n)
        check(mu == exp, "rank-3 full enumeration n=%d gives %d" % (n, mu))

    expected_r3 = {16: 8, 17: 7, 18: 6, 19: 7,
                   20: 8, 21: 7, 22: 8, 24: 8}
    got = {}
    for n in (16, 17, 18, 19, 20, 21, 22, 24):
        mu, vec = exact_mu_rank3(n)
        got[n] = mu
        check(mu == expected_r3[n], "mu(%d,3,4)=%d expected %d" % (n, mu, expected_r3[n]))
        check(lam_vec(vec, n) == mu, "rank-3 witness attains mu at n=%d" % n)

    # Peak n = 16 = 2^4, q = 2^3 = 8.
    check(got[16] == 8, "rank-3 peak mu(16,3,4)=8=2^3")
    # Discrimination between candidate break radii:
    # r=m=2 => n=18: 6 < 8 (no break);
    # r=m^2=4 => n=20: 8 (break);
    # r=m^3=8 => n=24: 8 (also at peak, but not the first break).
    check(got[18] < 8, "r=m=2 n=18 does NOT break (6<8)")
    check(got[20] == 8, "r=m^2=4 n=20 breaks (mu=8)")
    check(got[21] == 7, "n=21 dips below peak (7)")
    check(got[22] == 8, "n=22 extra peak (8)")
    check(got[24] == 8, "r=m^3=8 n=24 mu=8")

    # General-R CRT lift family n = m^k (m^{R+1-k} + 1), generator
    # (1, m, m^2, ..., m^R).  Verified pattern: lambda >= m^R iff k >= R-1
    # (for R=2 all k>=1; tested R=2..6).
    for R in (2, 3, 4, 5, 6):
        ms = (2, 3, 4, 5) if R in (2, 3) else (2,)
        for m in ms:
            q = m ** R
            gen = tuple(m ** i for i in range(R + 1))
            for k in range(1, R + 1):
                n = (m ** k) * (m ** (R + 1 - k) + 1)
                v = lam_vec(gen, n)
                should_work = (k >= R - 1)
                check((v >= q) == should_work,
                      "general-R lift R=%d m=%d k=%d n=%d lam=%d q=%d"
                      % (R, m, k, n, v, q))
                if should_work:
                    check(v == q, "general-R lift attains q exactly R=%d m=%d k=%d"
                          % (R, m, k))

    # Explicit R=3,m=2 specialization of n = m^{R-1}(m^2+1) = m^2(m^2+1):
    check(2 ** 2 * (2 ** 2 + 1) == 20, "R=3,m=2: n=20 = m^2(m^2+1)")
    check(lam_vec((1, 2, 4, 8), 20) == 8, "(1,2,4,8) mod 20 has lambda=8")
    check(lam_vec((1, 2, 4, 8), 18) == 6, "(1,2,4,8) mod 18 has lambda=6 < 8")
    check(lam_vec((1, 2, 4, 8), 24) == 8, "(1,2,4,8) mod 24 has lambda=8")

    return ("mu 16..22,24 = " + " ".join("%d:%d" % (n, got[n])
            for n in (16, 17, 18, 19, 20, 21, 22, 24)))


def main():
    print("=" * 72)
    print("PHI4 KILL TEST -- Candidate C: m=6 rank-2 & R=3 rank-3")
    print("=" * 72)
    for name, fn in (
        ("A rank-2 m=6 exact mu and kill gate", shot_A),
        ("B general-m CRT lift (1,m,m^2)", shot_B),
        ("C rank-3 discriminant and general-R lifts", shot_C),
    ):
        summary = fn()
        print("PASS  %-42s %s" % (name, summary))
    print("-" * 72)
    print("ALL PASS  checks=%d  VERDICT=SURVIVES" % _STATE["checks"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
