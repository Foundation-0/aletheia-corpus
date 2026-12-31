# verify_v1_independent.py
# adversary-oracle: ZERO-SHARED-CODE independent verification of the
# vector1-nonexch-sdp Round 4 drop (vector1_nonexch_sdp.py + VECTOR1_FINDINGS.md).
# Recomputes every claim from raw mathematical definitions. Does NOT import
# or copy any vector1 code. Algorithms deliberately different from theirs:
# cofactor-expansion determinants (they used Bareiss), modular determinant
# over finite primes, Leverrier characteristic polynomials, own LCG.
# Pure stdlib int/Fraction. Zero floats, zero assert, zero true division.
# Run from study root: PYTHONDONTWRITEBYTECODE=1 python3 -I -B adversary_work/verify_v1_independent.py
from fractions import Fraction
import ast
import hashlib

PASS = [0]
FAIL = [0]
LINES = []


def say(s):
    LINES.append(s)


def check(name, ok):
    if ok:
        PASS[0] += 1
    else:
        FAIL[0] += 1
        say("FAIL: " + name)


def Q(n, d=1):
    return Fraction(n, d)


# ---------------------------------------------------------------
# deterministic pseudo-random generator (own LCG, no random module)
# ---------------------------------------------------------------
class Lcg:
    def __init__(self, seed):
        self.s = seed & ((1 << 64) - 1)

    def next(self):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return self.s

    def bit(self):
        return (self.next() >> 33) & 1


def rand_seidel(n, rng):
    S = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            v = 1 if rng.bit() == 1 else -1
            S[i][j] = v
            S[j][i] = v
    return S


def all_plus_seidel(n):
    S = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                S[i][j] = 1
    return S


def switch_seidel(S, v):
    n = len(S)
    T = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            di = -1 if i == v else 1
            dj = -1 if j == v else 1
            T[i][j] = di * S[i][j] * dj
    return T


# ---------------------------------------------------------------
# exact linear algebra (independent algorithms)
# ---------------------------------------------------------------
def matmul_int(A, B):
    n = len(A)
    k = len(B)
    m = len(B[0])
    C = [[0] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            a = Ai[t]
            if a != 0:
                Bt = B[t]
                for j in range(m):
                    Ci[j] += a * Bt[j]
    return C


def matmul_frac(A, B):
    n = len(A)
    k = len(B)
    m = len(B[0])
    C = [[Fraction(0, 1)] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            a = Ai[t]
            if a != 0:
                Bt = B[t]
                for j in range(m):
                    Ci[j] = Ci[j] + a * Bt[j]
    return C


def det_cof(M):
    # cofactor expansion along first row (different from Bareiss)
    n = len(M)
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    total = Fraction(0, 1)
    for j in range(n):
        minor = [[M[i][k] for k in range(n) if k != j] for i in range(1, n)]
        term = M[0][j] * det_cof(minor)
        if j % 2 == 1:
            term = -term
        total = total + term
    return total


def det_mod(M, p):
    # determinant modulo prime p via Gaussian elimination (independent)
    n = len(M)
    A = [[x % p for x in row] for row in M]
    det = 1
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] % p != 0:
                piv = r
                break
        if piv < 0:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        det = (det * A[col][col]) % p
        inv = pow(A[col][col], p - 2, p)
        for r in range(col + 1, n):
            if A[r][col] % p != 0:
                factor = (A[r][col] * inv) % p
                for c in range(col, n):
                    A[r][c] = (A[r][c] - factor * A[col][c]) % p
    return det % p


def charpoly_leverrier(A):
    # characteristic polynomial det(xI - A) via Leverrier trace recursion.
    # returns list c with c[k] = coefficient of x^(n-k), c[0] = 1.
    n = len(A)
    tr = [0] * (n + 1)
    P = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        P = matmul_int(P, A)
        t = 0
        for i in range(n):
            t += P[i][i]
        tr[k] = t
    c = [Fraction(1, 1)]
    for k in range(1, n + 1):
        total = Fraction(tr[k], 1)
        for i in range(1, k):
            total = total + c[i] * tr[k - i]
        ck = Fraction(-total.numerator, total.denominator * k)
        c.append(ck)
    return c


def root_mult_int(coeffs, lam):
    # multiplicity of integer root lam in poly with integer coeffs
    # (leading coeff first) via repeated synthetic division.
    count = 0
    cur = list(coeffs)
    while len(cur) > 1:
        n = len(cur) - 1
        acc = cur[0]
        b = [acc]
        for i in range(1, n):
            acc = cur[i] + lam * acc
            b.append(acc)
        rem = cur[n] + lam * acc
        if rem != 0:
            break
        count += 1
        cur = b
    return count


def floor_div_pos(a, b):
    # floor(a / b) for a >= 0, b > 0 without any division operator
    q = 0
    while (q + 1) * b <= a:
        q += 1
    return q


def comb2(x):
    return Fraction(x * (x - 1), 2)


def neg_triangles(S, i):
    n = len(S)
    t = 0
    for j in range(n):
        if j == i:
            continue
        for k in range(j + 1, n):
            if k == i:
                continue
            if S[i][j] * S[j][k] * S[k][i] == -1:
                t += 1
    return t


def q_count(S, i, j):
    n = len(S)
    q = 0
    for k in range(n):
        if k == i or k == j:
            continue
        if S[i][k] * S[j][k] == -1:
            q += 1
    return q


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        h.update(fh.read())
    return h.hexdigest()


# ---------------------------------------------------------------
# Section 1: artifact integrity
# ---------------------------------------------------------------
def section_integrity():
    say("== Section 1: artifact integrity (SHA-256 vs posted digests) ==")
    posted = {
        "vector1_nonexch_sdp.py":
            "9fab1c3091bd7980e4c2ddf9d7a5b87b7f0cd7af1826be7b9c107341ace249c3",
        "VECTOR1_FINDINGS.md":
            "e0cf2937d8531361f762f5fbe57412561ef342065e7124e64aadd4985ff97339",
    }
    for path, dig in posted.items():
        actual = sha256_file(path)
        check("sha256 " + path, actual == dig)
        say("  " + path + " sha256=" + actual + " match=" + str(actual == dig))


# ---------------------------------------------------------------
# Section 2: Seidel identities from raw definitions
# ---------------------------------------------------------------
def seidel_identity_trial(S, tag, full_q):
    n = len(S)
    S2 = matmul_int(S, S)
    ok_diag2 = all(S2[i][i] == n - 1 for i in range(n))
    check(tag + ": (S^2)_ii = n-1", ok_diag2)

    S3 = matmul_int(S2, S)
    ok_cube = True
    ok_mod4 = True
    expected_mod = (2 * comb2(n - 1).numerator) % 4
    for i in range(n):
        t_i = neg_triangles(S, i)
        if S3[i][i] != (n - 1) * (n - 2) - 4 * t_i:
            ok_cube = False
        if S3[i][i] % 4 != expected_mod:
            ok_mod4 = False
    check(tag + ": (S^3)_ii = (n-1)(n-2) - 4 t_i (raw triangle count)", ok_cube)
    check(tag + ": (S^3)_ii mod 4 = 2*C(n-1,2) mod 4 (universal law)", ok_mod4)
    tr3 = 0
    for i in range(n):
        tr3 += S3[i][i]
    check(tag + ": tr(S^3) mod 4 = n*2*C(n-1,2) mod 4",
          tr3 % 4 == (n * expected_mod) % 4)

    # M = (a^2+4a)I + 4S - S^2 = (a+2)^2 I - (S-2I)^2 with a = 7
    a = 7
    c1 = a * a + 4 * a
    c2 = (a + 2) * (a + 2)
    Sm2 = [[S[i][j] - (2 if i == j else 0) for j in range(n)] for i in range(n)]
    Sm2sq = matmul_int(Sm2, Sm2)
    ok_m = True
    for i in range(n):
        for j in range(n):
            m1 = (c1 if i == j else 0) + 4 * S[i][j] - S2[i][j]
            m2 = (c2 if i == j else 0) - Sm2sq[i][j]
            if m1 != m2:
                ok_m = False
    check(tag + ": M = 77I+4S-S^2 = 81I-(S-2I)^2 entrywise", ok_m)

    if full_q:
        ok_q = True
        for i in range(n):
            for j in range(n):
                if i != j:
                    if S2[i][j] != (n - 2) - 2 * q_count(S, i, j):
                        ok_q = False
        check(tag + ": (S^2)_ij = (n-2) - 2 q_ij (raw count)", ok_q)
    return S2, S3


def mod4_equivalence(S, a=7):
    # returns (equivalence_holds, all_q_even, all_M_entries_congr_3_mod4)
    n = len(S)
    S2 = matmul_int(S, S)
    all_q_even = True
    for i in range(n):
        for j in range(n):
            if i != j and q_count(S, i, j) % 2 != 0:
                all_q_even = False
    c = a * a + 4 * a
    all_m3 = True
    for i in range(n):
        for j in range(n):
            m = (c if i == j else 0) + 4 * S[i][j] - S2[i][j]
            if m % 4 != 3:
                all_m3 = False
    return (all_q_even == all_m3), all_q_even, all_m3


def section_seidel():
    say("== Section 2: Seidel identities from raw definitions ==")
    rng = Lcg(20261231)
    for n in (5, 8, 13):
        for t in range(3):
            S = rand_seidel(n, rng)
            seidel_identity_trial(S, "n=" + str(n) + " trial=" + str(t), True)
    for t in range(2):
        S = rand_seidel(75, rng)
        seidel_identity_trial(S, "n=75 trial=" + str(t), True)
        eq, qe, m3 = mod4_equivalence(S)
        check("n=75 trial=" + str(t) + ": M=3J (mod 4) iff all q_ij even",
              eq)
        say("  n=75 trial=" + str(t) + " all_q_even=" + str(qe) +
            " all_M=3mod4=" + str(m3))
    # positive case: all-plus Seidel matrix, n = 75
    S = all_plus_seidel(75)
    seidel_identity_trial(S, "n=75 all-plus", True)
    eq, qe, m3 = mod4_equivalence(S)
    check("n=75 all-plus: all q_ij even", qe)
    check("n=75 all-plus: M = 3J (mod 4) holds", m3)
    check("n=75 all-plus: equivalence", eq)
    # switched case
    S = switch_seidel(all_plus_seidel(75), 0)
    seidel_identity_trial(S, "n=75 switched", True)
    eq, qe, m3 = mod4_equivalence(S)
    check("n=75 switched: equivalence holds", eq)
    say("  n=75 switched all_q_even=" + str(qe) + " all_M=3mod4=" + str(m3))
    # specific constants
    check("74*73 = 5402", 74 * 73 == 5402)
    check("C(74,2) = 2701", comb2(74) == Q(2701))
    check("M_ii = 77 - 74 = 3", 77 - 74 == 3)


# ---------------------------------------------------------------
# Section 3: Cauchy-Schwarz multiplicity bound
# ---------------------------------------------------------------
def section_cs():
    say("== Section 3: CS multiplicity bound (independent derivation) ==")
    n = 75
    # (a) exact arithmetic for lam = -7
    num = n * (n - 1)
    den = 49 + n - 1
    check("5550/123 floor = 45", floor_div_pos(num, den) == 45)
    check("45*123 = 5535 <= 5550 < 46*123 = 5658",
          45 * 123 <= num and num < 46 * 123)
    max_mult = floor_div_pos(num, den)
    check("d >= n - max_mult = 30", n - max_mult == 30)
    check("d=20 needs mult >= 55 > 45 (impossible)", (n - 20) > max_mult)
    check("d=30 forces mult = 45 exactly", n - 30 == max_mult)
    sum_others = 7 * 45
    sumsq_others = num - 49 * 45
    check("remaining sum = 315", sum_others == 315)
    check("remaining sumsq = 3345", sumsq_others == 3345)
    check("CS strict: 315^2 = 99225 < 30*3345 = 100350",
          sum_others * sum_others < (n - 45) * sumsq_others)
    check("margin 630 = 2*315", 2 * sum_others == 630)
    check("315/7 = 45", Q(315, 7) == Q(45))
    for lam in (-1, -3, -5, -7):
        b = floor_div_pos(num, lam * lam + n - 1)
        say("  floor bound lam=" + str(lam) + ": m <= " + str(b))
    # (b) falsification hunt: scale-invariant form of the bound on random
    # rational multisets centered to sum 0:
    #   m * (lam^2 * n + T) <= n * T   for every value lam of multiplicity m
    rng = Lcg(777)
    bad = 0
    trials = 300
    for _ in range(trials):
        nn = 3 + (rng.next() % 8)
        xs = []
        for _ in range(nn):
            numr = (rng.next() % 21) - 10
            denr = 1 + (rng.next() % 5)
            xs.append(Fraction(numr, denr))
        s = Fraction(0, 1)
        for x in xs:
            s = s + x
        mean = Fraction(s.numerator, s.denominator * nn)
        xs = [x - mean for x in xs]
        T = Fraction(0, 1)
        for x in xs:
            T = T + x * x
        counts = {}
        for x in xs:
            counts[x] = counts.get(x, 0) + 1
        for lam, m in counts.items():
            lhs = m * (lam * lam * nn + T)
            rhs = nn * T
            if lhs > rhs:
                bad += 1
    check("multiset falsification hunt: 0 violations in " + str(trials) +
          " random centered rational multisets", bad == 0)
    # structured two-value multisets (tight family)
    bad2 = 0
    tested2 = 0
    for nn in range(3, 12):
        for m in range(1, nn):
            for aa in range(-5, 6):
                for bb in range(1, 4):
                    if aa == 0:
                        continue
                    lam = Fraction(aa, bb)
                    mu = Fraction(-m * aa, bb * (nn - m))
                    T = m * lam * lam + (nn - m) * mu * mu
                    lhs = m * (lam * lam * nn + T)
                    rhs = nn * T
                    tested2 += 1
                    if lhs > rhs:
                        bad2 += 1
    check("two-value multiset hunt: 0 violations in " + str(tested2) +
          " structured cases", bad2 == 0)
    # (c) exact eigenvalue multiplicities on random small Seidel matrices
    # via Leverrier char poly + synthetic division
    rng = Lcg(4242)
    bad3 = 0
    tested3 = 0
    for _ in range(25):
        nn = 6 + (rng.next() % 5)
        S = rand_seidel(nn, rng)
        c = charpoly_leverrier(S)
        ok_int = all(c[k].denominator == 1 for k in range(len(c)))
        check("leverrier char poly integer coeffs n=" + str(nn), ok_int)
        if not ok_int:
            continue
        ci = [int(c[k]) for k in range(len(c))]
        check("tr = 0 from char poly n=" + str(nn), ci[1] == 0)
        check("tr^2 = n(n-1) from char poly n=" + str(nn),
              ci[1] * ci[1] - 2 * ci[2] == nn * (nn - 1))
        for lam in range(-12, 13):
            m = root_mult_int(ci, lam)
            if m >= 1:
                tested3 += 1
                if m * (lam * lam + nn - 1) > nn * (nn - 1):
                    bad3 += 1
    check("seidel eigen-multiplicity hunt: 0 CS violations in " +
          str(tested3) + " exact integer eigenvalues", bad3 == 0)


# ---------------------------------------------------------------
# Section 4: spectral candidate (x+7)^45 (x^2-21x+109)^15
# ---------------------------------------------------------------
def section_spectral():
    say("== Section 4: spectral candidate adversarial analysis ==")
    s = 21
    p = 109
    check("pair sum = 21", s == 21)
    check("pair product = 109", p == 109)
    check("pair sumsq = s^2 - 2p = 223", s * s - 2 * p == 223)
    check("pair sumcubes = s^3 - 3ps = 2394", s * s * s - 3 * p * s == 2394)
    tr = -7 * 45 + 15 * s
    tr2 = 49 * 45 + 15 * 223
    tr3 = -343 * 45 + 15 * 2394
    check("candidate tr(S) = 0", tr == 0)
    check("candidate tr(S^2) = 5550 = 75*74", tr2 == 75 * 74)
    say("  candidate tr(S^3) = " + str(tr3))
    # positivity of the irrational roots, exact integer stand-ins:
    # r- = (21 - sqrt(5))/2 > 0  iff 21^2 > 5
    check("r- > 0 (21^2 = 441 > 5)", 21 * 21 > 5)
    # r- >= -7 iff 21 - sqrt(5) >= -14 iff 35 >= sqrt(5) iff 35^2 > 5
    check("r- >= -7 (35^2 = 1225 > 5)", 35 * 35 > 5)
    say("  candidate satisfies purely spectral constraints (tr, tr^2, PSD, mult)")
    # universal integer law: every (S^3)_ii = 2*C(74,2) - 4 t_i = 5402 - 4 t_i
    # so (S^3)_ii = 2 (mod 4) and tr(S^3) = 75*2 = 150 = 2 (mod 4)
    required = (75 * 2) % 4
    check("universal law: tr(S^3) = 2 (mod 4) for any 75x75 Seidel matrix",
          required == 2)
    check("candidate tr(S^3) = 20475 = 3 (mod 4)", tr3 % 4 == 3)
    check("CANDIDATE VIOLATES universal mod-4 law (not Seidel-realizable)",
          tr3 % 4 != required)
    say("  VERDICT: char poly (x+7)^45(x^2-21x+109)^15 satisfies tr/tr^2/PSD")
    say("  but tr(S^3) = 20475 = 3 (mod 4) contradicts the universal Seidel")
    say("  law tr(S^3) = 2 (mod 4); NO Seidel matrix realizes this spectrum.")


# ---------------------------------------------------------------
# Section 5: Gram determinants (adjudicate discrepancy)
# ---------------------------------------------------------------
def gram_det_multiset(k, a_den):
    pairs = [(i, j) for i in range(k) for j in range(i + 1, k)]
    npr = len(pairs)
    results = {}
    for mask in range(1 << npr):
        G = [[Fraction(1, 1)] * k for _ in range(k)]
        for idx in range(npr):
            i, j = pairs[idx]
            sg = 1 if ((mask >> idx) & 1) == 1 else -1
            v = Fraction(sg, a_den)
            G[i][j] = v
            G[j][i] = v
        d = det_cof(G)
        results[d] = results.get(d, 0) + 1
    return results


def section_gram():
    say("== Section 5: Gram determinant adjudication ==")
    # 3x3 equiangular triples, angle 1/7
    res3 = gram_det_multiset(3, 7)
    set3 = set(res3.keys())
    say("  3x3 distinct dets: " + str(sorted(str(x) for x in set3)))
    check("3x3 dets = {320/343, 324/343}",
          set3 == {Q(320, 343), Q(324, 343)})
    brief_vals = {Q(2048, 2401), Q(2112, 2401), Q(2160, 2401)}
    check("brief values NOT among 3x3 dets", not (brief_vals & set3))
    # integer version det(7I + S_3)
    ints3 = set()
    for mask in range(8):
        S3 = [[0] * 3 for _ in range(3)]
        pairs = [(0, 1), (0, 2), (1, 2)]
        for idx in range(3):
            i, j = pairs[idx]
            sg = 1 if ((mask >> idx) & 1) == 1 else -1
            S3[i][j] = sg
            S3[j][i] = sg
        M = [[(7 if i == j else 0) + S3[i][j] for j in range(3)]
             for i in range(3)]
        Mf = [[Q(M[i][j]) for j in range(3)] for i in range(3)]
        ints3.add(det_cof(Mf))
    check("det(7I+S_3) in {320, 324}", ints3 == {Q(320), Q(324)})
    # 4x4 equiangular Gram determinants
    res4 = gram_det_multiset(4, 7)
    set4 = set(res4.keys())
    say("  4x4 distinct dets (" + str(len(set4)) + " values): " +
        str(sorted(str(x) for x in set4)))
    for v in sorted(brief_vals, key=str):
        say("  brief value " + str(v) + " in 4x4 set: " + str(v in set4) +
            " (count " + str(res4.get(v, 0)) + " patterns)")
    check("2160/2401 is the all-plus 4x4 det", Q(2160, 2401) in set4)
    # 5x5 enumeration (denominator may reduce to 7^4 after cancellation)
    res5 = gram_det_multiset(5, 7)
    set5 = set(res5.keys())
    say("  5x5 distinct dets (" + str(len(set5)) + " values)")
    for v in sorted(brief_vals, key=str):
        say("  brief value " + str(v) + " in 5x5 set: " + str(v in set5))
    # factor claims from their findings
    check("2048 = 2^11", 2048 == 2 ** 11)
    check("2112 = 2^6*3*11", 2112 == 64 * 33)
    check("2160 = 2^4*3^3*5", 2160 == 16 * 135)
    # gcd via euclid
    def gcd(a, b):
        while b != 0:
            a, b = b, a % b
        return a
    check("gcd(2048,2112,2160) = 16",
          gcd(gcd(2048, 2112), 2160) == 16)


# ---------------------------------------------------------------
# Section 6: prior denominator factorizations
# ---------------------------------------------------------------
def section_priors():
    say("== Section 6: prior denominator factorizations ==")
    p7 = 7 * 7 * 7 * 7 * 7
    check("7^5 = 16807", p7 == 16807)
    check("18033911 = 7^5 * 1073", 18033911 == p7 * 1073)
    check("1073 = 29*37", 1073 == 29 * 37)
    check("45395707 = 7^5 * 2701", 45395707 == p7 * 2701)
    check("2701 = 37*73", 2701 == 37 * 73)
    check("2701 = C(74,2)", comb2(74) == Q(2701))
    check("226978535 = 7^5 * 13505", 226978535 == p7 * 13505)
    check("13505 = 5*2701", 13505 == 5 * 2701)
    for d in (18033911, 45395707, 226978535):
        check("denominator " + str(d) + " divisible by 37=(n-1)/2",
              d % 37 == 0)
    check("(n-1)/2 = 37", Q(74, 2) == Q(37))

    def v7(x):
        v = 0
        while x % 7 == 0:
            x = Fraction(x, 7).numerator
            v += 1
        return v, x
    for d in (18125, 1152, 308357):
        v, co = v7(d)
        say("  tail denominator " + str(d) + ": v7=" + str(v) +
            " cofactor=" + str(co))
    check("308357 = 7^3 * 899", 308357 == 343 * 899)
    check("899 = 29*31", 899 == 29 * 31)


# ---------------------------------------------------------------
# Section 7: SDP blindness witness adversarial analysis
# ---------------------------------------------------------------
def section_witness():
    say("== Section 7: real-SDP witness adversarial analysis (n=75, a=7) ==")
    n = 75
    a = Q(13, 14)
    b = Q(1, 14)
    # build posted witness G = I + S'/7 with S'_ij = 1/2
    G = [[Q(1) if i == j else Q(1, 14) for j in range(n)] for i in range(n)]
    ok_id = True
    for i in range(n):
        for j in range(n):
            exp = (a + b) if i == j else b
            if G[i][j] != exp:
                ok_id = False
    check("witness G = (13/14)I + (1/14)J entrywise", ok_id)
    ok_bound = True
    for i in range(n):
        for j in range(n):
            if i != j:
                if not (Q(-1, 7) <= G[i][j] <= Q(1, 7)):
                    ok_bound = False
    check("witness off-diag 1/14 within [-1/7, 1/7]", ok_bound)
    ok_sym = all(G[i][j] == G[j][i] for i in range(n) for j in range(n))
    check("witness symmetric", ok_sym)
    # 3x3 principal minor (all identical by constant off-diagonal)
    M3 = [[G[i][j] for j in (0, 1, 2)] for i in (0, 1, 2)]
    d3 = det_cof(M3)
    g = Q(1, 14)
    formula = Q(1) - 3 * g * g + 2 * g * g * g
    check("3x3 minor det = 338/343 > 0", d3 == Q(338, 343) and d3 > 0)
    check("3x3 minor formula 1-3g^2+2g^3 agrees", formula == d3)
    check("2704/2744 reduces to 338/343", Q(2704, 2744) == Q(338, 343))
    # lemma: det(aI + bJ) = a^(n-1) (a + n b), verified small n then applied
    ok_lemma = True
    for nn in range(2, 7):
        M = [[(a + b) if i == j else b for j in range(nn)] for i in range(nn)]
        d = det_cof(M)
        pw = Q(1)
        for _ in range(nn - 1):
            pw = pw * a
        f = pw * (a + b * nn)
        if d != f:
            ok_lemma = False
        # minimal polynomial (M - aI)(M - (a+nb)I) = 0
        c2 = a + b * nn
        A1 = [[M[i][j] - (a if i == j else Q(0)) for j in range(nn)]
              for i in range(nn)]
        A2 = [[M[i][j] - (c2 if i == j else Q(0)) for j in range(nn)]
              for i in range(nn)]
        P = matmul_frac(A1, A2)
        if not all(P[i][j] == 0 for i in range(nn) for j in range(nn)):
            ok_lemma = False
        # modular cross-check on cleared integer matrix 14M = 13I + J
        IM = [[(13 if i == j else 0) + 1 for j in range(nn)] for i in range(nn)]
        expect = 1
        for _ in range(nn - 1):
            expect = expect * 13
        expect = expect * (13 + nn)
        for pr in (1000003, 1000033):
            if det_mod(IM, pr) != expect % pr:
                ok_lemma = False
    check("lemma det(aI+bJ)=a^(n-1)(a+nb) + minpoly + modular cross-check",
          ok_lemma)
    # apply at n = 75
    pw = Q(1)
    for _ in range(74):
        pw = pw * a
    detG = pw * (a + b * 75)
    check("det(G) = (13/14)^74 * (44/7) != 0", detG != 0)
    say("  det(G) = " + str(detG))
    # modular cross-check of det(13I + J) at n = 75
    IM = [[(13 if i == j else 0) + 1 for j in range(n)] for i in range(n)]
    expect = 1
    for _ in range(74):
        expect = expect * 13
    expect = expect * 88
    ok_mod = True
    for pr in (1000003, 1000033, 1000037):
        if det_mod(IM, pr) != expect % pr:
            ok_mod = False
    check("det(13I+J) mod-prime cross-check at n=75", ok_mod)
    check("det(G) = 13^74*88 / 14^75 (cross-form)",
          detG == Q(expect, 14 ** 75))
    say("  FINDING: rank(G) = 75 (full) > d = 30; witness violates any")
    say("  relaxation constraint imposing rank(G) <= d.")
    # S' = 7(G - I) = -(1/2)I + (1/2)J; check -7 is NOT an eigenvalue
    Sp = [[Q(0) if i == j else Q(1, 2) for j in range(n)] for i in range(n)]
    ok_sp = True
    for i in range(n):
        for j in range(n):
            exp = (Q(-1, 2) + Q(1, 2)) if i == j else Q(1, 2)
            if Sp[i][j] != exp:
                ok_sp = False
    check("S' = -(1/2)I + (1/2)J entrywise", ok_sp)
    # det(S' + 7I) = det((13/2)I + (1/2)J) = (13/2)^74 * 44
    h = Q(13, 2)
    pw2 = Q(1)
    for _ in range(74):
        pw2 = pw2 * h
    detS7 = pw2 * (h + Q(1, 2) * 75)
    check("det(S'+7I) = (13/2)^74 * 44 != 0 (so -7 not an eigenvalue)",
          detS7 != 0 and detS7 == pw2 * Q(44))
    say("  FINDING: S' eigenvalues are -1/2 (mult 74) and 37 (mult 1);")
    say("  no (-7)-eigenspace exists; witness violates eigenspace conditioning.")
    # implied t_i from the posted S' = 1/2 witness
    T = [[0 if i == j else 1 for j in range(n)] for i in range(n)]
    T2 = matmul_int(T, T)
    ok_t2 = all(T2[i][j] == ((n - 1) if i == j else (n - 2))
                 for i in range(n) for j in range(n))
    check("(J-I)^2 = (n-2)J + I entrywise", ok_t2)
    T3 = matmul_int(T2, T)
    c3 = n * n - 3 * n + 3
    ok_t3 = all(T3[i][j] == ((c3 - 1) if i == j else c3)
                for i in range(n) for j in range(n))
    check("(J-I)^3 = (n^2-3n+3)J - I entrywise", ok_t3)
    check("(T^3)_ii = 5402", T3[0][0] == 5402)
    # scalar-cube identity verified on small n by direct Fraction matmul
    ok_sc = True
    for nn in range(3, 7):
        Sm = [[Q(0) if i == j else Q(1, 2) for j in range(nn)]
              for i in range(nn)]
        Tm = [[0 if i == j else 1 for j in range(nn)] for i in range(nn)]
        cube_f = matmul_frac(matmul_frac(Sm, Sm), Sm)
        cube_i = matmul_int(matmul_int(Tm, Tm), Tm)
        for i in range(nn):
            for j in range(nn):
                if cube_f[i][j] != Q(cube_i[i][j], 8):
                    ok_sc = False
    check("S'^3 = T^3 / 8 scalar identity (small n direct)", ok_sc)
    cube_ii = Q(T3[0][0], 8)
    check("(S'^3)_ii = 5402/8 = 2701/4", cube_ii == Q(2701, 4))
    t_implied = (Q(5402) - cube_ii) * Q(1, 4)
    check("implied t_i = 18907/16", t_implied == Q(18907, 16))
    say("  implied t_i = " + str(t_implied))
    posted_t = Q(2701, 2)
    check("POSTED t_i = 2701/2 is INCONSISTENT with S'=1/2 witness",
          t_implied != posted_t)
    say("  cross-mult evidence: 18907*2 = " + str(18907 * 2) +
        " vs 2701*16 = " + str(2701 * 16))
    # continuous triangle-count definition agrees
    t_cont = Q(0)
    half = Q(1, 2)
    for j in range(1, n):
        for k in range(j + 1, n):
            prod = Sp[0][j] * Sp[j][k] * Sp[k][0]
            t_cont = t_cont + (Q(1) - prod) * half
    check("continuous triangle count = 18907/16 (agrees)",
          t_cont == Q(18907, 16))
    # two-block +-1/2 search for (S'^3)_ii = 0 (achievability of 2701/2)
    hits = 0
    for aa in range(1, n):
        bb = n - aa
        for sigma in (1, -1):
            w = Q(sigma, 2)
            x = Q(-sigma, 2)
            w3 = w * w * w
            wx2 = w * x * x
            x3 = x * x * x
            xw2 = x * w * w
            totA = comb2(aa - 1) * w3 + Q((aa - 1) * bb) * wx2 + comb2(bb) * wx2
            totB = comb2(bb - 1) * x3 + Q((bb - 1) * aa) * xw2 + comb2(aa) * xw2
            if totA == 0 or totB == 0:
                hits += 1
    say("  two-block +-1/2 splits giving (S'^3)_ii = 0: " + str(hits))
    check("no two-block +-1/2 witness achieves t = 2701/2", hits == 0)


# ---------------------------------------------------------------
# Section 8: static analysis of vector1 script sections
# ---------------------------------------------------------------
def section_static():
    say("== Section 8: static analysis of vector1 script sections ==")
    with open("vector1_nonexch_sdp.py", "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    targets = [
        "verify_cauchy_schwarz_bound", "verify_seidel_identities",
        "build_mod4_obstruction", "build_sdp_blindness_witness",
        "build_nonexchangeable_block", "test_4th_clause_obstruction",
    ]
    mathelpers = ("mat_mul", "bareiss_det", "is_psd", "is_positive_definite",
                  "ldl_decompose", "mat_zeros", "mat_identity", "Fr", "fr")
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in targets:
            nums = 0
            strs = 0
            calls = 0
            matcalls = 0
            for nd in ast.walk(node):
                if isinstance(nd, ast.Constant):
                    if isinstance(nd.value, str):
                        strs += 1
                    elif isinstance(nd.value, int):
                        nums += 1
                elif isinstance(nd, ast.Call):
                    calls += 1
                    f = nd.func
                    nm = ""
                    if isinstance(f, ast.Name):
                        nm = f.id
                    elif isinstance(f, ast.Attribute):
                        nm = f.attr
                    if nm in mathelpers:
                        matcalls += 1
            say("  " + node.name + ": numeric_consts=" + str(nums) +
                " string_consts=" + str(strs) + " total_calls=" + str(calls) +
                " matrix_or_fraction_helper_calls=" + str(matcalls))
            if node.name == "test_4th_clause_obstruction":
                check("1B section performs ZERO matrix/fraction computation",
                      matcalls == 0 and nums == 0)
            if node.name == "build_mod4_obstruction":
                check("mod-4 section performs ZERO matrix computation",
                      matcalls == 0)


# ---------------------------------------------------------------
def main():
    section_integrity()
    section_seidel()
    section_cs()
    section_spectral()
    section_gram()
    section_priors()
    section_witness()
    section_static()
    say("")
    say("== SUMMARY ==")
    say("checks passed: " + str(PASS[0]) + ", failed: " + str(FAIL[0]))
    out = "\n".join(LINES)
    print(out)
    return out


if __name__ == "__main__":
    main()
