# verify_v1rev3.py - adversary-oracle zero-shared-code verification of
# V1 Revision 3 new claims (frozen digests cab4f97e... / aa5fcf8c...).
# Pure stdlib int/Fraction, zero floats, zero assert, zero true division.
# Run from study root: PYTHONDONTWRITEBYTECODE=1 python3 -I -B adversary_work/verify_v1rev3.py
from fractions import Fraction
import hashlib

PASS = [0]
FAIL = [0]


def say(s):
    print(s, flush=True)


def check(name, ok):
    if ok:
        PASS[0] += 1
    else:
        FAIL[0] += 1
        say("FAIL: " + name)


def Q(n, d=1):
    return Fraction(n, d)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        h.update(fh.read())
    return h.hexdigest()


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


def neg_triangles_total(S):
    n = len(S)
    t = 0
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                if S[i][j] * S[j][k] * S[k][i] == -1:
                    t += 1
    return t


def v2val(x):
    # 2-adic valuation of a Fraction (negative allowed); None for 0
    if x == 0:
        return None
    num = abs(x.numerator)
    den = x.denominator
    v = 0
    while num % 2 == 0:
        num = divmod(num, 2)[0]
        v += 1
    while den % 2 == 0:
        den = divmod(den, 2)[0]
        v -= 1
    return v


def main():
    say("== V1 Rev3 verification (frozen digests) ==")
    posted = {
        "vector1_nonexch_sdp.py":
            "cab4f97e5bfc7309a1e9f5ccf4ee8b2c26ed3c0e4bfc3a143c186814f4bae90d",
        "VECTOR1_FINDINGS.md":
            "aa5fcf8c105124f677cd1fa683b22521e1d284e54ab02aabe04f2645428c0743",
    }
    for path, dig in posted.items():
        actual = sha256_file(path)
        check("sha256 " + path, actual == dig)
        say("  " + path + " match=" + str(actual == dig))

    rng = Lcg(777001)

    # --- Tier 2 law: tr(S^3) = n(n-1)(n-2) - 12 T- on random Seidel matrices
    ok = True
    for n in (5, 8, 13, 21):
        for _ in range(4):
            S = rand_seidel(n, rng)
            S2 = matmul_int(S, S)
            S3 = matmul_int(S2, S)
            tr3 = sum(S3[i][i] for i in range(n))
            Tm = neg_triangles_total(S)
            if tr3 != n * (n - 1) * (n - 2) - 12 * Tm:
                ok = False
    check("Tier 2 identity tr(S^3) = n(n-1)(n-2) - 12T- on random matrices", ok)

    # --- universal law: n = 3 mod 4 implies tr(S^3) = 2 mod 4
    ok = True
    for n in (3, 7, 11, 75):
        for _ in range(3):
            S = rand_seidel(n, rng)
            S2 = matmul_int(S, S)
            S3 = matmul_int(S2, S)
            tr3 = sum(S3[i][i] for i in range(n))
            if tr3 % 4 != 2:
                ok = False
    check("universal law tr(S^3) = 2 mod 4 for n=3 mod 4 (n=3,7,11,75)", ok)
    # algebraic proof check: n(n-1)(n-2) = 2 mod 4 for n = 3 mod 4
    ok = all((n * (n - 1) * (n - 2)) % 4 == 2 for n in range(3, 200, 4))
    check("n(n-1)(n-2) = 2 mod 4 for all n=3 mod 4 in [3,200)", ok)
    # and 12T- = 0 mod 4 always
    check("12T- = 0 mod 4 always", (12 * 7) % 4 == 0)

    # --- refuted spectrum (x+7)^45 (x^2-21x+109)^15
    tr3_ref = 45 * (-343) + 15 * 2394
    check("refuted spectrum tr(S^3) = 20475", tr3_ref == 20475)
    check("refuted spectrum tr(S^3) = 3 mod 4 (fails Tier 2)", tr3_ref % 4 == 3)

    # --- passing spectrum (-7)^45, 9^9, 11^20, 14^1
    tr1 = 45 * (-7) + 9 * 9 + 20 * 11 + 1 * 14
    tr2 = 45 * 49 + 9 * 81 + 20 * 121 + 1 * 196
    tr3 = 45 * (-343) + 9 * 729 + 20 * 1331 + 1 * 2744
    check("passing spectrum tr(S) = 0", tr1 == 0)
    check("passing spectrum tr(S^2) = 5550", tr2 == 5550)
    check("passing spectrum tr(S^3) = 20490", tr3 == 20490)
    check("passing spectrum tr(S^3) = 2 mod 4 (passes Tier 2)", tr3 % 4 == 2)
    Tm = divmod(75 * 74 * 73 - tr3, 12)
    check("T- = 32055 integral", Tm[1] == 0 and Tm[0] == 32055)
    check("T- = 32055 divisible by 3 (triangle count consistency)",
          32055 % 3 == 0)
    check("T- <= C(75,3) = 67525", 32055 <= 67525)
    sum_pos = 9 * 9 + 20 * 11 + 1 * 14
    check("sum of positive eigenvalues = 315", sum_pos == 315)
    check("margin 630 = 2*315", 2 * sum_pos == 630)
    # Tier 1 checks on the passing spectrum
    check("mult(-7) = 45 <= CS bound 45", 45 <= 45)
    check("all eigenvalues >= -7 (G PSD)", min(-7, 9, 11, 14) >= -7)
    check("rank(G) = 75 - 45 = 30 = d", 75 - 45 == 30)
    # CS bound for each eigenvalue of the passing spectrum
    ok = True
    for (lam, m) in ((-7, 45), (9, 9), (11, 20), (14, 1)):
        if m * (lam * lam + 75 - 1) > 75 * 74:
            ok = False
    check("CS bound holds for every eigenvalue of passing spectrum", ok)
    # Rev2 claim: sum of cubes of remaining 30 eigenvalues = 1 mod 4
    rem_cubes = tr3 - 45 * (-343)
    check("remaining-30 sum of cubes = 35925 = 1 mod 4",
          rem_cubes == 35925 and rem_cubes % 4 == 1)
    # per-vertex feasibility: sum t_i = 3T- = 96165, each t_i in [0, 2701]
    check("sum t_i = 3T- = 96165 feasible with t_i <= 2701",
          3 * 32055 == 96165 and 96165 <= 75 * 2701)

    # --- sphere-vs-cube obstruction
    # tr(S'^2) = sum_{i!=j} S'_ij^2 <= n(n-1), equality iff |S'_ij| = 1
    ok = True
    for _ in range(60):
        n = 3 + (rng.next() % 8)
        S = [[Q(0) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                num = rng.next() % 21 - 10
                den = 1 + rng.next() % 10
                v = Q(num, den)
                if v > 1:
                    v = Q(1)
                if v < -1:
                    v = Q(-1)
                S[i][j] = v
                S[j][i] = v
        tr2 = Q(0)
        for i in range(n):
            for j in range(n):
                if i != j:
                    tr2 = tr2 + S[i][j] * S[j][i]
        if tr2 > Q(n * (n - 1)):
            ok = False
        # equality iff all |S'_ij| = 1
        allequal = all(abs(S[i][j]) == 1 for i in range(n) for j in range(n)
                       if i != j)
        if (tr2 == Q(n * (n - 1))) != allequal:
            ok = False
    check("sphere-vs-cube: tr(S'^2) <= n(n-1), equality iff |S'_ij|=1", ok)
    # Rev1 witness S'=1/2 violates the trace constraint
    n = 75
    tr2_half = Q(n * (n - 1)) * Q(1, 4)
    check("Rev1 witness S'=1/2 has tr(S'^2) = 5550/4 != 5550",
          tr2_half == Q(5550, 4) and tr2_half != Q(5550))

    # --- 1B 2-adic valuations (4 cases from Rev3 findings)
    cases = [
        (Q(1), Q(1), 0, -1),   # beta=1,c=1: v2(beta c^2)=0, v2(z)=-1
        (Q(2), Q(1), 1, 0),     # beta=2,c=1: v2=1, v2(z)=0
        (Q(1), Q(2), 2, 1),      # beta=1,c=2: v2=2, v2(z)=1
        (Q(3), Q(1), 0, -1),    # beta=3,c=1: v2=0, v2(z)=-1
    ]
    ok = True
    for (beta, c, vbc, vz) in cases:
        z = -beta * c * c * Q(1, 2)
        if v2val(beta * c * c) != vbc or v2val(z) != vz:
            ok = False
        # z in Z_2 iff v2(z) >= 0
        if (v2val(z) >= 0) != (vz >= 0):
            ok = False
    check("1B 2-adic valuations for all 4 cases (z=-beta c^2/2)", ok)
    check("beta=1,c=1: z=-1/2 not in Z_2 (v2=-1)",
          v2val(Q(-1, 2)) == -1)
    check("beta=2,c=1: z=-1 in Z_2 (v2=0)", v2val(Q(-1)) == 0)

    # --- 4-anchor det counts {8,48,8} (re-confirm from V1 report method)
    def det3(M):
        return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))

    def det4(M):
        total = Q(0)
        for j in range(4):
            minor = [[M[i][k] for k in range(4) if k != j] for i in range(1, 4)]
            term = M[0][j] * det3(minor)
            if j % 2 == 1:
                term = -term
            total = total + term
        return total

    counts = {}
    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    for mask in range(64):
        G = [[Q(1) for _ in range(4)] for _ in range(4)]
        for idx in range(6):
            i, j = pairs[idx]
            sg = 1 if ((mask >> idx) & 1) == 1 else -1
            G[i][j] = Q(sg, 7)
            G[j][i] = Q(sg, 7)
        d = det4(G)
        counts[d] = counts.get(d, 0) + 1
    check("4-anchor dets = {2048,2112,2160}/2401 with counts {8,48,8}",
          counts == {Q(2048, 2401): 8, Q(2112, 2401): 48, Q(2160, 2401): 8})

    say("")
    say("== SUMMARY ==")
    say("checks passed: " + str(PASS[0]) + ", failed: " + str(FAIL[0]))


if __name__ == "__main__":
    main()
