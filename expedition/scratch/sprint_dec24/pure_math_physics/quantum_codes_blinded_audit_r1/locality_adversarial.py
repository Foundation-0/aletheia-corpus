"""Adversarial test of the two-body estimates (7) of CANDIDATE_REPORT.md.

For an arbitrary weight-two Hermitian H = sum_{i<j} sum_{ab} B_ij[a][b] s_a^i s_b^j
with tau(H^2) = sum ||B_ij||_F^2 = 1, the report claims
   tau(H^3)^2 <= 8 - 23/(2n),  ||(H^2)_4||^2 <= 6(1-2/n),  ||H^2||^2 <= 25.
1. Closed-form coefficient formulas are validated against explicit 2^n matrices (n=3,4).
2. Random restarts + hill climbing try to exceed the three constants for n=3..12.
Pure stdlib (floats).
"""
import itertools
import math
import random
import sys

sys.path.insert(0, "")  # no-op under -I; formulas below are self-contained

PAULI = {
    0: [[1, 0], [0, 1]],
    1: [[0, 1], [1, 0]],
    2: [[0, -1j], [1j, 0]],
    3: [[1, 0], [0, -1]],
}


def kron(A, B):
    return [[a * b for a in ra for b in rb] for ra in A for rb in B]


def word_mat(word):
    M = [[1]]
    for l in word:
        M = kron(M, PAULI[l])
    return M


def mm(A, B):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(r, c)) for c in Bt] for r in A]


def tau(A):
    return sum(A[i][i] for i in range(len(A))).real / len(A)


def coeffs(A, n):
    out = {}
    for w in itertools.product(range(4), repeat=n):
        Fm = word_mat(w)
        out[w] = sum(A[i][k] * Fm[k][i] for i in range(len(A)) for k in range(len(A))) / len(A)
    return out


def edges(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def getB(B, i, j):
    if i < j:
        return B[(i, j)]
    M = B[(j, i)]
    return [[M[b][a] for b in range(3)] for a in range(3)]


def m3(A, C):
    return [[sum(A[a][k] * C[k][b] for k in range(3)) for b in range(3)] for a in range(3)]


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def cof3(M):
    C = [[0.0] * 3 for _ in range(3)]
    for a in range(3):
        for b in range(3):
            r = [x for x in range(3) if x != a]
            c = [x for x in range(3) if x != b]
            C[a][b] = (-1) ** (a + b) * (M[r[0]][c[0]] * M[r[1]][c[1]] - M[r[0]][c[1]] * M[r[1]][c[0]])
    return C


def fro2(M):
    return sum(x * x for r in M for x in r)


def quantities(B, n):
    """tau(H^3), ||(H^2)_4||^2, ||H^2||^2 from the B matrices (normalised so sum fro2 = 1)."""
    # cubic
    tri = 0.0
    for i, j, k in itertools.combinations(range(n), 3):
        M = m3(m3(getB(B, i, j), getB(B, j, k)), getB(B, k, i))
        tri += 6 * (M[0][0] + M[1][1] + M[2][2])
    rep = -6 * sum(det3(B[e]) for e in B)
    cubic = tri + rep
    # weight four
    w4 = 0.0
    for i, j, k, l in itertools.combinations(range(n), 4):
        Bij, Bkl = getB(B, i, j), getB(B, k, l)
        Bik, Bjl = getB(B, i, k), getB(B, j, l)
        Bil, Bjk = getB(B, i, l), getB(B, j, k)
        for a, b, c, d in itertools.product(range(3), repeat=4):
            T = 2 * (Bij[a][b] * Bkl[c][d] + Bik[a][c] * Bjl[b][d] + Bil[a][d] * Bjk[b][c])
            w4 += T * T
    # weight two: edge (i,j) coefficient 2 sum_k B_ik B_kj - 2 cof(B_ij)
    w2 = 0.0
    for (i, j) in edges(n):
        S = [[0.0] * 3 for _ in range(3)]
        for k in range(n):
            if k in (i, j):
                continue
            Pk = m3(getB(B, i, k), getB(B, k, j))
            S = [[S[a][b] + 2 * Pk[a][b] for b in range(3)] for a in range(3)]
        C = cof3(B[(i, j)])
        S = [[S[a][b] - 2 * C[a][b] for b in range(3)] for a in range(3)]
        w2 += fro2(S)
    total = sum(fro2(B[e]) for e in B)
    return cubic, w4, total ** 2 + w2 + w4


def explicit(B, n):
    d = 1 << n
    H = [[0j] * d for _ in range(d)]
    for (i, j), M in B.items():
        for a in range(3):
            for b in range(3):
                if M[a][b] == 0:
                    continue
                w = [0] * n
                w[i], w[j] = a + 1, b + 1
                Wm = word_mat(w)
                for x in range(d):
                    for y in range(d):
                        H[x][y] += M[a][b] * Wm[x][y]
    H2 = mm(H, H)
    cubic = tau(mm(H2, H))
    c2 = coeffs(H2, n)
    w4 = sum(abs(v) ** 2 for w, v in c2.items() if sum(1 for l in w if l) == 4)
    odd = sum(abs(v) ** 2 for w, v in c2.items() if sum(1 for l in w if l) % 2)
    hs = sum(abs(v) ** 2 for v in c2.values())
    return cubic, w4, hs, odd


def randB(rng, n, kind="gauss"):
    B = {}
    for e in edges(n):
        B[e] = [[rng.gauss(0, 1) for _ in range(3)] for _ in range(3)]
    s = math.sqrt(sum(fro2(M) for M in B.values()))
    return {e: [[x / s for x in r] for r in M] for e, M in B.items()}


def normalize(B):
    s = math.sqrt(sum(fro2(M) for M in B.values()))
    return {e: [[x / s for x in r] for r in M] for e, M in B.items()}


def main():
    rng = random.Random(12345)
    print("Validation of closed forms against explicit matrices")
    worst = 0.0
    for n in (3, 4):
        for _ in range(4):
            B = randB(rng, n)
            q = quantities(B, n)
            ex = explicit(B, n)
            dev = max(abs(q[0] - ex[0]), abs(q[1] - ex[1]), abs(q[2] - ex[2]))
            worst = max(worst, dev, ex[3])
    print("  max |closed - explicit| and odd-weight mass of H^2: %.3e" % worst)
    ok = worst < 1e-9
    print("Hill climbing on the three ratios (B normalised, a=1)")
    for n in range(3, 13):
        C3 = 8 - 23 / (2 * n)
        C4 = 6 * (1 - 2 / n)
        best = [0.0, 0.0, 0.0]
        restarts = 6 if n <= 8 else 3
        steps = 300 if n <= 8 else 120
        for target in range(3):
            for _ in range(restarts):
                # structured and random starts
                B = randB(rng, n)
                if rng.random() < 0.5:
                    B = normalize({e: [[(1.0 if a == b == 2 else 0.0) + 0.3 * rng.gauss(0, 1)
                                        for b in range(3)] for a in range(3)] for e in edges(n)})
                val = quantities(B, n)
                f = val[0] ** 2 if target == 0 else val[target]
                scale = 0.3
                for _ in range(steps):
                    B2 = normalize({e: [[x + scale * rng.gauss(0, 1) * (1 if rng.random() < 0.3 else 0)
                                         for x in r] for r in M] for e, M in B.items()})
                    v2 = quantities(B2, n)
                    f2 = v2[0] ** 2 if target == 0 else v2[target]
                    if f2 > f:
                        B, f = B2, f2
                    else:
                        scale *= 0.985
                best[target] = max(best[target], f)
        line = ("  n=%2d  max tau(H^3)^2=%.4f (bound %.4f)  max ||(H^2)_4||^2=%.4f (bound %.4f)"
                "  max ||H^2||^2=%.4f (bound 25)" % (n, best[0], C3, best[1], C4, best[2]))
        viol = best[0] > C3 + 1e-9 or best[1] > C4 + 1e-9 or best[2] > 25
        ok = ok and not viol
        print(line + ("  VIOLATION" if viol else "  ok"))
    # the complete ZZ graph (near-extremal family for the cubic)
    for n in (9, 13, 25):
        val = 8 * (n - 2) ** 2 / (n * (n - 1))
        print("  complete ZZ graph n=%d: tau(H^3)^2 = %.4f vs bound %.4f" % (n, val, 8 - 23 / (2 * n)))
        ok = ok and val <= 8 - 23 / (2 * n)
    print("LOCALITY RESULT", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
