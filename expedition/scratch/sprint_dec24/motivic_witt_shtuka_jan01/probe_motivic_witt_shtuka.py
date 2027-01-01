#!/usr/bin/env python3
"""Exact-Arithmetic Discovery Oracle for #9404:
Motivic Witt-Carry x Absolute Shtuka x Stepanov Anomaly Farming & Definition Search.

Collides four verified pillars:
  1. math0#670 (W_2(F_p) Witt-carry S_1 block-merge homomorphism & Witt-length law)
  2. math0#674 (Metallic-clock mod p^2 Witt-carry law, det = -1 vs elliptic det = p)
  3. math0#673 (PGL_n char-p Koszul extinction & codim p-1 threshold)
  4. [REDACTED_SECRET:private_org_ref] (PlaceLattices SNF index + definition#75 Stepanov-Shtuka)

Strict exact arithmetic: stdlib int/Fraction ONLY, ZERO floats, ZERO bare assert statements.
Verified byte-identical across: python3 -I -B, python3 -I -O -B, python3 -I -B -W error.
"""

from fractions import Fraction
import math


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# ---------------------------------------------------------------------------
# 1. Core Exact Number-Theoretic, Polynomial, and Matrix Primitives
# ---------------------------------------------------------------------------
def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def primes_between(lo: int, hi: int) -> list[int]:
    return [p for p in range(lo, hi + 1) if is_prime(p)]


def inv_mod(a: int, m: int) -> int:
    return pow(a, -1, m)


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def fermat_quotient(a: int, p: int) -> int:
    p2 = p * p
    num = (pow(a, p - 1, p2) - 1) % p2
    check(num % p == 0, f"Fermat quotient divisibility failed for a={a}, p={p}")
    return (num // p) % p


def poly_add(a: list[int], b: list[int], m: int) -> list[int]:
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % m for i in range(n)]
    while res and res[-1] == 0:
        res.pop()
    return res


def poly_sub(a: list[int], b: list[int], m: int) -> list[int]:
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % m for i in range(n)]
    while res and res[-1] == 0:
        res.pop()
    return res


def poly_mul(a: list[int], b: list[int], m: int) -> list[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
    res = [x % m for x in res]
    while res and res[-1] == 0:
        res.pop()
    return res


def poly_deriv(a: list[int], m: int) -> list[int]:
    if len(a) <= 1:
        return []
    res = [(i * a[i]) % m for i in range(1, len(a))]
    while res and res[-1] == 0:
        res.pop()
    return res


def poly_pow(a: list[int], e: int, m: int) -> list[int]:
    res, base = [1], list(a)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base, m)
        base = poly_mul(base, base, m)
        e >>= 1
    return res


def poly_divmod(P: list[int], D: list[int], m: int) -> tuple[list[int], list[int]]:
    rem = list(P)
    dD = len(D) - 1
    inv_lc = inv_mod(D[-1] % m, m)
    q = [0] * max(0, len(rem) - dD)
    while len(rem) >= len(D):
        c = (rem[-1] * inv_lc) % m
        sh = len(rem) - 1 - dD
        q[sh] = c
        for i in range(len(D)):
            rem[sh + i] = (rem[sh + i] - c * D[i]) % m
        while rem and rem[-1] == 0:
            rem.pop()
    while q and q[-1] == 0:
        q.pop()
    return q, rem


def poly_compose(f: list[int], h: list[int], m: int) -> list[int]:
    res: list[int] = []
    hp = [1]
    for c in f:
        if c % m != 0:
            res = poly_add(res, [(c * x) % m for x in hp], m)
        hp = poly_mul(hp, h, m)
    return res


def hasse_deriv_poly(P: list[int], k: int, m: int) -> list[int]:
    if k == 0:
        out = [c % m for c in P]
    elif len(P) <= k:
        return []
    else:
        out = [(math.comb(n, k) * P[n]) % m for n in range(k, len(P))]
    while out and out[-1] == 0:
        out.pop()
    return out


def eval_poly(P: list[int], x: int, m: int) -> int:
    acc = 0
    for c in reversed(P):
        acc = (acc * x + c) % m
    return acc


def mat_mul(A: list[list[int]], B: list[list[int]], m: int) -> list[list[int]]:
    n, k, mid = len(A), len(B[0]), len(B)
    return [[sum(A[i][r] * B[r][j] for r in range(mid)) % m for j in range(k)] for i in range(n)]


def mat_pow(A: list[list[int]], e: int, m: int) -> list[list[int]]:
    n = len(A)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    base = [[x % m for x in row] for row in A]
    while e > 0:
        if e & 1:
            res = mat_mul(res, base, m)
        base = mat_mul(base, base, m)
        e >>= 1
    return res


def kron(A: list[list[int]], B: list[list[int]], m: int) -> list[list[int]]:
    rA, cA = len(A), len(A[0])
    rB, cB = len(B), len(B[0])
    out = [[0] * (cA * cB) for _ in range(rA * rB)]
    for i in range(rA):
        for j in range(cA):
            for u in range(rB):
                for v in range(cB):
                    out[i * rB + u][j * cB + v] = (A[i][j] * B[u][v]) % m
    return out


def sym_power_2x2(M: list[list[int]], k: int, m: int) -> list[list[int]]:
    a, b = M[0][0], M[0][1]
    c, d = M[1][0], M[1][1]
    S = [[0] * (k + 1) for _ in range(k + 1)]
    for j in range(k + 1):
        poly = [1]
        for _ in range(k - j):
            nxt = [0] * (len(poly) + 1)
            for idx, val in enumerate(poly):
                nxt[idx] = (nxt[idx] + val * a) % m
                nxt[idx + 1] = (nxt[idx + 1] + val * c) % m
            poly = nxt
        for _ in range(j):
            nxt = [0] * (len(poly) + 1)
            for idx, val in enumerate(poly):
                nxt[idx] = (nxt[idx] + val * b) % m
                nxt[idx + 1] = (nxt[idx + 1] + val * d) % m
            poly = nxt
        for i in range(k + 1):
            S[i][j] = poly[i] % m
    return S


def mat_rank_mod_p(M: list[list[int]], p: int) -> int:
    A = [[x % p for x in row] for row in M]
    rows = len(A)
    if rows == 0:
        return 0
    cols = len(A[0])
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = inv_mod(A[r][c], p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(cols)]
        r += 1
    return r


def det_exact_fraction(M: list[list[Fraction]]) -> Fraction:
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if A[i][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        pv = A[c][c]
        det *= pv
        for i in range(c + 1, n):
            if A[i][c] != 0:
                fac = A[i][c] / pv
                for j in range(c, n):
                    A[i][j] -= fac * A[c][j]
    return det


def snf_padic(L: list[list[int]], p: int, e: int) -> list[int]:
    """Exact p-adic Smith Normal Form valuations (< e) of L over Z/p^e Z."""
    pe = p ** e
    rows, cols = len(L), len(L[0])
    Mat = [[x % pe for x in row] for row in L]

    def vp(x: int) -> int:
        if x % pe == 0:
            return e
        v = 0
        while x % p == 0:
            v += 1
            x //= p
        return v

    r = 0
    dvp: list[int] = []
    while r < rows and r < cols:
        best_v = e
        best_pos = None
        for i in range(r, rows):
            for j in range(r, cols):
                v = vp(Mat[i][j])
                if v < best_v:
                    best_v = v
                    best_pos = (i, j)
                    if best_v == 0:
                        break
            if best_v == 0:
                break
        if best_pos is None:
            break
        pi, pj = best_pos
        if pi != r:
            Mat[r], Mat[pi] = Mat[pi], Mat[r]
        if pj != r:
            for i in range(rows):
                Mat[i][r], Mat[i][pj] = Mat[i][pj], Mat[i][r]
        pv = p ** best_v
        inv_u = inv_mod(Mat[r][r] // pv, pe)
        for j in range(r, cols):
            Mat[r][j] = (Mat[r][j] * inv_u) % pe
        for i in range(r + 1, rows):
            if Mat[i][r] != 0:
                q = Mat[i][r] // pv
                for j in range(r, cols):
                    Mat[i][j] = (Mat[i][j] - q * Mat[r][j]) % pe
        for j in range(r + 1, cols):
            if Mat[r][j] != 0:
                q = Mat[r][j] // pv
                for i in range(r, rows):
                    Mat[i][j] = (Mat[i][j] - q * Mat[i][r]) % pe
        dvp.append(best_v)
        r += 1
    return dvp


# ---------------------------------------------------------------------------
# 2. Elliptic Curves & Exact Kedlaya / Monsky-Washnitzer Frobenius mod p^2
# ---------------------------------------------------------------------------
CURVES = {
    # CM curves (4 distinct CM models + quadratic twist pair 32a1 / E5)
    "32a1":  (0, 0, 0, -1, 0),       # y^2 = x^3 - x, j=1728, CM Z[i]
    "E5":    (0, 0, 0, -25, 0),      # y^2 = x^3 - 25x (Herbert math0#623), CM Z[i] twist 5
    "27a1":  (0, 0, 1, 0, -7),       # y^2 + y = x^3 - 7, j=0, CM Z[zeta_3]
    "144a1": (0, 0, 0, 0, -1),       # y^2 = x^3 - 1, j=0, CM Z[zeta_3]
    "49a1":  (1, -1, 0, -2, -1),     # y^2 + xy = x^3 - x^2 - 2x - 1, j=-3375, CM Q(sqrt(-7))
    # Non-CM curves (including 5-isogenous pair 11a1 / 11a3)
    "11a1":  (0, -1, 1, -10, -20),   # X_0(11), N=11
    "11a3":  (0, -1, 1, 0, 0),       # 5-isogenous to 11a1, N=11
    "37a1":  (0, 0, 1, -1, 0),       # N=37, rank 1
    "14a1":  (1, 0, 1, 4, -6),       # N=14
    "15a1":  (1, 1, 1, -10, -10),    # N=15
}
CM_NAMES = {"32a1", "E5", "27a1", "144a1", "49a1"}


def curve_invariants(coeffs: tuple[int, int, int, int, int]) -> tuple[int, int, int, int, int, Fraction]:
    a1, a2, a3, a4, a6 = coeffs
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6
    delta = -b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return c4, c6, delta, -27 * c4, -54 * c6, Fraction(c4 * c4 * c4, delta)


def count_ap(coeffs: tuple[int, int, int, int, int], p: int) -> int:
    _, _, _, A, B, _ = curve_invariants(coeffs)
    Ap, Bp = A % p, B % p
    return -sum(legendre((x * x * x + Ap * x + Bp) % p, p) for x in range(p))


def kedlaya_frob_mod_p2(A: int, B: int, p: int) -> list[list[int]]:
    """Exact 2x2 crystalline Frobenius Phi_crys mod p^2 on H^1_dR(E / Z/p^2 Z)
    in basis {omega = dx/(2y), eta = x dx/(2y)} for y^2 = x^3 + A x + B (p >= 5, good)."""
    N = 8
    M = p ** N
    f = [B % M, A % M, 0, 1]
    fp = [A % M, 0, 3 % M]
    delta0 = (4 * A * A * A + 27 * B * B) % M
    inv_d = inv_mod(delta0, M)
    v_bez = [(4 * A * A * inv_d) % M, (-9 * B * inv_d) % M, (6 * A * inv_d) % M]

    fxp = [0] * (3 * p + 1)
    fxp[0], fxp[p], fxp[3 * p] = B % M, A % M, 1
    f_pow_p = poly_pow(f, p, M)
    diff = poly_sub(fxp, f_pow_p, M)

    K = 4
    fp_pows = [[1]]
    diff_pows = [[1]]
    for _ in range(K):
        fp_pows.append(poly_mul(fp_pows[-1], f_pow_p, M))
        diff_pows.append(poly_mul(diff_pows[-1], diff, M))

    S: list[int] = []
    for k in range(K + 1):
        num, den = 1, 1
        for j in range(k):
            num *= -(2 * j + 1)
            den *= 2 * (j + 1)
        ck = (num * inv_mod(den, M)) % M
        term = [(ck * c) % M for c in poly_mul(diff_pows[k], fp_pows[K - k], M)]
        S = poly_add(S, term, M)

    m_max = K * p + (p - 1) // 2

    def reduce_form(P_init: list[int]) -> tuple[int, int]:
        P = list(P_init)
        dvp = 0

        def normalize(poly: list[int], d: int) -> tuple[list[int], int]:
            while d > 0 and poly and all(c % p == 0 for c in poly):
                poly = [c // p for c in poly]
                d -= 1
            return poly, d

        for m in range(m_max, 0, -1):
            Q, R = poly_divmod(P, f, M)
            if not R:
                P = Q
                continue
            _, B1 = poly_divmod(poly_mul(R, v_bez, M), f, M)
            A1, rem_chk = poly_divmod(poly_sub(R, poly_mul(B1, fp, M), M), f, M)
            check(not rem_chk, f"Bezout reduction remainder nonzero at p={p}, m={m}")
            B1p = poly_deriv(B1, M)
            denom, vp_d = 2 * m - 1, 0
            while denom % p == 0:
                vp_d += 1
                denom //= p
            inv_du = inv_mod(denom, M)
            QA = poly_add(Q, A1, M)
            if vp_d == 0:
                P = poly_add(QA, [(2 * inv_du * c) % M for c in B1p], M)
            else:
                pv = p ** vp_d
                if all(c % pv == 0 for c in B1p):
                    P = poly_add(QA, [(2 * inv_du * (c // pv)) % M for c in B1p], M)
                else:
                    P = poly_add([(pv * c) % M for c in QA], [(2 * inv_du * c) % M for c in B1p], M)
                    dvp += vp_d
                    P, dvp = normalize(P, dvp)

        while len(P) > 2:
            d = len(P) - 1
            c = P.pop()
            if c == 0:
                while P and P[-1] == 0:
                    P.pop()
                continue
            r = d - 2
            denom, vp_d = 2 * r + 3, 0
            while denom % p == 0:
                vp_d += 1
                denom //= p
            inv_du = inv_mod(denom, M)
            if vp_d > 0:
                pv = p ** vp_d
                if c % pv == 0:
                    c_eff = c // pv
                else:
                    P = [(pv * x) % M for x in P]
                    dvp += vp_d
                    c_eff = c
            else:
                c_eff = c
            t0 = (-(2 * r + 1) * A * c_eff * inv_du) % M
            if r < len(P):
                P[r] = (P[r] + t0) % M
            else:
                P.extend([0] * (r - len(P) + 1))
                P[r] = t0
            if r >= 1:
                P[r - 1] = (P[r - 1] - 2 * r * B * c_eff * inv_du) % M
            P, dvp = normalize(P, dvp)
            while P and P[-1] == 0:
                P.pop()

        P, dvp = normalize(P, dvp)
        c0 = P[0] if len(P) > 0 else 0
        c1 = P[1] if len(P) > 1 else 0
        pv = p ** dvp
        check(c0 % pv == 0 and c1 % pv == 0, f"Non-integral crystalline coeff at p={p}")
        p2 = p * p
        return (c0 // pv) % p2, (c1 // pv) % p2

    a11, a21 = reduce_form([0] * (p - 1) + [(p * c) % M for c in S])
    a12, a22 = reduce_form([0] * (2 * p - 1) + [(p * c) % M for c in S])
    return [[a11, a12], [a21, a22]]


# ---------------------------------------------------------------------------
# PROBE 1: Companion F_p (N0/N1 Baseline) vs Crystalline Phi_crys(E) mod p^2
# ---------------------------------------------------------------------------
def run_probe_1() -> tuple[dict[tuple[str, int], dict], dict[tuple[str, int], int]]:
    print("=" * 78)
    print("PROBE 1: COMPANION F_p (det=p) vs CRYSTALLINE W_2 FROBENIUS Phi_crys(E)")
    print("=" * 78)

    # 1A: Exact Companion F_p^p and Sym^k(F_p)^(p-1) mod p^2 across p = 3..251
    # (Honest grade: N0/N1 Cayley-Hamilton baseline contrast to math0#674 det=-1!)
    p251 = primes_between(3, 251)
    ord_cnt = 0
    ss_cnt = 0
    sym_cnt = {2: 0, 3: 0, 4: 0}
    ap_251: dict[tuple[str, int], int] = {}

    for name, coeffs in CURVES.items():
        _, _, delta, _, _, _ = curve_invariants(coeffs)
        for p in p251:
            if p < 5 or delta % p == 0:
                continue
            ap = count_ap(coeffs, p)
            ap_251[(name, p)] = ap
            p2 = p * p
            F = [[ap % p2, (-p) % p2], [1, 0]]
            Fp = mat_pow(F, p, p2)
            if ap % p != 0:
                ord_cnt += 1
                qa = fermat_quotient(ap, p)
                ainv = inv_mod(ap, p)
                ainv2 = (ainv * ainv) % p
                c_F = (1 + p * ((qa + 2 * ainv2) % p)) % p2
                c_I = (-p * ainv) % p2
                pred = [[(c_F * F[i][j] + (c_I if i == j else 0)) % p2 for j in range(2)] for i in range(2)]
                check(Fp == pred, f"Ordinary F_p^p formula failed for {name} at p={p}")
                for k in (2, 3, 4):
                    Sk = sym_power_2x2(F, k, p2)
                    Sk_pm1 = mat_pow(Sk, p - 1, p2)
                    tr_sk = sum(Sk_pm1[i][i] for i in range(k + 1)) % p2
                    pred_tr = (1 + p * ((k * (qa + ainv2)) % p)) % p2
                    check(tr_sk == pred_tr, f"Sym^{k} trace formula failed for {name} at p={p}")
                    sym_cnt[k] += 1
            else:
                ss_cnt += 1
                F3 = mat_pow(F, 3, p2)
                F4 = mat_pow(F, 4, p2)
                pred_F3 = [[(-p * F[i][j]) % p2 for j in range(2)] for i in range(2)]
                check(F3 == pred_F3 and F4 == [[0, 0], [0, 0]], f"Supersingular F_p nilpotency failed for {name} p={p}")

    # Also check p=3 supersingular nilpotency for all a_3 in {-3, 0, 3} (non-zero multiple of p!)
    for a3 in (-3, 0, 3):
        F = [[a3 % 9, 6], [1, 0]]
        check(mat_pow(F, 3, 9) == [[(-3 * F[i][j]) % 9 for j in range(2)] for i in range(2)], "p=3 ss F^3")
        check(mat_pow(F, 4, 9) == [[0, 0], [0, 0]], "p=3 ss F^4")

    print(f"[1A] Companion F_p (N0/N1 baseline, p=5..251): ord={ord_cnt}/{ord_cnt}, ss={ss_cnt}/{ss_cnt}, Sym^2/3/4={sym_cnt[2]}/{sym_cnt[3]}/{sym_cnt[4]} OK (+ p=3 ss OK)")

    # 1B: Exact Crystalline W_2 Frobenius Phi_crys(E) mod p^2 for all 10 curves, p=5..73
    p73 = primes_between(5, 73)
    crys: dict[tuple[str, int], dict] = {}
    cm_ord_zero = 0
    cm_ord_tot = 0
    noncm_ord_zero = 0
    noncm_ord_tot = 0
    total_pairs = 0

    for name, coeffs in CURVES.items():
        _, _, delta, A, B, _ = curve_invariants(coeffs)
        for p in p73:
            if delta % p == 0:
                continue
            ap = ap_251[(name, p)]
            phi = kedlaya_frob_mod_p2(A, B, p)
            p2 = p * p
            tr = (phi[0][0] + phi[1][1]) % p2
            dt = (phi[0][0] * phi[1][1] - phi[0][1] * phi[1][0]) % p2
            check(tr == ap % p2, f"Tr(Phi_crys) != a_p mod p^2 for {name} p={p}")
            check(dt == p % p2, f"det(Phi_crys) != p mod p^2 for {name} p={p}")
            check(phi[0][0] % p == 0 and phi[1][0] % p == 0, f"Phi_crys(F^1) not in p*H for {name} p={p}")
            b11 = (phi[0][0] // p) % p
            b21 = (phi[1][0] // p) % p
            a12_p = phi[0][1] % p
            a22_p = phi[1][1] % p
            # Exact F_p determinant lock: b11*a22 - a12*b21 == 1 (mod p)
            check((b11 * a22_p - a12_p * b21) % p == 1, f"F_p det lock failed for {name} p={p}")
            is_ss = (ap % p == 0)
            if is_ss:
                check(b21 != 0, f"Supersingular b21 must be nonzero for {name} p={p}")
            else:
                # Exact relation (a22 - u_p)/p == -a12*b21/a_p (mod p)
                up = (ap - p * inv_mod(ap, p)) % p2
                diff_u = ((phi[1][1] - up) % p2)
                check(diff_u % p == 0, "a22 != u_p mod p")
                check((diff_u // p) % p == (-a12_p * b21 * inv_mod(ap, p)) % p, f"a22-u_p formula failed for {name} p={p}")
                if name in CM_NAMES:
                    cm_ord_tot += 1
                    check(b21 == 0, f"CM ordinary curve {name} had nonzero b21={b21} at p={p}")
                    cm_ord_zero += 1
                else:
                    noncm_ord_tot += 1
                    if b21 == 0:
                        noncm_ord_zero += 1
            crys[(name, p)] = {"ap": ap, "phi": phi, "b11": b11, "b21": b21, "a12": a12_p, "a22": a22_p, "is_ss": is_ss}
            total_pairs += 1

    print(f"[1B] Crystalline Phi_crys mod p^2 (10 curves, p=5..73): {total_pairs}/{total_pairs} exact Tr=a_p & det=p")
    print(f"     CM ordinary b21==0: {cm_ord_zero}/{cm_ord_tot} (100%!) | non-CM ordinary b21==0: {noncm_ord_zero}/{noncm_ord_tot} (accidental lifts: 11a1/11a3@p=5, 37a1@p=59)")

    # 1C: Exact Isogeny-Degree Rigidity (11a1 -> 11a3, deg=5) & Quadratic-Twist Law (32a1 -> E5, d=5)
    iso_11_cnt = 0
    for p in p73:
        if p in (5, 11):
            continue
        b1 = crys[("11a1", p)]["b21"]
        b3 = crys[("11a3", p)]["b21"]
        check(b1 != 0 and b3 != 0 and (b3 * inv_mod(b1, p)) % p == 5 % p, f"11a1->11a3 deg-5 ratio failed at p={p}")
        iso_11_cnt += 1
    check(crys[("11a1", 5)]["b21"] == 0 and crys[("11a3", 5)]["b21"] == 0, "11a1/11a3 p=5 canonical check")

    ss_twist_cnt = 0
    for p in p73:
        if p == 5:
            continue
        if crys[("32a1", p)]["is_ss"]:
            b1 = crys[("32a1", p)]["b21"]
            b5 = crys[("E5", p)]["b21"]
            expected = (legendre(5, p) * inv_mod(5, p) * b1) % p
            check(b5 == expected, f"32a1->E5 supersingular twist law failed at p={p}")
            ss_twist_cnt += 1

    # 1D: Falsification of naive mod-p^2 Hasse-Witt H_p^(2) = [x^(p-1)] f^((p-1)/2) mod p^2
    hw_fails_cm = 0
    _, _, _, A32, B32, _ = curve_invariants(CURVES["32a1"])
    for p in (5, 13, 17, 29, 37, 41):
        p2 = p * p
        Hp = poly_pow([B32 % p2, A32 % p2, 0, 1], (p - 1) // 2, p2)[p - 1]
        ap = ap_251[("32a1", p)]
        up = (ap - p * inv_mod(ap, p)) % p2
        check(Hp % p == ap % p and Hp != up, f"Naive Hasse-Witt check failed at p={p}")
        hw_fails_cm += 1

    print(f"[1C] Isogeny-degree curvature rigidity 11a1->11a3: b21(11a3)/b21(11a1)==5 (mod p) on {iso_11_cnt}/{iso_11_cnt} primes p>=7 (incl. ss p=19,29)!")
    print(f"     Quadratic-twist supersingular law 32a1->E5: b21(E5)==(5/p)*5^-1*b21(32a1) on {ss_twist_cnt}/{ss_twist_cnt} ss primes!")
    print(f"[1D] Naive Hasse-Witt falsification: H_p^(2) != u_p (mod p^2) on {hw_fails_cm}/{hw_fails_cm} CM ordinary primes of 32a1 (non-gauge-invariant).")

    return crys, ap_251


# ---------------------------------------------------------------------------
# PROBE 2: Hodge/Tate Cycles on H^1(E1) x H^1(E2) & Sym^2 H^1(E) mod p^2
# ---------------------------------------------------------------------------
def run_probe_2(crys: dict[tuple[str, int], dict], ap_251: dict[tuple[str, int], int]) -> None:
    print("\n" + "=" * 78)
    print("PROBE 2: HODGE/TATE CYCLES IN H^1(E1) x H^1(E2) & Sym^2 H^1(E) MOD p^2")
    print("=" * 78)

    # 2A: Exact Sym^2(Phi_crys) CM vs Transcendental Dichotomy across ALL 185 prime-curve pairs
    sym2_ord_checked = 0
    sym2_ss_checked = 0
    for (name, p), data in sorted(crys.items()):
        p2 = p * p
        phi = data["phi"]
        S2 = sym_power_2x2(phi, 2, p2)
        # Check ker(Sym^2(Phi) - p*I) intersect F^1 (cols 0, 1: omega^2, omega*eta)
        M_plus = [[((S2[r][c] - (p if r == c else 0)) % p2) // p for c in range(2)] for r in range(3)]
        dim_plus = 2 - mat_rank_mod_p(M_plus, p)
        if not data["is_ss"]:
            expected = 1 if data["b21"] == 0 else 0
            check(dim_plus == expected, f"Sym^2(+p) dichotomy failed for {name} p={p}: got {dim_plus}, exp {expected}")
            sym2_ord_checked += 1
        else:
            # At supersingular primes, +p has dim 0 in F^1 while -p has dim 1 in F^1!
            M_minus = [[((S2[r][c] + (p if r == c else 0)) % p2) // p for c in range(2)] for r in range(3)]
            dim_minus = 2 - mat_rank_mod_p(M_minus, p)
            check(dim_plus == 0 and dim_minus == 1, f"Sym^2 ss eigen-flip failed for {name} p={p}")
            sym2_ss_checked += 1

    print(f"[2A] Sym^2(Phi_crys) F^1 Hodge-Tate Dichotomy: {sym2_ord_checked}/{sym2_ord_checked} ordinary (dim=1 iff b21=0), {sym2_ss_checked}/{sym2_ss_checked} ss (+p:0, -p:1) OK!")

    # 2B: Exact 4x4 Outer-Product Collapse & 1-Prime Isotropic Kill Gate across ALL exact-Z ordinary collisions (p <= 73)
    p73 = primes_between(5, 73)
    names = list(CURVES.keys())
    cm_noncm_refuted = 0
    cm_noncm_tot = 0
    noncm_noncm_tot = 0
    iso_nondegen = 0
    cm_twist_dim2 = 0

    for i in range(len(names)):
        for j in range(i + 1, len(names)):
            n1, n2 = names[i], names[j]
            for p in p73:
                if (n1, p) not in crys or (n2, p) not in crys:
                    continue
                d1, d2 = crys[(n1, p)], crys[(n2, p)]
                if d1["is_ss"] or d2["is_ss"] or d1["ap"] != d2["ap"]:
                    continue
                p2 = p * p
                Psi = kron(d1["phi"], d2["phi"], p2)
                # Verify exact F^1 kernel of (Psi - p*I) mod p^2
                M_f1 = []
                for r in range(4):
                    row = []
                    for c in range(3):
                        val = (Psi[r][c] - (p if r == c else 0)) % p2
                        check(val % p == 0, f"Tensor F^1 divisibility failed for {n1}x{n2} p={p}")
                        row.append((val // p) % p)
                    M_f1.append(row)
                ht_dim = 3 - mat_rank_mod_p(M_f1, p)
                b1, b2 = d1["b21"], d2["b21"]
                # Verify exact Outer-Product Theorem: ht_dim == 2 iff b1 == b2 == 0, else ht_dim == 1!
                expected_dim = 2 if (b1 == 0 and b2 == 0) else 1
                check(ht_dim == expected_dim, f"Outer-product collapse dim mismatch for {n1}x{n2} p={p}")
                if {n1, n2} == {"11a1", "11a3"}:
                    check(ht_dim == 2 or (b1 * b2) % p != 0, f"Isogenous pair became isotropic at p={p}")
                    iso_nondegen += 1
                elif {n1, n2} == {"32a1", "E5"}:
                    check(ht_dim == 2, f"CM twist pair dim != 2 at p={p}")
                    cm_twist_dim2 += 1
                elif (n1 in CM_NAMES) != (n2 in CM_NAMES):
                    cm_noncm_tot += 1
                    # Isotropic kill gate: b1*b2 == 0 with ht_dim == 1 -> z.z == 0 mod p!
                    if ht_dim == 1 and (b1 * b2) % p == 0:
                        cm_noncm_refuted += 1
                elif (n1 not in CM_NAMES) and (n2 not in CM_NAMES):
                    noncm_noncm_tot += 1

    check(cm_noncm_tot == 13 and cm_noncm_refuted == 13, f"Expected 13/13 CM x nonCM refutations, got {cm_noncm_refuted}/{cm_noncm_tot}")
    print(f"[2B] Tensor H^1(E1) x H^1(E2) W_2 Outer-Product Collapse & Isotropic Kill Gate (p<=73):")
    print(f"     CM x non-CM exact-Z a_p collisions refuted at 1 prime (z.z==0): {cm_noncm_refuted}/{cm_noncm_tot} (100%!)")
    print(f"     Isogenous 11a1 x 11a3 non-degenerate: {iso_nondegen}/{iso_nondegen} | CM twist 32a1 x E5 dim=2: {cm_twist_dim2}/{cm_twist_dim2} | nonCM x nonCM collisions: {noncm_noncm_tot}")

    # 2C: Verify exact 2x2 minor factorization of M_HT(Phi_1, Phi_2) on general (non-matching a1 != a2) pairs!
    minor_checks = 0
    for p in (7, 13, 17, 23):
        d1, d2 = crys[("11a1", p)], crys[("37a1", p)]
        if d1["is_ss"] or d2["is_ss"]:
            continue
        a1, a2 = d1["a22"], d2["a22"]
        b11_1, b11_2 = d1["b11"], d2["b11"]
        b21_1, b21_2 = d1["b21"], d2["b21"]
        a12_1, a12_2 = d1["a12"], d2["a12"]
        M_ht = [
            [(b11_1 * a2 - 1) % p, (a12_1 * b21_2) % p],
            [(b21_1 * a12_2) % p,  (a1 * b11_2 - 1) % p],
            [(b21_1 * a2) % p,     (a1 * b21_2) % p],
        ]
        m13 = (M_ht[0][0] * M_ht[2][1] - M_ht[0][1] * M_ht[2][0]) % p
        m23 = (M_ht[1][0] * M_ht[2][1] - M_ht[1][1] * M_ht[2][0]) % p
        m12 = (M_ht[0][0] * M_ht[1][1] - M_ht[0][1] * M_ht[1][0]) % p
        check(m13 == (b21_2 * (a2 - a1)) % p, "minor(1,3) failed")
        check(m23 == (b21_1 * (a2 - a1)) % p, "minor(2,3) failed")
        check(m12 == ((a1 - a2) * (b11_1 - b11_2)) % p, "minor(1,2) failed")
        minor_checks += 1
    print(f"[2C] Exact M_HT 2x2 minor factorization (all 3 divisible by a1-a2): {minor_checks}/{minor_checks} OK!")


# ---------------------------------------------------------------------------
# PROBE 3: Stepanov Hasse D^[k] x Joyal-Buium delta-Ring W_e(Z)
# ---------------------------------------------------------------------------
def build_stepanov_snf(p: int, e: int, A: int, B: int, M_ord: int, pts: list[int], g_poly: list[int]) -> list[int]:
    pe = p ** e
    phi_x = [(p * c) % pe for c in g_poly]
    while len(phi_x) <= p:
        phi_x.append(0)
    phi_x[p] = (phi_x[p] + 1) % pe
    phi_pows = [[1]]
    for _ in range(1, B):
        phi_pows.append(poly_mul(phi_pows[-1], phi_x, pe))
    basis = [[0] * i + phi_pows[j] for i in range(A) for j in range(B)]
    L = [[eval_poly(hasse_deriv_poly(bp, k, pe), a, pe) for bp in basis] for a in pts for k in range(M_ord)]
    return snf_padic(L, p, e)


def run_probe_3() -> None:
    print("\n" + "=" * 78)
    print("PROBE 3: STEPANOV HASSE D^[k] x JOYAL-BUIUM DELTA-RING W_e(Z)")
    print("=" * 78)

    # 3A: Exact Stepanov-Cartier W_2 Obstruction Identity + Hasse Ladder + math0#670 S_1 Equivalence
    ok_3a = 0
    for p in (3, 5, 7, 11):
        p2 = p * p
        fs = [[0, 1], [1, 2, 3], [2, 1, 0, 1], [1, 0, 2, 1, 3]]
        gs = [[0], [1], [0, 1], [1, 2, 1], [3, 1, 4, 1, 2]]
        for f in fs:
            fp = poly_deriv(f, p)
            fp_xp: list[int] = []
            for deg, c in enumerate(fp):
                if c:
                    while len(fp_xp) <= deg * p:
                        fp_xp.append(0)
                    fp_xp[deg * p] = c
            for g in gs:
                phi_x = [(p * c) % p2 for c in g]
                while len(phi_x) <= p:
                    phi_x.append(0)
                phi_x[p] = (phi_x[p] + 1) % p2
                comp = poly_compose(f, phi_x, p2)
                # Build Omega_1(g; x) = g'(x) + x^(p-1) mod p
                om1 = poly_deriv(g, p)
                while len(om1) <= p - 1:
                    om1.append(0)
                om1[p - 1] = (om1[p - 1] + 1) % p
                while om1 and om1[-1] == 0:
                    om1.pop()
                for k in range(1, p):
                    dk = hasse_deriv_poly(comp, k, p2)
                    check(all(c % p == 0 for c in dk), f"D^[{k}](phi_g(f)) not 0 mod p")
                    lhs = [(c // p) % p for c in dk]
                    while lhs and lhs[-1] == 0:
                        lhs.pop()
                    # Formula 1: D^[k] g + (-1)^(k-1)/k * x^(p-k)
                    om_k = hasse_deriv_poly(g, k, p)
                    while len(om_k) <= p - k:
                        om_k.append(0)
                    om_k[p - k] = (om_k[p - k] + ((-1) ** (k - 1)) * inv_mod(k, p)) % p
                    while om_k and om_k[-1] == 0:
                        om_k.pop()
                    # Formula 2 (Hasse ladder): Omega_k == (1/k) * D^[k-1](Omega_1) mod p!
                    om_k_ladder = [(inv_mod(k, p) * c) % p for c in hasse_deriv_poly(om1, k - 1, p)]
                    while om_k_ladder and om_k_ladder[-1] == 0:
                        om_k_ladder.pop()
                    check(om_k == om_k_ladder, f"Hasse ladder failed at p={p}, k={k}")
                    rhs = poly_mul(om_k, fp_xp, p)
                    check(lhs == rhs, f"Stepanov-Cartier W_2 formula failed at p={p}, k={k}")
                    ok_3a += 1

    # Verify generating-series identity with math0#670 Witt carry S_1(p; x, t) = (x^p + t^p - (x+t)^p)/p mod p
    s1_checks = 0
    for p in (3, 5, 7, 11):
        p2 = p * p
        for k in range(1, p):
            # Coeff of x^(p-k) t^k in -S_1(p; x, t) = binom(p, k)/p mod p == (-1)^(k-1)/k mod p
            c_s1 = (math.comb(p, k) // p) % p
            c_om = (((-1) ** (k - 1)) * inv_mod(k, p)) % p
            check(c_s1 == c_om, f"S_1 coeff mismatch at p={p}, k={k}")
            s1_checks += 1

    print(f"[3A] Stepanov-Cartier W_2 Identity + Hasse Ladder + S_1 Generating Series: {ok_3a}/{ok_3a} & {s1_checks}/{s1_checks} OK!")

    # 3B: Global Moment Conservation for ALL degree-preserving lifts deg(g) <= p
    mom_ok = 0
    for p in (3, 5, 7, 11):
        for d in range(p + 1):
            g = [0] * d + [1]
            for k in range(1, p):
                om_k = hasse_deriv_poly(g, k, p)
                while len(om_k) <= p - k:
                    om_k.append(0)
                om_k[p - k] = (om_k[p - k] + ((-1) ** (k - 1)) * inv_mod(k, p)) % p
                s_val = sum((pow(a, k - 1, p) * eval_poly(om_k, a, p)) % p for a in range(p)) % p
                exp = (((-1) ** k) * inv_mod(k, p)) % p
                check(s_val == exp, f"Global moment failed p={p}, d={d}, k={k}")
                mom_ok += 1
    print(f"[3B] Global Moment Conservation sum_{{a in F_p}} a^(k-1) Omega_k(g;a) == (-1)^k/k (deg g<=p): {mom_ok}/{mom_ok} OK!")

    # 3C: Exact Cauchy-Hilbert Determinant det_Q(C_A) & Magic Linear Lift Constant c_A = -1/A^2 (A=1..8)
    for A in range(1, 9):
        C = [[Fraction((-1) ** (k - i - 1), k * math.comb(k - 1, i)) for i in range(A)] for k in range(A, 2 * A)]
        T = [[Fraction((-1) ** (A + r - i - 1), A + r - i) for i in range(A)] for r in range(A)]
        dC = det_exact_fraction(C)
        dT = det_exact_fraction(T)
        num = 1
        den = 1
        for j in range(A):
            num *= math.factorial(j) ** 3
            den *= math.factorial(A + j)
        pred = Fraction((-1) ** (A * (A - 1) // 2) * num, den)
        check(dC == pred and dT == pred, f"det(C_A) closed form failed at A={A}")
        if A >= 2:
            M0 = [[T[r][i] for i in range(A - 1)] for r in range(1, A)]
            cA = ((-1) ** A) * dT / det_exact_fraction(M0)
            check(cA == Fraction(-1, A * A), f"c_A != -1/A^2 at A={A}: got {cA}")
    print("[3C] Exact Cauchy-Hilbert det(C_A) = (-1)^C(A,2) * prod((j!)^3/(A+j)!) & c_A = -1/A^2 verified for A=1..8 OK!")

    # 3D: Exact W_e(F_p) Stepanov Tariff Law & SNF Staircase (e=1,2,3,4; M=1..p) + k=p Unit-Promotion
    tariff_ok = 0
    for M_ord in range(1, 12):  # p=11, A=2, B=5, s=1
        for e in (1, 2, 3, 4):
            dvp = build_stepanov_snf(11, e, 2, 5, M_ord, [1], [0])
            expected_len = min(M_ord, 2 * e)
            expected_dvp = [idx // 2 for idx in range(expected_len)]
            check(dvp == expected_dvp, f"W_{e} SNF staircase failed at p=11, M={M_ord}: got {dvp}, exp {expected_dvp}")
            tariff_ok += 1
    for M_ord in (2, 3, 4, 5, 6, 7, 8):  # p=11, A=2, B=7, s=2
        for e in (1, 2, 3):
            dvp = build_stepanov_snf(11, e, 2, 7, M_ord, [1, 2], [0])
            expected_len = 2 * min(M_ord, 2 * e)
            expected_dvp = sorted([idx // 2 for idx in range(min(M_ord, 2 * e))] * 2)
            check(dvp == expected_dvp, f"s=2 W_{e} SNF staircase failed at p=11, M={M_ord}: got {dvp}")
            tariff_ok += 1

    # k=p Frobenius-wall unit-promotion at p=7, A=2, B=5, s=1 (M=7 -> 8 -> 9)
    check(build_stepanov_snf(7, 2, 2, 5, 7, [1], [0]) == [0, 0, 1, 1], "p=7 e=2 M=7")
    check(build_stepanov_snf(7, 2, 2, 5, 8, [1], [0]) == [0, 0, 0, 1], "p=7 e=2 M=8 unit promotion")
    check(build_stepanov_snf(7, 2, 2, 5, 9, [1], [0]) == [0, 0, 0, 0], "p=7 e=2 M=9 unit promotion")
    check(build_stepanov_snf(7, 3, 2, 5, 7, [1], [0]) == [0, 0, 1, 1, 2, 2], "p=7 e=3 M=7")
    check(build_stepanov_snf(7, 3, 2, 5, 8, [1], [0]) == [0, 0, 0, 1, 2, 2], "p=7 e=3 M=8 unit promotion")
    check(build_stepanov_snf(7, 3, 2, 5, 9, [1], [0]) == [0, 0, 0, 0, 2, 2], "p=7 e=3 M=9 unit promotion")

    # Adversarial local lift g_adv(x) = -S_1(1, x-1) at p=7: kills tariff at a=1, fails at a=2
    p = 7
    g_adv = [(-( (1 if k == p else 0) - math.comb(p, k) * ((-1) ** (p - k)) ) // p) % p if 1 <= k < p else 0 for k in range(p)]
    check(build_stepanov_snf(7, 2, 2, 4, 6, [1], g_adv) == [0, 0], "g_adv kills W_2 tariff at a=1")
    check(build_stepanov_snf(7, 2, 2, 4, 6, [2], g_adv) == [0, 0, 1, 1], "g_adv fails at a=2")
    check(build_stepanov_snf(7, 2, 2, 4, 6, [1, 2], g_adv) == [0, 0, 0, 0, 1, 1], "g_adv partial on {1,2}")

    print(f"[3D] W_e(F_p) Stepanov Tariff & SNF Staircase: {tariff_ok}/{tariff_ok} exact + k=p unit-promotion & g_adv local/global split OK!")

    # 3E: Magic Linear Frobenius Lift phi_A*(x) = x^p - (p/A^2)x: saves 1 eq/pt at M=2A, dies at M=2A+1!
    magic_cases = [
        (7,  2, 12, [1, 2, 3, 4, 5], 20, 15, 20),
        (7,  3, 8,  [1, 2],          12, 10, 12),
        (11, 3, 8,  [1, 2],          12, 10, 12),
    ]
    for p, A, B, pts, c0_2A, cm_2A, cm_2Ap1 in magic_cases:
        cA = (-inv_mod(A * A, p)) % p
        g_magic = [0, cA]
        check(len(build_stepanov_snf(p, 2, A, B, 2 * A, pts, [0])) == c0_2A, f"g=0 M=2A mismatch p={p} A={A}")
        check(len(build_stepanov_snf(p, 2, A, B, 2 * A, pts, g_magic)) == cm_2A, f"g_magic M=2A mismatch p={p} A={A}")
        check(len(build_stepanov_snf(p, 2, A, B, 2 * A + 1, pts, g_magic)) == cm_2Ap1, f"g_magic M=2A+1 mismatch p={p} A={A}")

    # Exhaustive sweep over all 5^4 = 625 degree-preserving lifts at p=5, A=2 certifying max_drop = 5/10!
    p = 5
    max_drop = 0
    for c0 in range(p):
        for c1 in range(p):
            for c2 in range(p):
                for c3 in range(p):
                    om1 = [c0, c1, c2, c3, 1]
                    om2 = [(inv_mod(2, p) * c) % p for c in hasse_deriv_poly(om1, 1, p)]
                    om3 = [(inv_mod(3, p) * c) % p for c in hasse_deriv_poly(om1, 2, p)]
                    drop = 0
                    for a in range(p):
                        H = [[eval_poly(om2, a, p), eval_poly(om1, a, p)],
                             [eval_poly(om3, a, p), eval_poly(om2, a, p)]]
                        drop += 2 - mat_rank_mod_p(H, p)
                    if drop > max_drop:
                        max_drop = drop
    check(max_drop == 5, f"Exhaustive p=5 A=2 max_drop expected 5, got {max_drop}")
    # Also verify full W_2 Stepanov at p=5, A=2, s=5 (all of F_5!) for g_magic = x
    check(len(build_stepanov_snf(5, 2, 2, 10, 4, [0, 1, 2, 3, 4], [0, 1])) == 15, "p=5 all-F_5 magic lift M=4")
    check(len(build_stepanov_snf(5, 2, 2, 10, 5, [0, 1, 2, 3, 4], [0, 1])) == 19, "p=5 all-F_5 magic lift M=5")

    print("[3E] Magic Linear Lift phi_A*(x) = x^p - (p/A^2)x: saves 1 eq/pt at M=2A across ALL pts, dies at M=2A+1 + exhaustive 625-lift p=5 max_drop=5/10 OK!")


def main() -> None:
    crys, ap_251 = run_probe_1()
    run_probe_2(crys, ap_251)
    run_probe_3()
    print("\nALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
