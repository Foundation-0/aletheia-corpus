#!/usr/bin/env python3
"""Independent exact-arithmetic verifier for studies/motivic-witt-hodge-shtuka.

Verifies all four structural pillars of MotivicWittHodgeShtukaCore.lean using
pure Python standard-library exact arithmetic (int and Fraction only):
  - ZERO floating-point operations or literals
  - ZERO bare assert statements (all checks raise RuntimeError under -O)
  - Deterministic, byte-identical output across -I -B, -I -O -B, and -I -B -W error
"""

from fractions import Fraction
import math


def verify(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(f"VERIFICATION FAILED: {message}")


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


def primes_up_to(lo: int, hi: int) -> list[int]:
    return [p for p in range(lo, hi + 1) if is_prime(p)]


def mod_inv(a: int, m: int) -> int:
    return pow(a, -1, m)


def legendre_sym(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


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
    inv_lc = mod_inv(D[-1] % m, m)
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


def hasse_deriv(P: list[int], k: int, m: int) -> list[int]:
    if k == 0:
        out = [c % m for c in P]
    elif len(P) <= k:
        return []
    else:
        out = [(math.comb(n, k) * P[n]) % m for n in range(k, len(P))]
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_eval(P: list[int], x: int, m: int) -> int:
    acc = 0
    for c in reversed(P):
        acc = (acc * x + c) % m
    return acc


def rank_mod_p(M: list[list[int]], p: int) -> int:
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
        inv = mod_inv(A[r][c], p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(cols)]
        r += 1
    return r


def det_fraction(M: list[list[Fraction]]) -> Fraction:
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


def padic_snf_valuations(L: list[list[int]], p: int, e: int) -> list[int]:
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
        inv_u = mod_inv(Mat[r][r] // pv, pe)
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


def kron2(A: list[list[int]], B: list[list[int]], m: int) -> list[list[int]]:
    out = [[0] * 4 for _ in range(4)]
    for i in range(2):
        for j in range(2):
            for u in range(2):
                for v in range(2):
                    out[2 * i + u][2 * j + v] = (A[i][j] * B[u][v]) % m
    return out


def sym2_mat(M: list[list[int]], m: int) -> list[list[int]]:
    a, b = M[0][0], M[0][1]
    c, d = M[1][0], M[1][1]
    return [
        [(a * a) % m, (a * b) % m, (b * b) % m],
        [(2 * a * c) % m, (a * d + b * c) % m, (2 * b * d) % m],
        [(c * c) % m, (c * d) % m, (d * d) % m],
    ]


CURVES = {
    "32a1":  (0, 0, 0, -1, 0),
    "E5":    (0, 0, 0, -25, 0),
    "27a1":  (0, 0, 1, 0, -7),
    "144a1": (0, 0, 0, 0, -1),
    "49a1":  (1, -1, 0, -2, -1),
    "11a1":  (0, -1, 1, -10, -20),
    "11a3":  (0, -1, 1, 0, 0),
    "37a1":  (0, 0, 1, -1, 0),
    "14a1":  (1, 0, 1, 4, -6),
    "15a1":  (1, 1, 1, -10, -10),
}
CM_CURVES = {"32a1", "E5", "27a1", "144a1", "49a1"}


def weierstrass_short(coeffs: tuple[int, int, int, int, int]) -> tuple[int, int, int]:
    a1, a2, a3, a4, a6 = coeffs
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6
    delta = -b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return delta, -27 * c4, -54 * c6


def ap_exact(coeffs: tuple[int, int, int, int, int], p: int) -> int:
    _, A, B = weierstrass_short(coeffs)
    Ap, Bp = A % p, B % p
    return -sum(legendre_sym((x * x * x + Ap * x + Bp) % p, p) for x in range(p))


def kedlaya_mod_p2(A: int, B: int, p: int) -> list[list[int]]:
    M = p ** 8
    f = [B % M, A % M, 0, 1]
    fp = [A % M, 0, 3 % M]
    delta0 = (4 * A * A * A + 27 * B * B) % M
    inv_d = mod_inv(delta0, M)
    v_bez = [(4 * A * A * inv_d) % M, (-9 * B * inv_d) % M, (6 * A * inv_d) % M]

    fxp = [0] * (3 * p + 1)
    fxp[0], fxp[p], fxp[3 * p] = B % M, A % M, 1
    f_p = poly_pow(f, p, M)
    diff = poly_sub(fxp, f_p, M)

    K = 4
    fp_pows = [[1]]
    diff_pows = [[1]]
    for _ in range(K):
        fp_pows.append(poly_mul(fp_pows[-1], f_p, M))
        diff_pows.append(poly_mul(diff_pows[-1], diff, M))
    S: list[int] = []
    for k in range(K + 1):
        num, den = 1, 1
        for j in range(k):
            num *= -(2 * j + 1)
            den *= 2 * (j + 1)
        ck = (num * mod_inv(den, M)) % M
        S = poly_add(S, [(ck * c) % M for c in poly_mul(diff_pows[k], fp_pows[K - k], M)], M)

    m_max = K * p + (p - 1) // 2

    def reduce_form(P_init: list[int]) -> tuple[int, int]:
        P = list(P_init)
        dvp = 0

        def norm(poly: list[int], d: int) -> tuple[list[int], int]:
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
            A1, rem = poly_divmod(poly_sub(R, poly_mul(B1, fp, M), M), f, M)
            verify(not rem, f"Bezout remainder nonzero at p={p}, m={m}")
            B1p = poly_deriv(B1, M)
            denom, vp_d = 2 * m - 1, 0
            while denom % p == 0:
                vp_d += 1
                denom //= p
            inv_du = mod_inv(denom, M)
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
                    P, dvp = norm(P, dvp)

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
            inv_du = mod_inv(denom, M)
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
            P, dvp = norm(P, dvp)
            while P and P[-1] == 0:
                P.pop()

        P, dvp = norm(P, dvp)
        c0 = P[0] if len(P) > 0 else 0
        c1 = P[1] if len(P) > 1 else 0
        pv = p ** dvp
        verify(c0 % pv == 0 and c1 % pv == 0, f"Non-integral coeff at p={p}")
        p2 = p * p
        return (c0 // pv) % p2, (c1 // pv) % p2

    a11, a21 = reduce_form([0] * (p - 1) + [(p * c) % M for c in S])
    a12, a22 = reduce_form([0] * (2 * p - 1) + [(p * c) % M for c in S])
    return [[a11, a12], [a21, a22]]


def verify_pillar_1() -> None:
    p73 = primes_up_to(5, 73)
    crys: dict[tuple[str, int], dict] = {}
    cm_ord = 0
    noncm_ord = 0
    noncm_ord_zero = 0

    for name, coeffs in CURVES.items():
        delta, A, B = weierstrass_short(coeffs)
        for p in p73:
            if delta % p == 0:
                continue
            p2 = p * p
            ap = ap_exact(coeffs, p)
            phi = kedlaya_mod_p2(A, B, p)
            verify((phi[0][0] + phi[1][1]) % p2 == ap % p2, f"Tr mismatch {name} p={p}")
            verify((phi[0][0] * phi[1][1] - phi[0][1] * phi[1][0]) % p2 == p % p2, f"det mismatch {name} p={p}")
            verify(phi[0][0] % p == 0 and phi[1][0] % p == 0, f"F^1 mod p fail {name} p={p}")
            b11, b21 = (phi[0][0] // p) % p, (phi[1][0] // p) % p
            a12, a22 = phi[0][1] % p, phi[1][1] % p
            verify((b11 * a22 - a12 * b21) % p == 1, f"det_lock fail {name} p={p}")
            is_ss = (ap % p == 0)
            # Check Hodge gauge invariance under lam = 3
            lam = 3
            b11_g = (b11 - lam * b21) % p
            a12_g = (a12 - lam * a22) % p
            verify((b11_g * a22 - a12_g * b21) % p == 1, f"hodgeGauge fail {name} p={p}")
            # Check Sym^2 F^1 dichotomy
            S2 = sym2_mat(phi, p2)
            Mp = [[((S2[r][c] - (p if r == c else 0)) % p2) // p for c in range(2)] for r in range(3)]
            dim_p = 2 - rank_mod_p(Mp, p)
            if is_ss:
                verify(b21 != 0, f"ss b21=0 {name} p={p}")
                Mm = [[((S2[r][c] + (p if r == c else 0)) % p2) // p for c in range(2)] for r in range(3)]
                verify(dim_p == 0 and (2 - rank_mod_p(Mm, p)) == 1, f"Sym^2 ss sign-flip fail {name} p={p}")
            else:
                up = (ap - p * mod_inv(ap, p)) % p2
                verify(((phi[1][1] - up) % p2) // p == (-a12 * b21 * mod_inv(ap, p)) % p, f"unit-root gap {name} p={p}")
                verify(dim_p == (1 if b21 == 0 else 0), f"Sym^2 ord dichotomy fail {name} p={p}")
                if name in CM_CURVES:
                    verify(b21 == 0, f"CM ord b21!=0 {name} p={p}")
                    cm_ord += 1
                else:
                    noncm_ord += 1
                    if b21 == 0:
                        noncm_ord_zero += 1
            crys[(name, p)] = {"ap": ap, "phi": phi, "b11": b11, "b21": b21, "a12": a12, "a22": a22, "is_ss": is_ss}

    verify(len(crys) == 183 and cm_ord == 43 and noncm_ord == 77 and noncm_ord_zero == 3, "Pillar 1 counts mismatch")

    # Isogeny 11a1 -> 11a3 (deg 5) and quadratic twist 32a1 -> E5
    iso_cnt = 0
    for p in p73:
        if p in (5, 11):
            continue
        b1, b3 = crys[("11a1", p)]["b21"], crys[("11a3", p)]["b21"]
        verify((b3 * mod_inv(b1, p)) % p == 5 % p, f"11a1->11a3 ratio fail p={p}")
        iso_cnt += 1
    verify(iso_cnt == 17, "Expected 17 primes for 11a1->11a3")

    ss_twist_cnt = 0
    for p in p73:
        if p != 5 and crys[("32a1", p)]["is_ss"]:
            b1, b5 = crys[("32a1", p)]["b21"], crys[("E5", p)]["b21"]
            verify(b5 == (legendre_sym(5, p) * mod_inv(5, p) * b1) % p, f"32a1->E5 twist fail p={p}")
            ss_twist_cnt += 1
    verify(ss_twist_cnt == 10, "Expected 10 ss primes for 32a1->E5")

    # 1-prime isotropic CM x non-CM Tate-cycle refutation across all exact-Z ordinary collisions
    names = list(CURVES.keys())
    refuted = 0
    cm_noncm_tot = 0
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
                Psi = kron2(d1["phi"], d2["phi"], p2)
                Mf1 = [[((Psi[r][c] - (p if r == c else 0)) % p2) // p for c in range(3)] for r in range(4)]
                ht_dim = 3 - rank_mod_p(Mf1, p)
                b1, b2 = d1["b21"], d2["b21"]
                verify(ht_dim == (2 if (b1 == 0 and b2 == 0) else 1), f"Outer-product dim fail {n1}x{n2} p={p}")
                if (n1 in CM_CURVES) != (n2 in CM_CURVES):
                    cm_noncm_tot += 1
                    if ht_dim == 1 and (b1 * b2) % p == 0:
                        refuted += 1
    verify(cm_noncm_tot == 13 and refuted == 13, f"Expected 13/13 CM x non-CM refutations, got {refuted}/{cm_noncm_tot}")

    # Naive Hasse-Witt H_p^(2) mod p^2 falsification on 32a1
    _, A32, B32 = weierstrass_short(CURVES["32a1"])
    for p in (5, 13, 17, 29, 37, 41):
        p2 = p * p
        Hp = poly_pow([B32 % p2, A32 % p2, 0, 1], (p - 1) // 2, p2)[p - 1]
        ap = crys[("32a1", p)]["ap"]
        up = (ap - p * mod_inv(ap, p)) % p2
        verify(Hp % p == ap % p and Hp != up, f"Naive Hasse-Witt check fail p={p}")

    print("PILLAR_1_PASS: 183/183 crys, 43/43 CM b21=0, 13/13 isotropic kills, 17/17 deg-5 iso, 10/10 E5 twist, 183/183 Sym^2")


def verify_pillar_2() -> None:
    # W_2 Stepanov-Cartier factorization, Hasse ladder, math0#670 S_1 bridge, and Global Moment Conservation
    fac_cnt = 0
    for p in (3, 5, 7, 11):
        p2 = p * p
        for k in range(1, p):
            verify(math.comb(p, k) % p == 0, f"p nmid C(p,k) p={p} k={k}")
            verify((k * (math.comb(p, k) // p)) % p == ((-1) ** (k - 1)) % p, f"S1 coeff fail p={p} k={k}")
        for f in ([0, 1], [1, 2, 3], [2, 1, 0, 1], [1, 0, 2, 1, 3]):
            fp = poly_deriv(f, p)
            fp_xp: list[int] = []
            for d, c in enumerate(fp):
                if c:
                    while len(fp_xp) <= d * p:
                        fp_xp.append(0)
                    fp_xp[d * p] = c
            for g in ([0], [1], [0, 1], [1, 2, 1], [3, 1, 4, 1, 2]):
                phi_x = [(p * c) % p2 for c in g]
                while len(phi_x) <= p:
                    phi_x.append(0)
                phi_x[p] = (phi_x[p] + 1) % p2
                comp = poly_compose(f, phi_x, p2)
                om1 = poly_deriv(g, p)
                while len(om1) <= p - 1:
                    om1.append(0)
                om1[p - 1] = (om1[p - 1] + 1) % p
                while om1 and om1[-1] == 0:
                    om1.pop()
                for k in range(1, p):
                    dk = hasse_deriv(comp, k, p2)
                    verify(all(c % p == 0 for c in dk), f"D^[k] not 0 mod p at p={p} k={k}")
                    lhs = [(c // p) % p for c in dk]
                    while lhs and lhs[-1] == 0:
                        lhs.pop()
                    om_k = hasse_deriv(g, k, p)
                    while len(om_k) <= p - k:
                        om_k.append(0)
                    om_k[p - k] = (om_k[p - k] + ((-1) ** (k - 1)) * mod_inv(k, p)) % p
                    while om_k and om_k[-1] == 0:
                        om_k.pop()
                    om_ladder = [(mod_inv(k, p) * c) % p for c in hasse_deriv(om1, k - 1, p)]
                    while om_ladder and om_ladder[-1] == 0:
                        om_ladder.pop()
                    verify(om_k == om_ladder, f"Hasse ladder fail p={p} k={k}")
                    verify(lhs == poly_mul(om_k, fp_xp, p), f"Stepanov-Cartier W2 fail p={p} k={k}")
                    fac_cnt += 1

    mom_cnt = 0
    for p in (3, 5, 7, 11):
        for d in range(p + 1):
            g = [0] * d + [1]
            for k in range(1, p):
                om_k = hasse_deriv(g, k, p)
                while len(om_k) <= p - k:
                    om_k.append(0)
                om_k[p - k] = (om_k[p - k] + ((-1) ** (k - 1)) * mod_inv(k, p)) % p
                s = sum((pow(a, k - 1, p) * poly_eval(om_k, a, p)) % p for a in range(p)) % p
                verify(s == (((-1) ** k) * mod_inv(k, p)) % p, f"Global moment fail p={p} d={d} k={k}")
                mom_cnt += 1

    verify(fac_cnt == 440 and mom_cnt == 200, "Pillar 2 counts mismatch")
    print("PILLAR_2_PASS: 440/440 Stepanov-Cartier + Hasse ladder + S_1 bridge, 200/200 global moments")


def stepanov_snf(p: int, e: int, A: int, B: int, M_ord: int, pts: list[int], g: list[int]) -> list[int]:
    pe = p ** e
    phi_x = [(p * c) % pe for c in g]
    while len(phi_x) <= p:
        phi_x.append(0)
    phi_x[p] = (phi_x[p] + 1) % pe
    phi_pows = [[1]]
    for _ in range(1, B):
        phi_pows.append(poly_mul(phi_pows[-1], phi_x, pe))
    basis = [[0] * i + phi_pows[j] for i in range(A) for j in range(B)]
    L = [[poly_eval(hasse_deriv(bp, k, pe), a, pe) for bp in basis] for a in pts for k in range(M_ord)]
    return padic_snf_valuations(L, p, e)


def verify_pillar_3_and_4() -> None:
    # Babbage congruence p^2 | (C(n*p, p) - n) for all odd primes p <= 47 and n = 0..12
    bab_cnt = 0
    for p in primes_up_to(3, 47):
        p2 = p * p
        for n in range(13):
            verify((math.comb(n * p, p) - n) % p2 == 0, f"Babbage fail p={p} n={n}")
            bab_cnt += 1

    # Exact Hilbert inverse first column v^(A), last column u^(A+1), determinant det(H^(A)), and c_A = -1/A^2
    for A in range(1, 9):
        H = [[Fraction(1, r + j + 1) for j in range(A)] for r in range(A)]
        C = [[Fraction((-1) ** (k - i - 1), k * math.comb(k - 1, i)) for i in range(A)] for k in range(A, 2 * A)]
        num = math.prod(math.factorial(j) ** 3 for j in range(A))
        den = math.prod(math.factorial(A + j) for j in range(A))
        det_H = det_fraction(H)
        det_C = det_fraction(C)
        verify(det_H == Fraction(num, den), f"det(H^{A}) mismatch")
        verify(det_C == ((-1) ** (A * (A - 1) // 2)) * det_H, f"det(C_{A}) mismatch")
        # First column v^(A): H^(A) v = e_0, v_0 = A^2, next row = (-1)^(A-1) / C(2A, A)
        v = [((-1) ** j) * (j + 1) * math.comb(A, j + 1) * math.comb(A + j, j + 1) for j in range(A)]
        verify(v[0] == A * A, f"v_0 != A^2 at A={A}")
        for r in range(A):
            verify(sum(Fraction(v[j], r + j + 1) for j in range(A)) == (1 if r == 0 else 0), f"H*v fail A={A} r={r}")
        verify(sum(Fraction(v[j], A + j + 1) for j in range(A)) == Fraction((-1) ** (A - 1), math.comb(2 * A, A)),
               f"next-row extinction fail A={A}")
        # Last column u^(A+1): H^(A+1) u = e_A, u_A = (2A+1) * C(2A, A)^2
        u = [((-1) ** (A - j)) * (2 * A + 1) * math.comb(2 * A, A) * math.comb(A + j, j) * math.comb(A, j)
             for j in range(A + 1)]
        verify(u[A] == (2 * A + 1) * (math.comb(2 * A, A) ** 2), f"u_A corner fail A={A}")
        for r in range(A + 1):
            verify(sum(Fraction(u[j], r + j + 1) for j in range(A + 1)) == (1 if r == A else 0), f"H*u fail A={A} r={r}")

    # W_e Stepanov tariff staircase (65 cases) + k = p unit-promotion
    snf_cnt = 0
    for M_ord in range(1, 12):
        for e in (1, 2, 3, 4):
            dvp = stepanov_snf(11, e, 2, 5, M_ord, [1], [0])
            verify(dvp == [idx // 2 for idx in range(min(M_ord, 2 * e))], f"W_{e} SNF fail M={M_ord}")
            snf_cnt += 1
    for M_ord in (2, 3, 4, 5, 6, 7, 8):
        for e in (1, 2, 3):
            dvp = stepanov_snf(11, e, 2, 7, M_ord, [1, 2], [0])
            verify(dvp == sorted([idx // 2 for idx in range(min(M_ord, 2 * e))] * 2), f"s=2 W_{e} SNF fail M={M_ord}")
            snf_cnt += 1
    verify(snf_cnt == 65, "Expected 65 SNF staircase cases")

    verify(stepanov_snf(7, 2, 2, 5, 7, [1], [0]) == [0, 0, 1, 1], "k=p pre e=2")
    verify(stepanov_snf(7, 2, 2, 5, 8, [1], [0]) == [0, 0, 0, 1], "k=p promo 1 e=2")
    verify(stepanov_snf(7, 2, 2, 5, 9, [1], [0]) == [0, 0, 0, 0], "k=p promo 2 e=2")
    verify(stepanov_snf(7, 3, 2, 5, 7, [1], [0]) == [0, 0, 1, 1, 2, 2], "k=p pre e=3")
    verify(stepanov_snf(7, 3, 2, 5, 8, [1], [0]) == [0, 0, 0, 1, 2, 2], "k=p promo 1 e=3")
    verify(stepanov_snf(7, 3, 2, 5, 9, [1], [0]) == [0, 0, 0, 0, 2, 2], "k=p promo 2 e=3")

    # Magic Hilbert-Inverse Lift phi_A*(x) = x^p - (p / A^2) * x: saves 1 eq/pt at M=2A, dies at M=2A+1
    for p, A, B, pts, c0, cm_2A, cm_2Ap1 in [
        (5,  2, 10, [0, 1, 2, 3, 4], 18, 15, 19),
        (7,  2, 12, [1, 2, 3, 4, 5], 20, 15, 20),
        (7,  3, 8,  [1, 2],          12, 10, 12),
        (11, 3, 8,  [1, 2],          12, 10, 12),
    ]:
        cA = (-mod_inv(A * A, p)) % p
        verify(len(stepanov_snf(p, 2, A, B, 2 * A, pts, [0])) == c0, f"g=0 M=2A p={p} A={A}")
        verify(len(stepanov_snf(p, 2, A, B, 2 * A, pts, [0, cA])) == cm_2A, f"magic M=2A p={p} A={A}")
        verify(len(stepanov_snf(p, 2, A, B, 2 * A + 1, pts, [0, cA])) == cm_2Ap1, f"magic M=2A+1 p={p} A={A}")

    # Exhaustive 625-lift optimality at p = 5, A = 2
    p = 5
    max_drop = 0
    for c0 in range(p):
        for c1 in range(p):
            for c2 in range(p):
                for c3 in range(p):
                    om1 = [c0, c1, c2, c3, 1]
                    om2 = [(mod_inv(2, p) * c) % p for c in hasse_deriv(om1, 1, p)]
                    om3 = [(mod_inv(3, p) * c) % p for c in hasse_deriv(om1, 2, p)]
                    drop = sum(
                        2 - rank_mod_p([[poly_eval(om2, a, p), poly_eval(om1, a, p)],
                                        [poly_eval(om3, a, p), poly_eval(om2, a, p)]], p)
                        for a in range(p)
                    )
                    if drop > max_drop:
                        max_drop = drop
    verify(max_drop == 5, f"Exhaustive p=5 max_drop expected 5, got {max_drop}")

    print(f"PILLAR_3_AND_4_PASS: {bab_cnt} Babbage, A=1..8 Hilbert inv/det/extinction, 65/65 W_e SNF, 625-lift max_drop=5/10")


def main() -> None:
    verify_pillar_1()
    verify_pillar_2()
    verify_pillar_3_and_4()
    print("ALL_VERIFICATIONS_PASSED")


if __name__ == "__main__":
    main()
