#!/usr/bin/env python3
"""Zero-float exact-Z/Q verification harness for Portal Stepanov-GRH (2026-12-08).

Suites (100% pure Python stdlib, int / Fraction / F_p exact arithmetic, zero floats):
  1. Classical Finite-Field Stepanov Auxiliary-Polynomial Engine over F_p
     for elliptic curve y^2 = x^3 + x + 1 (p = 73, nontrivial bound |S_QR| <= 66 < 73)
     + Characteristic-0 Obstruction Negative Control over Q[x].
  2. Exact-Z CM-Curve Invariant Derivation Odd-Power p-adic Divisibility
     (alpo.ge/remark.pdf Step #2) for E/Z[i]: u'' = -2 u^3 (lemniscate sine),
     verifying v_p(D^n u(0)) >= sum_{k>=0} floor(n / p^(2k+1)) for ALL inert primes
     p == 3 (mod 4) up to p <= 97 and n <= 101, vs exact v_p(D^n u(0)) == 0 negative
     control for ALL split primes p == 1 (mod 4).
  3. Primary-Source Integrity & Effective-Bound Audit of alpo.ge/statements_only.tar.gz
     (SHA-256, 41/41 sorry-only audit, 0 shtuk/stepanov/theta tokens, exact rational
     abc benchmark verification against AbcInequalityRationals.NaturalInequalityAt).
"""
from __future__ import annotations

import hashlib
import json
import math
import pathlib
import re
import tarfile
from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    """Fail-closed invariant check safe under `python -O` (zero bare asserts)."""
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Suite 1: Exact F_p Stepanov Auxiliary-Polynomial Engine + Char-0 Control
# ---------------------------------------------------------------------------

def poly_trim_mod(a: list[int], p: int) -> list[int]:
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_add_mod(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim_mod(res, p)


def poly_mul_mod(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim_mod(res, p)


def poly_pow_mod(a: list[int], e: int, p: int) -> list[int]:
    res = [1]
    base = poly_trim_mod(a, p)
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, base, p)
        base = poly_mul_mod(base, base, p)
        e >>= 1
    return res


def poly_eval_mod(a: list[int], x: int, p: int) -> int:
    val = 0
    for c in reversed(a):
        val = (val * x + c) % p
    return val


def hasse_deriv_mod(a: list[int], m: int, p: int) -> list[int]:
    """Exact Hasse-Schmidt hyperderivative D^(m)(a) over F_p[x]."""
    if m == 0:
        return poly_trim_mod(a, p)
    if m >= len(a):
        return []
    res = []
    for k in range(m, len(a)):
        coeff = (math.comb(k, m) % p) * a[k] % p
        res.append(coeff)
    return poly_trim_mod(res, p)


def build_Pm_table(f: list[int], M: int, p: int) -> list[list[int]]:
    """Compute polynomials P_r(x) (0 <= r < M) satisfying:
       f(x)^r * D^(r)(f(x)^((p-1)/2)) == P_r(x) * f(x)^((p-1)/2)  in F_p[x].
    Recurrence from (r+1) D^(r+1)(g) = D^(1)(D^(r)(g)) for r+1 < p:
      With g = f^e (e = (p-1)/2 mod p = -1/2 mod p),
      D^(1)(P_r * f^(e-r)) = (P_r' * f + (e - r) * P_r * f') * f^(e - r - 1),
      so P_{r+1} = (r+1)^{-1} * (P_r' * f + (e - r) * P_r * f')  mod p.
    """
    require(M < p, f"Expected M < p, got M={M}, p={p}")
    e = ((p - 1) // 2) % p
    fp = hasse_deriv_mod(f, 1, p)
    P: list[list[int]] = [[1]]
    for r in range(M - 1):
        Pr = P[r]
        Pr_prime = hasse_deriv_mod(Pr, 1, p)
        term1 = poly_mul_mod(Pr_prime, f, p)
        coeff_e = (e - r) % p
        term2 = [(coeff_e * c) % p for c in poly_mul_mod(Pr, fp, p)]
        num = poly_add_mod(term1, term2, p)
        inv_rp1 = pow(r + 1, p - 2, p)
        P_next = [(inv_rp1 * c) % p for c in num]
        P.append(poly_trim_mod(P_next, p))
    return P


def nullspace_vector_mod(rows: list[list[int]], ncols: int, p: int) -> list[int] | None:
    """Exact Gaussian elimination over F_p returning one nonzero nullspace vector."""
    mat = [r[:] for r in rows]
    nrows = len(mat)
    pivots: list[tuple[int, int]] = []
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, nrows):
            if mat[i][c] % p != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c], p - 2, p)
        row_r = mat[r]
        for j in range(c, ncols):
            row_r[j] = (row_r[j] * inv) % p
        for i in range(nrows):
            if i != r and mat[i][c] != 0:
                factor = mat[i][c]
                row_i = mat[i]
                for j in range(c, ncols):
                    if row_r[j]:
                        row_i[j] = (row_i[j] - factor * row_r[j]) % p
        pivots.append((r, c))
        r += 1
        if r == nrows:
            break
    pivot_cols = {c for _, c in pivots}
    free_cols = [c for c in range(ncols) if c not in pivot_cols]
    if not free_cols:
        return None
    vec = [0] * ncols
    fc = free_cols[0]
    vec[fc] = 1
    for pr, pc in pivots:
        vec[pc] = (-mat[pr][fc]) % p
    return vec


def run_stepanov_fp_suite(p: int = 73, K: int = 35, J: int = 10, M: int = 12) -> dict:
    """Construct and verify an exact Stepanov auxiliary polynomial over F_p for y^2 = x^3 + x + 1."""
    require(2 * K + 1 < p, "Carry-free non-vanishing condition 2K + 1 < p violated")
    require(M < p, f"Expected M < p, got M={M}, p={p}")
    f = [1, 1, 0, 1]  # f(x) = x^3 + x + 1 (disc = -4 - 27 = -31, squarefree for p != 31)
    require((-31) % p != 0, f"Curve singular mod p={p}")

    P_table = build_Pm_table(f, M, p)
    f_pows = [poly_pow_mod(f, r, p) for r in range(M + 1)]

    # Unknown layout: u_{j,a} for 0 <= j < J, 0 <= a < K (first J*K),
    #                 v_{j,a} for 0 <= j < J, 0 <= a < K (next J*K).
    n_unknowns = 2 * J * K
    rows: list[list[int]] = []

    for m in range(M):
        max_deg = (K - 1) + 2 * m + (J - 1)
        block = [[0] * n_unknowns for _ in range(max_deg + 1)]
        fm = f_pows[m]
        # Contribution of u_{j,a} * x^a * x^(p*j):
        # f^m * D^(m)(x^a) * x^j = comb(a, m) * x^(a - m + j) * f^m
        for j in range(J):
            for a in range(m, K):
                col = j * K + a
                cm = math.comb(a, m) % p
                if cm == 0:
                    continue
                shift = a - m + j
                for d_idx, c_val in enumerate(fm):
                    if c_val:
                        block[shift + d_idx][col] = (block[shift + d_idx][col] + cm * c_val) % p
        # Contribution of v_{j,a} * x^a * f^((p-1)/2) * x^(p*j):
        # sum_{r=0}^m D^(m-r)(x^a) * f^(m-r) * P_r(x) * x^j
        for r in range(m + 1):
            poly_r = poly_mul_mod(f_pows[m - r], P_table[r], p)
            if not poly_r:
                continue
            for j in range(J):
                for a in range(m - r, K):
                    col = J * K + j * K + a
                    cmr = math.comb(a, m - r) % p
                    if cmr == 0:
                        continue
                    shift = a - (m - r) + j
                    for d_idx, c_val in enumerate(poly_r):
                        if c_val:
                            block[shift + d_idx][col] = (block[shift + d_idx][col] + cmr * c_val) % p
        rows.extend(block)

    sol = nullspace_vector_mod(rows, n_unknowns, p)
    require(sol is not None, "Expected nonempty Stepanov nullspace")

    # Explicitly reconstruct Psi(x) = sum_j (u_j(x) + v_j(x) * f(x)^((p-1)/2)) * x^(p*j) in F_p[x]
    f_half = poly_pow_mod(f, (p - 1) // 2, p)
    Psi: list[int] = []
    for j in range(J):
        u_j = poly_trim_mod(sol[j * K : (j + 1) * K], p)
        v_j = poly_trim_mod(sol[J * K + j * K : J * K + (j + 1) * K], p)
        term = poly_add_mod(u_j, poly_mul_mod(v_j, f_half, p), p)
        if term:
            shifted = [0] * (p * j) + term
            Psi = poly_add_mod(Psi, shifted, p)
    require(len(Psi) > 0, "Psi vanished identically despite 2K + 1 < p!")
    deg_Psi = len(Psi) - 1

    # Enumerate exact F_p points on C: y^2 = x^3 + x + 1
    qr_points = []
    n_roots_f = 0
    for x0 in range(p):
        fx = poly_eval_mod(f, x0, p)
        if fx == 0:
            n_roots_f += 1
        elif pow(fx, (p - 1) // 2, p) == 1:
            qr_points.append(x0)

    # Directly verify D^(m)(Psi)(x0) == 0 for ALL 0 <= m < M and ALL x0 in S_QR
    checked_vanishings = 0
    for m in range(M):
        Dm_Psi = hasse_deriv_mod(Psi, m, p)
        for x0 in qr_points:
            require(poly_eval_mod(Dm_Psi, x0, p) == 0, f"Failed vanishing at m={m}, x0={x0}")
            checked_vanishings += 1

    stepanov_qr_bound = deg_Psi // M
    exact_curve_pts = 1 + n_roots_f + 2 * len(qr_points)  # incl. point at infinity
    stepanov_curve_bound = 1 + n_roots_f + 2 * stepanov_qr_bound
    hasse_weil_upper = p + 1 + math.isqrt(4 * p)

    require(len(qr_points) <= stepanov_qr_bound, "Stepanov upper bound violated")
    require(stepanov_qr_bound < p, "Expected nontrivial bound strictly below p")

    # Characteristic-0 Obstruction Negative Control over Q[x]:
    # Over Q, D^(m)(x^(p*j)) = comb(p*j, m) * x^(p*j - m) != 0 for 1 <= m < p.
    # For small toy (p_ctrl=7, K_ctrl=3, J_ctrl=3, M_ctrl=4), imposing D^(m)(sum_{j=0}^{J-1} u_j(x) x^(p*j)) == 0
    # in F_7[x] vs Q[x] at all x in {0, ..., p-1}:
    p_c, K_c, J_c, M_c = 7, 3, 3, 4
    # In F_7: D^(m)(u_j * x^(7j)) = D^(m)(u_j) * x^(7j), so for m >= K_c = 3, D^(m)(u_j) == 0 AUTOMATICALLY!
    # Check exact hyperderivative of x^7 in F_7 vs Q:
    fp_d1_xp = math.comb(p_c, 1) % p_c  # 0 in F_7
    q_d1_xp = Fraction(math.comb(p_c, 1), 1)  # 7 != 0 in Q
    require(fp_d1_xp == 0 and q_d1_xp == 7, "Unexpected D^(1)(x^7) control values")

    # Exact rank test over Q vs F_7: evaluate D^(m)(sum_{j=0}^{J_c-1} sum_{a=0}^{K_c-1} c_{j,a} x^(a + 7j)) at x in {0..6} for 0 <= m < 2
    # Unknowns = 9. Equations = 7 * 2 = 14.
    # Over F_7: x^(7j) == x^j at x in F_7 and D^(1)(x^(7j)) == 0, so effective degree <= (K_c-1)+(J_c-1) = 4 (< 7),
    # forcing rank <= 5 (nullspace dim >= 4!).
    # Over Q: degrees span {0,1,2, 7,8,9, 14,15,16} (9 distinct monomials, confluent Vandermonde is FULL RANK 9, nullspace dim 0!).
    cols_c = [(j, a) for j in range(J_c) for a in range(K_c)]
    mat_fp = []
    mat_q = []
    for x0 in range(p_c):
        for m in range(2):
            row_fp = []
            row_q = []
            for j, a in cols_c:
                deg = a + p_c * j
                val_fp = (math.comb(deg, m) % p_c) * pow(x0, deg - m, p_c) % p_c if deg >= m else 0
                val_q = Fraction(math.comb(deg, m) * (x0 ** (deg - m)), 1) if deg >= m else Fraction(0)
                row_fp.append(val_fp)
                row_q.append(val_q)
            mat_fp.append(row_fp)
            mat_q.append(row_q)

    def rank_mod(M_in: list[list[int]], mod: int) -> int:
        A = [r[:] for r in M_in]
        rk = 0
        nc = len(A[0])
        for c in range(nc):
            piv = next((i for i in range(rk, len(A)) if A[i][c] % mod != 0), -1)
            if piv == -1:
                continue
            A[rk], A[piv] = A[piv], A[rk]
            inv = pow(A[rk][c], mod - 2, mod)
            for j in range(c, nc):
                A[rk][j] = (A[rk][j] * inv) % mod
            for i in range(rk + 1, len(A)):
                if A[i][c]:
                    fac = A[i][c]
                    for j in range(c, nc):
                        A[i][j] = (A[i][j] - fac * A[rk][j]) % mod
            rk += 1
        return rk

    def rank_Q(M_in: list[list[Fraction]]) -> int:
        A = [r[:] for r in M_in]
        rk = 0
        nc = len(A[0])
        for c in range(nc):
            piv = next((i for i in range(rk, len(A)) if A[i][c] != 0), -1)
            if piv == -1:
                continue
            A[rk], A[piv] = A[piv], A[rk]
            inv = Fraction(1, 1) / A[rk][c]
            for j in range(c, nc):
                A[rk][j] *= inv
            for i in range(rk + 1, len(A)):
                if A[i][c] != 0:
                    fac = A[i][c]
                    for j in range(c, nc):
                        A[i][j] -= fac * A[rk][j]
            rk += 1
        return rk

    rk_fp = rank_mod(mat_fp, p_c)
    rk_q = rank_Q(mat_q)
    require(rk_fp < len(cols_c), f"Expected nontrivial nullspace over F_7, got rank {rk_fp}")
    require(rk_q == len(cols_c), f"Expected full-rank collapse over Q, got rank {rk_q}")

    return {
        "curve": "y^2 = x^3 + x + 1",
        "p": p,
        "params": {"K": K, "J": J, "M": M, "carry_free_2K_plus_1": 2 * K + 1},
        "system_shape": {"equations": len(rows), "unknowns": n_unknowns},
        "deg_Psi": deg_Psi,
        "exact_S_QR": len(qr_points),
        "stepanov_S_QR_upper_bound": stepanov_qr_bound,
        "nontrivial_beats_p": stepanov_qr_bound < p,
        "checked_hyperderivative_vanishings": checked_vanishings,
        "exact_curve_points": exact_curve_pts,
        "stepanov_curve_upper_bound": stepanov_curve_bound,
        "hasse_weil_upper": hasse_weil_upper,
        "char0_negative_control": {
            "p_ctrl": p_c,
            "unknowns": len(cols_c),
            "equations": len(mat_fp),
            "fp_D1_xp": fp_d1_xp,
            "Q_D1_xp": int(q_d1_xp),
            "rank_over_Fp": rk_fp,
            "nullity_over_Fp": len(cols_c) - rk_fp,
            "rank_over_Q": rk_q,
            "nullity_over_Q": len(cols_c) - rk_q,
        },
        "status": "PASS",
    }


# ---------------------------------------------------------------------------
# Suite 2: Exact-Z CM-Curve Invariant Derivation Divisibility (remark.pdf #2)
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def vp(val: int, p: int) -> int:
    require(val != 0, "vp undefined at 0")
    v = 0
    val = abs(val)
    while val % p == 0:
        val //= p
        v += 1
    return v


def odd_power_legendre(n: int, p: int) -> int:
    """sum_{k >= 0} floor(n / p^(2k+1)) == inert-prime von Mangoldt odd-power weight."""
    s = 0
    pk = p
    while pk <= n:
        s += n // pk
        pk *= p * p
    return s


def run_cm_derivation_suite(N: int = 101) -> dict:
    """Verify exact odd-power p-adic divisibility on E/Z[i]: u'' = -2 u^3 (lemniscate sine)."""
    c = [0] * (N + 1)
    c[1] = 1
    for n in range(N - 1):
        s = 0
        for i in range(1, n + 1, 4):
            ci = c[i]
            for j in range(1, n + 1 - i, 4):
                k = n - i - j
                if k >= 1 and k % 4 == 1:
                    s += math.comb(n, i) * math.comb(n - i, j) * ci * c[j] * c[k]
        c[n + 2] = -2 * s

    odd_primes = [p for p in range(3, N) if is_prime(p)]
    inert_primes = [p for p in odd_primes if p % 4 == 3]
    split_primes = [p for p in odd_primes if p % 4 == 1]

    inert_checks = 0
    inert_exact_hits = 0
    inert_samples = {}
    for p in inert_primes:
        hits_p = 0
        for n in range(1, N + 1, 4):
            v = vp(c[n], p)
            lb = odd_power_legendre(n, p)
            require(v >= lb, f"Inert divisibility failed at p={p}, n={n}: v={v} < {lb}")
            inert_checks += 1
            if v == lb and lb > 0:
                inert_exact_hits += 1
                hits_p += 1
        if p in (3, 7, 11, 19, 23):
            inert_samples[str(p)] = {
                "n=101_vp": vp(c[101], p),
                "n=101_odd_pow_lb": odd_power_legendre(101, p),
                "n=101_full_legendre": sum(101 // (p ** r) for r in range(1, 8)),
                "exact_tight_hits_n_le_101": hits_p,
            }

    split_checks = 0
    split_max_vp = 0
    for p in split_primes:
        for n in range(1, N + 1, 4):
            v = vp(c[n], p)
            require(v == 0, f"Split negative control failed at p={p}, n={n}: v={v} != 0")
            split_checks += 1
            split_max_vp = max(split_max_vp, v)

    # Exact identity: sum_{p inert <= N} log(p) * odd_power_legendre(N, p) corresponds to
    # exact integer product prod_{p inert} p^(odd_power_legendre(N, p)) == prod_{n<=N, odd prime power of inert p} p^(floor(N/n))
    lhs_prod = 1
    for p in inert_primes:
        lhs_prod *= p ** odd_power_legendre(N, p)
    rhs_prod = 1
    for p in odd_primes:
        chi = 1 if p % 4 == 1 else -1
        pk = p
        r = 1
        while pk <= N:
            weight = (1 - (chi ** r)) // 2  # 1 iff inert & odd power, else 0
            if weight:
                rhs_prod *= p ** (N // pk)
            pk *= p
            r += 1
    require(lhs_prod == rhs_prod, "Inert odd-power product mismatch")
    require(c[N] % lhs_prod == 0, "Inert odd-power product failed to divide c[N]")

    return {
        "cm_curve": "u'' = -2 u^3 (lemniscate sine, CM by Z[i], j = 1728)",
        "max_order_N": N,
        "c_101_bit_length": c[N].bit_length(),
        "inert_primes_tested": len(inert_primes),
        "split_primes_tested": len(split_primes),
        "inert_pair_checks_passed": inert_checks,
        "inert_exact_equality_hits": inert_exact_hits,
        "split_negative_control_checks_all_zero": split_checks,
        "split_max_vp_observed": split_max_vp,
        "inert_odd_power_product_divides_c101": True,
        "inert_odd_power_product_bit_length": lhs_prod.bit_length(),
        "samples": inert_samples,
        "status": "PASS",
    }


# ---------------------------------------------------------------------------
# Suite 3: Primary-Source Audit of alpo.ge/statements_only.tar.gz
# ---------------------------------------------------------------------------

def natural_radical(m: int) -> int:
    rad = 1
    d = 2
    n = m
    while d * d <= n:
        if n % d == 0:
            rad *= d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        rad *= n
    return rad


def run_statements_audit_suite() -> dict:
    tar_path = pathlib.Path.home() / ".cache/stepanov_grh_dec08/statements_only.tar.gz"
    sha256 = hashlib.sha256(tar_path.read_bytes()).hexdigest()
    require(sha256 == "8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796", "Archive SHA-256 mismatch")

    file_count = 0
    total_lines = 0
    total_theorems = 0
    total_sorries = 0
    total_axioms = 0
    total_opaques = 0
    mechanism_hits = {k: 0 for k in ("shtuk", "stepanov", "theta", "motive", "arakelov", "condensed")}
    with tarfile.open(tar_path, "r:gz") as tf:
        for member in tf.getmembers():
            if not member.isfile() or not member.name.endswith(".lean"):
                continue
            file_count += 1
            txt = tf.extractfile(member).read().decode("utf-8", errors="replace")
            total_lines += len(txt.splitlines())
            total_theorems += len(re.findall(r"(?m)^(?:theorem|lemma)\b", txt))
            total_sorries += len(re.findall(r"\bsorry\b", txt))
            total_axioms += len(re.findall(r"(?m)^\s*axiom\b", txt))
            total_opaques += len(re.findall(r"(?m)^\s*opaque\b", txt))
            low = txt.lower()
            for k in mechanism_hits:
                mechanism_hits[k] += low.count(k)

    require(file_count == 41, f"Expected 41 files, got {file_count}")
    require(total_lines == 7424, f"Expected 7424 lines, got {total_lines}")
    require(total_theorems == 41 and total_sorries == 41, "Unexpected theorem/sorry counts")
    require(total_axioms == 0 and total_opaques == 0, "Unexpected axioms/opaques")
    require(all(v == 0 for v in mechanism_hits.values()), f"Unexpected mechanism hits: {mechanism_hits}")

    # Exact integer sanity check on high-quality classical abc triples against AbcInequalityRationals:
    # c <= K * rad(a*b*c)^(1 + 1/(n+1))  <=>  c^(n+1) <= K^(n+1) * rad(a*b*c)^(n+2)
    triples = [
        ("Reyssat_1987", 2, (3 ** 10) * 109, 23 ** 5),
        ("deWeger_1987", 1, 2 * (3 ** 7), (5 ** 4) * 7),
        ("Nitaj_1993", 11 ** 2, (3 ** 2) * (5 ** 6) * (7 ** 3), (2 ** 21) * 23),
    ]
    triple_checks = []
    for name, a, b, c_val in triples:
        require(a + b == c_val and math.gcd(a, b) == 1, f"Invalid abc triple {name}")
        rad = natural_radical(a * b * c_val)
        # Check exact inequality c^2 <= rad^3? No, for quality > 1.5, c^2 > rad^3 (i.e. eps=1/2 needs K > 1!)
        exceeds_unit_eps_half = (c_val ** 2) > (rad ** 3)
        # Compute minimal integer K for eps = 1/2 (n=1): ceil(c / rad^(3/2)) -> exact integer check via K^2 * rad^3 >= c^2
        # Minimal integer K such that K^2 * rad^3 >= c^2:
        num = c_val ** 2
        den = rad ** 3
        k_sq_min = (num + den - 1) // den
        k_min = math.isqrt(k_sq_min)
        if k_min * k_min * den < num:
            k_min += 1
        require((k_min ** 2) * den >= num and ((k_min - 1) ** 2) * den < num, f"Invalid k_min for {name}")
        triple_checks.append({
            "name": name,
            "a": a,
            "b": b,
            "c": c_val,
            "rad_abc": rad,
            "exceeds_K1_at_eps_half": exceeds_unit_eps_half,
            "min_int_K_at_eps_half": k_min,
        })

    return {
        "archive_sha256": sha256,
        "files": file_count,
        "lines": total_lines,
        "theorems": total_theorems,
        "sorries": total_sorries,
        "axioms": total_axioms,
        "opaques": total_opaques,
        "mechanism_keyword_counts": mechanism_hits,
        "classical_abc_exact_int_checks": triple_checks,
        "status": "PASS",
    }


def main() -> None:
    report = {
        "schema": "expedition.stepanov_grh_dec08_toy_cert.v1",
        "zero_float": True,
        "suite1_stepanov_fp": run_stepanov_fp_suite(p=73, K=35, J=10, M=12),
        "suite2_cm_derivation_padic": run_cm_derivation_suite(N=101),
        "suite3_statements_only_audit": run_statements_audit_suite(),
    }
    out = pathlib.Path.home() / "Projects/expedition/scratch/STEPANOV_GRH_DEC08_TOY_CERT.json"
    raw = json.dumps(report, indent=2, sort_keys=True) + "\n"
    out.write_text(raw)
    cert_sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    print(f"ALL 3 SUITES PASS | cert_path={out} | sha256={cert_sha}")
    print("Suite 1 (Stepanov F_73):", json.dumps(report["suite1_stepanov_fp"]))
    print("Suite 2 (CM Z[i] p-adic):", json.dumps({k: v for k, v in report["suite2_cm_derivation_padic"].items() if k != "samples"}))
    print("Suite 3 (statements_only):", json.dumps({k: v for k, v in report["suite3_statements_only_audit"].items() if k != "classical_abc_exact_int_checks"}))


if __name__ == "__main__":
    main()
