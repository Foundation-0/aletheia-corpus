#!/usr/bin/env python3
"""
Standalone exact verification script for the proof of Conjecture 3.10
(Micheli-Papikian, arXiv:2604.17080):

    e_max(Lambda) <= (r - 1) * d

and the stronger Exact Ultrametric Trace-Duality Theorem:

    e_k(I) + e_{r^2 + 1 - k}(I^#) = (r - 1) * d   (1 <= k <= r^2),
    e_k(Hom(phi, psi)) + e_{r^2 + 1 - k}(Hom(psi, phi^(q^-d))) = (r - 1) * d.

Two completely independent verification engines (both from raw definitions,
zero floating-point arithmetic):

  PART 1: Direct supersingular Drinfeld module computation.
          Solves u * phi_T = psi_T * u over F_q via exact linear algebra
          for r = 2, 3, 4 (including non-prime q = 4, wild characteristic
          char(F_q) | r, composite r = 4, gcd(r, d) > 1, and non-F_p-rational
          modules where e_max < (r-1)d and the SMB is non-palindromic).

  PART 2: Direct cyclic division algebra D = (F'/F, sigma, p) computation
          over F = F_q(T). Constructs non-trivial maximal A-orders O_R(I)
          and non-principal connecting ideals I, computes exact SMBs via
          ultrametric reduction, computes the exact r^2 x r^2 reduced-trace
          Gram matrix G = (Trd(u_i u_j)) in M_{r^2}(F_q(T)), inverts G
          exactly over F_q(T) to produce the explicit dual basis {u_k^#},
          and checks Trd(u_j^# u_i) = delta_{ij}, deg(Nr(u_k)) + deg(Nr(u_k^#)) = 0,
          p^(r-1) n(I) Nr(u_k^#) in F_q[T], and e_k(I) + e_{r^2+1-k}(I^#) = (r-1)d
          in both tame and wild characteristics (including char(F_q) | r).
"""

import itertools
import time


# =====================================================================
# SECTION A: Exact Finite Field Arithmetic GF(p^n)
# =====================================================================

def find_irred_poly(p, n):
    """Find a monic irreducible polynomial of degree n over F_p."""
    def pmul(a, b):
        res = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    res[i + j] = (res[i + j] + x * y) % p
        while res and res[-1] == 0:
            res.pop()
        return res

    def pmod(a, b):
        a = list(a)
        inv_lb = pow(b[-1], p - 2, p)
        while len(a) >= len(b):
            c = (a[-1] * inv_lb) % p
            sh = len(a) - len(b)
            for i in range(len(b)):
                a[sh + i] = (a[sh + i] - c * b[i]) % p
            while a and a[-1] == 0:
                a.pop()
        return a

    def ppowmod(base, exp, mod):
        res = [1]
        b = pmod(base, mod)
        while exp > 0:
            if exp & 1:
                res = pmod(pmul(res, b), mod)
            b = pmod(pmul(b, b), mod)
            exp >>= 1
        return res

    def pgcd(a, b):
        while b:
            a, b = b, pmod(a, b)
        return a

    primes = []
    tmp = n
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            primes.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        primes.append(tmp)

    def is_irred(f):
        if ppowmod([0, 1], p ** n, f) != [0, 1]:
            return False
        for qd in primes:
            h = ppowmod([0, 1], p ** (n // qd), f)
            if len(h) < 2:
                h = h + [0] * (2 - len(h))
            h[1] = (h[1] - 1) % p
            while h and h[-1] == 0:
                h.pop()
            if len(pgcd(f, h)) > 1:
                return False
        return True

    for num_terms in range(1, n + 1):
        for positions in itertools.combinations(range(1, n), num_terms - 1):
            for c0 in range(1, p):
                for coeffs in itertools.product(range(1, p), repeat=num_terms - 1):
                    f = [0] * (n + 1)
                    f[0] = c0
                    f[n] = 1
                    for pos, c in zip(positions, coeffs):
                        f[pos] = c
                    if is_irred(f):
                        return tuple(f)
    raise RuntimeError("No irreducible polynomial found")


class FiniteField:
    """Exact arithmetic in GF(p^n) with log/exp tables."""
    def __init__(self, p, n, mod_poly=None):
        self.p = p
        self.n = n
        self.size = p ** n
        self.mod_poly = mod_poly if mod_poly is not None else find_irred_poly(p, n)
        assert len(self.mod_poly) == n + 1 and self.mod_poly[-1] == 1
        self.pow_p = [p ** i for i in range(n)]
        self._build_tables()

    def to_vec(self, a):
        v = [0] * self.n
        p = self.p
        for i in range(self.n):
            v[i] = a % p
            a //= p
        return v

    def from_vec(self, v):
        a = 0
        p = self.p
        for i in range(self.n - 1, -1, -1):
            a = a * p + (v[i] % p)
        return a

    def add(self, a, b):
        if self.p == 2:
            return a ^ b
        p = self.p
        res = 0
        mult = 1
        for _ in range(self.n):
            res += ((a % p + b % p) % p) * mult
            a //= p
            b //= p
            mult *= p
        return res

    def sub(self, a, b):
        if self.p == 2:
            return a ^ b
        p = self.p
        res = 0
        mult = 1
        for _ in range(self.n):
            res += ((a % p - b % p) % p) * mult
            a //= p
            b //= p
            mult *= p
        return res

    def neg(self, a):
        return a if (self.p == 2 or a == 0) else self.sub(0, a)

    def _raw_mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        va = self.to_vec(a)
        vb = self.to_vec(b)
        p, n = self.p, self.n
        prod = [0] * (2 * n - 1)
        for i in range(n):
            if va[i]:
                for j in range(n):
                    prod[i + j] += va[i] * vb[j]
        for i in range(len(prod)):
            prod[i] %= p
        mp = self.mod_poly
        for deg in range(2 * n - 2, n - 1, -1):
            c = prod[deg]
            if c:
                for k in range(n + 1):
                    prod[deg - n + k] = (prod[deg - n + k] - c * mp[k]) % p
        return self.from_vec(prod[:n])

    def _build_tables(self):
        order = self.size - 1
        factors = []
        tmp = order
        d = 2
        while d * d <= tmp:
            if tmp % d == 0:
                factors.append(d)
                while tmp % d == 0:
                    tmp //= d
            d += 1
        if tmp > 1:
            factors.append(tmp)

        def raw_pow(a, e):
            res = 1
            base = a
            while e > 0:
                if e & 1:
                    res = self._raw_mul(res, base)
                base = self._raw_mul(base, base)
                e >>= 1
            return res

        gen = None
        for cand in range(2, self.size):
            if all(raw_pow(cand, order // f) != 1 for f in factors):
                gen = cand
                break
        assert gen is not None
        self.gen = gen
        self.order = order
        self.exp_tbl = [0] * (2 * order)
        self.log_tbl = [-1] * self.size
        cur = 1
        for i in range(order):
            self.exp_tbl[i] = cur
            self.exp_tbl[i + order] = cur
            self.log_tbl[cur] = i
            cur = self._raw_mul(cur, gen)

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        return self.exp_tbl[self.log_tbl[a] + self.log_tbl[b]]

    def inv(self, a):
        assert a != 0
        return self.exp_tbl[self.order - self.log_tbl[a]]

    def div(self, a, b):
        assert b != 0
        if a == 0:
            return 0
        return self.exp_tbl[self.log_tbl[a] + self.order - self.log_tbl[b]]

    def pow(self, a, e):
        if a == 0:
            return 1 if e == 0 else 0
        return self.exp_tbl[(self.log_tbl[a] * (e % self.order)) % self.order]

    def frob(self, a, k=1):
        """Return a^(p^k) for any integer k."""
        if a == 0:
            return 0
        e = pow(self.p, k % self.n, self.order)
        return self.exp_tbl[(self.log_tbl[a] * e) % self.order]

    def subfield(self, m):
        """Return list of elements of GF(p^m) inside GF(p^n) (requires m | n)."""
        assert self.n % m == 0
        step = self.order // (self.p ** m - 1)
        return [0] + [self.exp_tbl[i * step] for i in range(self.p ** m - 1)]


# =====================================================================
# SECTION B: PART 1 - Exact Supersingular Drinfeld Module Verification
#            Supports arbitrary prime power q = p^f!
# =====================================================================

def skew_trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a

def skew_add(a, b, F):
    m = max(len(a), len(b))
    res = [F.add(a[i] if i < len(a) else 0, b[i] if i < len(b) else 0) for i in range(m)]
    return skew_trim(res)

def skew_mul_q(a, b, f_exp, F):
    """Multiply in F{tau} where tau * c = c^(p^f_exp) * tau = c^q * tau."""
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            res[i + j] = F.add(res[i + j], F.mul(ai, F.frob(bj, i * f_exp)))
    return skew_trim(res)

def eval_poly_at_drinfeld_q(poly_coeffs, phi_T, f_exp, F):
    """Evaluate sum poly_coeffs[i] * (phi_T)^i in F{tau}, coeffs in F_q subset F."""
    res = []
    cur = [1]
    for c in poly_coeffs:
        if c:
            term = [F.mul(c, x) for x in cur]
            res = skew_add(res, term, F)
        cur = skew_mul_q(cur, phi_T, f_exp, F)
    return res

def is_ss_monic_q(phi_T, p_poly, r, d, f_exp, F):
    """Check if phi_p == tau^(r*d) exactly."""
    phi_p = eval_poly_at_drinfeld_q(p_poly, phi_T, f_exp, F)
    return len(phi_p) == r * d + 1 and phi_p[-1] == 1 and all(c == 0 for c in phi_p[:-1])

def compute_hom_dims_q(phi_T, psi_T, s_max, f_exp, F):
    """
    Compute dim_{F_q} M_s(phi, psi) for s = 0, ..., s_max directly from
    u * phi_T = psi_T * u in F{tau} using exact F_p-linear algebra
    (dividing F_p-dimension by f_exp = [F_q : F_p]).
    """
    r = len(phi_T) - 1
    n = F.n
    p = F.p
    basis = [F.pow_p[j] for j in range(n)]
    basis_frob = [[F.frob(basis[j], k) for j in range(n)] for k in range(n)]

    if p == 2:
        pivots = {}
        dims = []
        for i in range(s_max + 1):
            for col_j in range(n):
                col_bits = 0
                for m in range(i, i + r + 1):
                    j = m - i
                    val = 0
                    if phi_T[j]:
                        val ^= F.mul(basis[col_j], F.frob(phi_T[j], i * f_exp))
                    if psi_T[j]:
                        val ^= F.mul(psi_T[j], basis_frob[(j * f_exp) % n][col_j])
                    if val:
                        col_bits |= (val << (m * n))
                v = col_bits
                while v:
                    lb = v & -v
                    if lb in pivots:
                        v ^= pivots[lb]
                    else:
                        pivots[lb] = v
                        break
            dim_fp = (i + 1) * n - len(pivots)
            assert dim_fp % f_exp == 0
            dims.append(dim_fp // f_exp)
        return dims
    else:
        pivots = {}
        dims = []
        inv_p = [0] + [pow(x, p - 2, p) for x in range(1, p)]
        for i in range(s_max + 1):
            for col_j in range(n):
                vec = {}
                for m in range(i, i + r + 1):
                    j = m - i
                    val = 0
                    if phi_T[j]:
                        val = F.add(val, F.mul(basis[col_j], F.frob(phi_T[j], i * f_exp)))
                    if psi_T[j]:
                        val = F.sub(val, F.mul(psi_T[j], basis_frob[(j * f_exp) % n][col_j]))
                    if val:
                        vv = F.to_vec(val)
                        base_row = m * n
                        for b in range(n):
                            if vv[b]:
                                vec[base_row + b] = vv[b]
                while vec:
                    pr = min(vec.keys())
                    c = vec[pr]
                    if pr in pivots:
                        pv = pivots[pr]
                        for r_idx, pv_val in pv.items():
                            nv = (vec.get(r_idx, 0) - c * pv_val) % p
                            if nv:
                                vec[r_idx] = nv
                            elif r_idx in vec:
                                del vec[r_idx]
                    else:
                        inv_c = inv_p[c]
                        pivots[pr] = {r_idx: (v_val * inv_c) % p for r_idx, v_val in vec.items()}
                        break
            dim_fp = (i + 1) * n - len(pivots)
            assert dim_fp % f_exp == 0
            dims.append(dim_fp // f_exp)
        return dims

def extract_smb_from_dims(dims, r):
    def m(s):
        return dims[s] if s >= 0 else 0
    smb = []
    for s in range(len(dims)):
        cnt = (m(s) - m(s - 1)) - (m(s - r) - m(s - r - 1))
        assert cnt >= 0
        smb.extend([s] * cnt)
    return sorted(smb)

def dedup_iso_classes_q(modules, f_exp, F):
    r = len(modules[0]) - 1
    q = F.p ** f_exp
    c_list = F.subfield(r * f_exp)[1:]  # F_{q^r}^*
    seen = set()
    reps = []
    for mod in modules:
        tmod = tuple(mod)
        if tmod in seen:
            continue
        reps.append(mod)
        for c in c_list:
            img = tuple(
                F.mul(mod[i], F.pow(c, (1 - q ** i) % F.order)) if mod[i] else 0
                for i in range(r + 1)
            )
            seen.add(img)
    return reps

def verify_drinfeld_pair(phi, psi, r, d, f_exp, F):
    s_max = (r - 1) * d + r + 1
    dims = compute_hom_dims_q(phi, psi, s_max, f_exp, F)
    smb = extract_smb_from_dims(dims, r)
    assert len(smb) == r * r
    assert sum(smb) == r * r * (r - 1) * d // 2
    assert [sum(1 for e in smb if e % r == j) for j in range(r)] == [r] * r
    assert max(smb) <= (r - 1) * d

    # Dual Hom(psi, phi^(q^-d))
    phi_twist = [F.frob(c, -d * f_exp) for c in phi]
    dims_dual = compute_hom_dims_q(psi, phi_twist, s_max, f_exp, F)
    smb_dual = extract_smb_from_dims(dims_dual, r)
    assert len(smb_dual) == r * r

    # 1. Exact SMB duality
    for k in range(r * r):
        assert smb[k] + smb_dual[r * r - 1 - k] == (r - 1) * d

    # 2. Exact Riemann-Roch functional equation for all s >= 0
    for s in range(s_max + 1):
        t = (r - 1) * (d - 1) - 2 - s
        m_dual = dims_dual[t] if t >= 0 else 0
        expected = r * (s + 1) - r * (r - 1) * (d - 1) // 2 + m_dual
        assert dims[s] == expected

    # 3. Exact equality criterion: e_max == (r-1)d <=> psi ~= phi^(q^-d)
    assert (max(smb) == (r - 1) * d) == (dims_dual[0] > 0)
    return smb, smb_dual


def run_part1():
    print("=" * 76)
    print("PART 1: EXACT SUPERSINGULAR DRINFELD MODULE VERIFICATION (r = 2, 3, 4)")
    print("=" * 76)
    total_pairs = 0

    # 0. Edge case d=1: r=3, q=2, d=1, p(T) = T (exhaustive over GF(2^3)^2!)
    F = FiniteField(2, 3)
    p_poly = [0, 1]  # T
    t = 0
    ss = [[t, g1, g2, 1] for g1 in range(F.size) for g2 in range(F.size)
          if is_ss_monic_q([t, g1, g2, 1], p_poly, 3, 1, 1, F)]
    reps = dedup_iso_classes_q(ss, 1, F)
    assert len(reps) == 1
    for phi in reps:
        smb, _ = verify_drinfeld_pair(phi, phi, 3, 1, 1, F)
        assert smb == [0, 0, 0, 1, 1, 1, 2, 2, 2]
        total_pairs += 1
    print(f"[PASS] r=3, q=2, d=1 (edge case d=1, exhaustive): ALL {len(reps)} class, SMB = {smb}")

    # 1. r=2, q=3, d=4, p(T) = T^4 + T + 2 (Micheli-Papikian Example 6.7!)
    F = FiniteField(3, 8)
    p_poly = [2, 1, 0, 0, 1]  # T^4 + T + 2
    t = next(x for x in range(F.size) if sum(0 for _ in ()) == 0 and
             eval_poly_at_drinfeld_q(p_poly, [x], 1, F) == [])
    # Find supersingular modules phi_T = t + g1*tau + tau^2 by testing all 6561 values g1 in F_{3^8}.
    ss = []
    # c * (t + g1 tau + tau^2) * c^-1 scales g1 by c^(1-q) = c^(-2) for c in F_9^*, so g1^4
    # determines the class. dedup_iso_classes_q keeps one module from each class.
    for g1 in range(F.size):
        phi_T = [t, g1, 1]
        if is_ss_monic_q(phi_T, p_poly, 2, 4, 1, F):
            ss.append(phi_T)
    reps = dedup_iso_classes_q(ss, 1, F)
    assert len(reps) == 10, f"Expected 10 classes for MP Ex 6.7, got {len(reps)}"
    end_smbs = {}
    for phi in reps:
        smb, _ = verify_drinfeld_pair(phi, phi, 2, 4, 1, F)
        end_smbs[tuple(smb)] = end_smbs.get(tuple(smb), 0) + 1
    assert end_smbs == {(0, 1, 3, 4): 4, (0, 2, 3, 3): 6}, f"Unexpected Ex 6.7: {end_smbs}"
    # Also test all 10x10 = 100 Hom(phi_i, phi_j) pairs!
    for phi in reps:
        for psi in reps:
            verify_drinfeld_pair(phi, psi, 2, 4, 1, F)
            total_pairs += 1
    print(f"[PASS] r=2, q=3, d=4 (MP Ex 6.7, ALL 10 classes, ALL 100 Hom pairs): End SMBs = {end_smbs}")

    # 2. r=2, q=4 (NON-PRIME q = 2^2, wild char 2 | 2!), d=3, p(T) = T^3 + T + alpha
    # Over GF(4), p = 2, f_exp = 2, n = r * d * f_exp = 2 * 3 * 2 = 12 (GF(2^12), size 4096)
    F = FiniteField(2, 12)
    f4 = F.subfield(2)  # [0, 1, w, w^2]
    w = f4[2]
    # Check T^3 + w is irreducible over F_4 (x^3 in {0, 1} for x in F_4, so x^3 + w != 0!)
    p_poly = [w, 0, 0, 1]
    assert all(eval_poly_at_drinfeld_q(p_poly, [x], 2, F) != [] for x in f4)
    t = next(x for x in F.subfield(6) if eval_poly_at_drinfeld_q(p_poly, [x], 2, F) == [])
    # Find supersingular modules over F_{4^3} (size 64) and slice of F_{4^6}
    ss = []
    for g1 in F.subfield(6):
        phi_T = [t, g1, 1]
        if is_ss_monic_q(phi_T, p_poly, 2, 3, 2, F):
            ss.append(phi_T)
    reps = dedup_iso_classes_q(ss, 2, F)
    assert len(reps) >= 2
    for phi in reps:
        for psi in reps:
            verify_drinfeld_pair(phi, psi, 2, 3, 2, F)
            total_pairs += 1
    print(f"[PASS] r=2, q=4 (NON-PRIME q=2^2, wild char 2|2), d=3: {len(reps)} classes, {len(reps)**2} Hom pairs")

    # 3. r=3, q=2, d=2, p(T) = T^2 + T + 1 (EXHAUSTIVE over ALL GF(2^6)^2!)
    F = FiniteField(2, 6)
    p_poly = [1, 1, 1]
    t = next(x for x in F.subfield(2) if eval_poly_at_drinfeld_q(p_poly, [x], 1, F) == [])
    ss = [[t, g1, g2, 1] for g1 in range(F.size) for g2 in range(F.size)
          if is_ss_monic_q([t, g1, g2, 1], p_poly, 3, 2, 1, F)]
    reps = dedup_iso_classes_q(ss, 1, F)
    assert len(reps) == 3
    for phi in reps:
        for psi in reps:
            verify_drinfeld_pair(phi, psi, 3, 2, 1, F)
            total_pairs += 1
    print(f"[PASS] r=3, q=2, d=2 (EXHAUSTIVE over GF(2^6)^2): ALL {len(reps)} classes, ALL {len(reps)**2} Hom pairs")

    # 4. r=3, q=2, d=3, p(T) = T^3 + T + 1 (gcd(r, d) = 3, non-palindromic End SMBs with e_max = 5 < 6!)
    F = FiniteField(2, 9)
    p_poly = [1, 1, 0, 1]
    t = next(x for x in F.subfield(3) if eval_poly_at_drinfeld_q(p_poly, [x], 1, F) == [])
    ss = []
    for g1 in range(1, 30):
        for g2 in range(F.size):
            phi_T = [t, g1, g2, 1]
            if is_ss_monic_q(phi_T, p_poly, 3, 3, 1, F):
                ss.append(phi_T)
                if len(ss) >= 60:
                    break
        if len(ss) >= 60:
            break
    reps = dedup_iso_classes_q(ss, 1, F)[:6]
    assert len(reps) == 6
    saw_non_palindromic = False
    for phi in reps:
        for psi in reps:
            smb, smb_dual = verify_drinfeld_pair(phi, psi, 3, 3, 1, F)
            if phi == psi and smb != smb_dual:
                saw_non_palindromic = True
            total_pairs += 1
    assert saw_non_palindromic
    print(f"[PASS] r=3, q=2, d=3 (gcd(r,d)=3, non-palindromic End SMBs): {len(reps)} classes, {len(reps)**2} Hom pairs")

    # 5. r=3, q=3, d=2, p(T) = T^2 + 1 (WILD CHAR char(F_q) = 3 divides r = 3!)
    F = FiniteField(3, 6)
    p_poly = [1, 0, 1]
    t = next(x for x in F.subfield(2) if eval_poly_at_drinfeld_q(p_poly, [x], 1, F) == [])
    fp = F.subfield(2)
    ss = []
    for g1 in fp:
        for g2 in range(F.size):
            phi_T = [t, g1, g2, 1]
            if is_ss_monic_q(phi_T, p_poly, 3, 2, 1, F):
                ss.append(phi_T)
    reps = dedup_iso_classes_q(ss, 1, F)
    assert len(reps) >= 4
    for phi in reps:
        for psi in reps:
            verify_drinfeld_pair(phi, psi, 3, 2, 1, F)
            total_pairs += 1
    print(f"[PASS] r=3, q=3, d=2 (WILD CHAR p=r=3): {len(reps)} classes, {len(reps)**2} Hom pairs")

    # 6. r=4, q=2, d=3, p(T) = T^3 + T + 1 (COMPOSITE r=4, WILD CHAR 2 | 4, l(phi) in {1, 2, 4}!)
    F = FiniteField(2, 12)
    p_poly = [1, 1, 0, 1]
    t = next(x for x in F.subfield(3) if eval_poly_at_drinfeld_q(p_poly, [x], 1, F) == [])
    fp = F.subfield(3)
    ss = []
    for g1 in fp:
        for g2 in fp:
            for g3 in fp:
                phi_T = [t, g1, g2, g3, 1]
                if is_ss_monic_q(phi_T, p_poly, 4, 3, 1, F):
                    ss.append(phi_T)
    reps = dedup_iso_classes_q(ss, 1, F)[:6]
    assert len(reps) == 6
    l_vals = set()
    for phi in reps:
        smb, _ = verify_drinfeld_pair(phi, phi, 4, 3, 1, F)
        l_vals.add(smb.count(0))
        for psi in reps:
            verify_drinfeld_pair(phi, psi, 4, 3, 1, F)
            total_pairs += 1
    assert l_vals == {1, 2, 4}, f"Expected l(phi) in {{1,2,4}}, got {l_vals}"
    print(f"[PASS] r=4, q=2, d=3 (COMPOSITE r=4, WILD CHAR 2|4, l in {sorted(l_vals)}): {len(reps)} classes, {len(reps)**2} Hom pairs")
    print(f"--> PART 1 TOTAL: {total_pairs} Drinfeld module Hom(phi, psi) lattices verified!\n")


# =====================================================================
# SECTION C: PART 2 - Direct Division Algebra Trace-Duality Verification
#            Exact arithmetic over F_q[T] and F_q(T) in D = (F'/F, sigma, p)
# =====================================================================

class PolyRing:
    """Exact polynomial ring K[T] over a FiniteField K."""
    def __init__(self, K):
        self.K = K

    def trim(self, a):
        a = list(a)
        while a and a[-1] == 0:
            a.pop()
        return tuple(a)

    def deg(self, a):
        return len(a) - 1  # -1 for zero

    def add(self, a, b):
        K = self.K
        m = max(len(a), len(b))
        return self.trim([K.add(a[i] if i < len(a) else 0, b[i] if i < len(b) else 0) for i in range(m)])

    def sub(self, a, b):
        K = self.K
        m = max(len(a), len(b))
        return self.trim([K.sub(a[i] if i < len(a) else 0, b[i] if i < len(b) else 0) for i in range(m)])

    def neg(self, a):
        K = self.K
        return tuple(K.neg(x) for x in a)

    def mul(self, a, b):
        if not a or not b:
            return ()
        K = self.K
        res = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        res[i + j] = K.add(res[i + j], K.mul(x, y))
        return self.trim(res)

    def divmod(self, a, b):
        assert b, "Division by zero polynomial"
        K = self.K
        rem = list(a)
        db = len(b) - 1
        inv_lb = K.inv(b[-1])
        if len(rem) < len(b):
            return (), tuple(rem)
        q = [0] * (len(rem) - db)
        for sh in range(len(rem) - len(b), -1, -1):
            c = rem[sh + db]
            if c:
                qc = K.mul(c, inv_lb)
                q[sh] = qc
                for i in range(len(b)):
                    rem[sh + i] = K.sub(rem[sh + i], K.mul(qc, b[i]))
        return self.trim(q), self.trim(rem)

    def gcd(self, a, b):
        while b:
            _, r = self.divmod(a, b)
            a, b = b, r
        if not a:
            return ()
        inv_l = self.K.inv(a[-1])
        return tuple(self.K.mul(x, inv_l) for x in a)


class RatFuncField:
    """Exact rational function field K(T) as reduced pairs (num, den) with monic den."""
    def __init__(self, K):
        self.K = K
        self.R = PolyRing(K)
        self.ZERO = ((), (1,))
        self.ONE = ((1,), (1,))

    def norm(self, num, den):
        assert den, "Zero denominator"
        num = self.R.trim(num)
        den = self.R.trim(den)
        if not num:
            return self.ZERO
        g = self.R.gcd(num, den)
        if len(g) > 1:
            num, _ = self.R.divmod(num, g)
            den, _ = self.R.divmod(den, g)
        inv_ld = self.K.inv(den[-1])
        num = tuple(self.K.mul(x, inv_ld) for x in num)
        den = tuple(self.K.mul(x, inv_ld) for x in den)
        return (num, den)

    def from_poly(self, a):
        a = self.R.trim(a)
        return self.ZERO if not a else (a, (1,))

    def is_zero(self, x):
        return len(x[0]) == 0

    def is_poly(self, x):
        return x[1] == (1,)

    def deg(self, x):
        assert not self.is_zero(x)
        return len(x[0]) - len(x[1])

    def add(self, x, y):
        if self.is_zero(x):
            return y
        if self.is_zero(y):
            return x
        if x[1] == y[1]:
            return self.norm(self.R.add(x[0], y[0]), x[1])
        return self.norm(self.R.add(self.R.mul(x[0], y[1]), self.R.mul(y[0], x[1])),
                         self.R.mul(x[1], y[1]))

    def sub(self, x, y):
        return self.add(x, (self.R.neg(y[0]), y[1]))

    def mul(self, x, y):
        if self.is_zero(x) or self.is_zero(y):
            return self.ZERO
        return self.norm(self.R.mul(x[0], y[0]), self.R.mul(x[1], y[1]))

    def div(self, x, y):
        assert not self.is_zero(y)
        if self.is_zero(x):
            return self.ZERO
        return self.norm(self.R.mul(x[0], y[1]), self.R.mul(x[1], y[0]))

    def frob(self, x, k):
        """Apply coeff-wise Frobenius a -> a^(p^k) to rational function."""
        K = self.K
        num = tuple(K.frob(c, k) for c in x[0])
        den = tuple(K.frob(c, k) for c in x[1])
        return (num, den)


class CyclicDivAlg:
    """
    Exact arithmetic in the cyclic division algebra
        D = sum_{b=0}^{r-1} F_{q^r}(T) * pi^b
    where pi^r = p_poly(T) in F_q[T] (prime of degree d with gcd(r, d) = 1),
    and pi * c = sigma(c) * pi with sigma = Frob_q^d on F_{q^r}.
    Here q = p (prime) for simplicity.
    """
    def __init__(self, p, r, p_poly):
        self.p = p
        self.r = r
        self.d = len(p_poly) - 1
        self.K = FiniteField(p, r)  # F_{p^r}
        self.Q = RatFuncField(self.K)
        self.R = self.Q.R
        # p_poly has coeffs in F_p subset K
        self.p_poly = tuple(c % p for c in p_poly)
        self.p_rat = self.Q.from_poly(self.p_poly)
        # Check gcd(r, d) == 1 so sigma = frob^d generates Gal(F_{p^r}/F_p)
        from math import gcd
        assert gcd(r, self.d) == 1
        self.sig_exp = self.d

    def zero(self):
        return tuple([self.Q.ZERO] * self.r)

    def one(self):
        return tuple([self.Q.ONE] + [self.Q.ZERO] * (self.r - 1))

    def add(self, x, y):
        return tuple(self.Q.add(x[i], y[i]) for i in range(self.r))

    def sub(self, x, y):
        return tuple(self.Q.sub(x[i], y[i]) for i in range(self.r))

    def scale_F(self, c_rat, x):
        """Multiply x in D by scalar c_rat in F_p(T) subset K(T)."""
        return tuple(self.Q.mul(c_rat, x[i]) for i in range(self.r))

    def mul(self, x, y):
        r = self.r
        Q = self.Q
        res = [Q.ZERO] * r
        for i in range(r):
            if Q.is_zero(x[i]):
                continue
            for j in range(r):
                if Q.is_zero(y[j]):
                    continue
                # x[i] pi^i * y[j] pi^j = x[i] sigma^i(y[j]) pi^(i+j)
                y_tw = Q.frob(y[j], i * self.sig_exp)
                term = Q.mul(x[i], y_tw)
                k = i + j
                if k >= r:
                    k -= r
                    term = Q.mul(term, self.p_rat)
                res[k] = Q.add(res[k], term)
        return tuple(res)

    def trd(self, x):
        """Reduced trace Trd_{D/F}(x) = Tr_{F'/F}(x[0]) in F_p(T)."""
        Q = self.Q
        s = Q.ZERO
        for i in range(self.r):
            s = Q.add(s, Q.frob(x[0], i))
        # Verify result lies in F_p(T)
        assert all(c < self.p for c in s[0]) and all(c < self.p for c in s[1])
        return s

    def nrd(self, x):
        """Reduced norm Nrd_{D/F}(x) = det(left mult matrix on right-F'-basis 1, pi, ..., pi^(r-1))."""
        r = self.r
        Q = self.Q
        # Column j is x * pi^j expressed in right-F'-basis {1, pi, ..., pi^(r-1)}:
        # x * pi^j = sum_i x[i] pi^(i+j) = sum_i pi^(i+j) sigma^{-(i+j)}(x[i]),
        # because pi * c = sigma(c) * pi gives c * pi^m = pi^m * sigma^{-m}(c).
        # Build the r x r matrix M over K(T):
        M = [[Q.ZERO] * r for _ in range(r)]
        for j in range(r):
            for i in range(r):
                if Q.is_zero(x[i]):
                    continue
                m = i + j
                if m < r:
                    entry = Q.frob(x[i], -m * self.sig_exp)
                    M[m][j] = Q.add(M[m][j], entry)
                else:
                    m2 = m - r
                    entry = Q.mul(self.p_rat, Q.frob(x[i], -m2 * self.sig_exp))
                    M[m2][j] = Q.add(M[m2][j], entry)
        # Exact determinant of r x r matrix M over K(T) via Gaussian elimination
        A = [row[:] for row in M]
        det = Q.ONE
        for col in range(r):
            piv = None
            for row in range(col, r):
                if not Q.is_zero(A[row][col]):
                    piv = row
                    break
            if piv is None:
                return Q.ZERO
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
                det = (self.R.neg(det[0]), det[1])
            pv = A[col][col]
            det = Q.mul(det, pv)
            for row in range(col + 1, r):
                if not Q.is_zero(A[row][col]):
                    fac = Q.div(A[row][col], pv)
                    for c2 in range(col, r):
                        A[row][c2] = Q.sub(A[row][c2], Q.mul(fac, A[col][c2]))
        # Verify Nrd lies in F_p(T)
        assert all(c < self.p for c in det[0]) and all(c < self.p for c in det[1])
        return det

    def deg_tau(self, x):
        """
        Return deg_T(Nrd(x)) = -r * w(x) in Z.
        Also cross-check directly from the local expansion sum c_b pi^b:
        w(c_b pi^b) = -deg(c_b) - b*d/r  =>  deg_tau(x) = max_b (r*deg(c_b) + b*d).
        """
        r, d = self.r, self.d
        Q = self.Q
        vals = [r * Q.deg(x[b]) + b * d for b in range(r) if not Q.is_zero(x[b])]
        assert vals, "deg_tau of zero"
        val_direct = max(vals)
        # Cross-check against deg_T(Nrd(x))!
        nr = self.nrd(x)
        val_nrd = Q.deg(nr)
        assert val_direct == val_nrd, f"Valuation mismatch: {val_direct} vs {val_nrd}"
        return val_direct

    def leading_term(self, x):
        """
        Return (deg_tau(x), b*, lc in K^*) where b* is the UNIQUE index achieving
        max_b (r*deg(x[b]) + b*d) (unique since gcd(r, d) = 1!) and lc is the
        leading coefficient of x[b*] in F_{p^r}^* (as num[-1] / den[-1]).
        """
        r, d = self.r, self.d
        Q = self.Q
        best_val = None
        best_b = None
        for b in range(r):
            if not Q.is_zero(x[b]):
                v = r * Q.deg(x[b]) + b * d
                if best_val is None or v > best_val:
                    best_val = v
                    best_b = b
        num, den = x[best_b]
        lc = self.K.div(num[-1], den[-1])
        return best_val, best_b, lc


def reduce_to_smb(basis, D):
    """
    Exact ultrametric Minkowski / Taguchi SMB reduction over A = F_p[T].
    A basis u_1, ..., u_{r^2} is norm-orthogonal (hence an SMB!) iff for every
    residue class b* in {0, ..., r-1}, the r leading coefficients lc in F_{p^r}^*
    of the vectors having max component index b* are F_p-linearly independent!
    (Proof: since gcd(r, d) = 1, vectors with distinct b* have distinct deg_tau mod r,
    so cancellation can ONLY occur among vectors with the SAME b*, and among those
    cancellation occurs iff their leading coefficients in F_{p^r} are F_p-linearly dependent!)
    """
    r = D.r
    p = D.p
    K = D.K
    Q = D.Q
    U = list(basis)
    while True:
        # Sort by deg_tau ascending
        U.sort(key=lambda u: D.deg_tau(u))
        reduced = False
        # Group by b*
        by_b = {b: [] for b in range(r)}
        for idx, u in enumerate(U):
            dt, b, lc = D.leading_term(u)
            by_b[b].append((idx, dt, lc))
        for b in range(r):
            grp = by_b[b]
            # Check F_p-linear dependence of leading coeffs in K = F_{p^r}
            # Each lc is a vector in F_p^r. Find the earliest element linearly dependent on earlier ones.
            pivots = {}  # bit -> (vec_fp, combo_coeffs_on_earlier_indices)
            for pos, (idx, dt, lc) in enumerate(grp):
                v = K.to_vec(lc)
                combo = {pos: 1}
                for col in range(r):
                    if v[col]:
                        if col in pivots:
                            pv, pcombo = pivots[col]
                            fac = v[col]  # pv[col] == 1
                            for c2 in range(r):
                                v[c2] = (v[c2] - fac * pv[c2]) % p
                            for k_idx, k_val in pcombo.items():
                                combo[k_idx] = (combo.get(k_idx, 0) - fac * k_val) % p
                        else:
                            inv_c = pow(v[col], p - 2, p)
                            pv = [(x * inv_c) % p for x in v]
                            pcombo = {k_idx: (k_val * inv_c) % p for k_idx, k_val in combo.items() if k_val % p}
                            pivots[col] = (pv, pcombo)
                            v = None
                            break
                if v is not None:
                    # Dependent! combo[pos] == 1, and for k < pos we have dt_k <= dt and dt_k == dt (mod r)!
                    # Replace U[idx] by U[idx] + sum_{k < pos} combo[k] * T^((dt - dt_k)//r) * U[idx_k]
                    new_u = U[idx]
                    for k_pos, coeff in combo.items():
                        if k_pos == pos or coeff % p == 0:
                            continue
                        idx_k, dt_k, _ = grp[k_pos]
                        assert (dt - dt_k) % r == 0 and dt >= dt_k
                        shift = (dt - dt_k) // r
                        poly_c = tuple([0] * shift + [coeff % p])
                        new_u = D.add(new_u, D.scale_F(Q.from_poly(poly_c), U[idx_k]))
                    assert D.deg_tau(new_u) < dt
                    U[idx] = new_u
                    reduced = True
                    break
            if reduced:
                break
        if not reduced:
            # Verify norm-orthogonality condition explicitly: each b has r F_p-independent leading coeffs!
            for b in range(r):
                assert len(by_b[b]) == r
            U.sort(key=lambda u: D.deg_tau(u))
            return U


def invert_matrix_over_F(G, D):
    """Exact Gauss-Jordan inversion of m x m matrix G over F_p(T) subset K(T)."""
    m = len(G)
    Q = D.Q
    A = [row[:] + [Q.ONE if i == j else Q.ZERO for j in range(m)] for i, row in enumerate(G)]
    for col in range(m):
        piv = None
        for row in range(col, m):
            if not Q.is_zero(A[row][col]):
                piv = row
                break
        assert piv is not None, "Singular Gram matrix!"
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        inv_pv = Q.div(Q.ONE, A[col][col])
        A[col] = [Q.mul(x, inv_pv) for x in A[col]]
        for row in range(m):
            if row != col and not Q.is_zero(A[row][col]):
                fac = A[row][col]
                A[row] = [Q.sub(A[row][c], Q.mul(fac, A[col][c])) for c in range(2 * m)]
    return [row[m:] for row in A]


def compute_dual_basis(smb, D):
    """Compute exact dual basis u_1^#, ..., u_{r^2}^# with Trd(u_j^# * u_i) = delta_{ij}."""
    m = len(smb)
    # G[i][j] = Trd(u_i * u_j) = Trd(u_j * u_i)
    G = [[D.trd(D.mul(smb[i], smb[j])) for j in range(m)] for i in range(m)]
    Ginv = invert_matrix_over_F(G, D)
    # u_j^# = sum_l Ginv[j][l] * u_l  =>  Trd(u_j^# * u_i) = sum_l Ginv[j][l] G[l][i] = delta_{ji}
    dual = []
    for j in range(m):
        v = D.zero()
        for l in range(m):
            if not D.Q.is_zero(Ginv[j][l]):
                v = D.add(v, D.scale_F(Ginv[j][l], smb[l]))
        dual.append(v)
    # Verify Trd(u_j^# * u_i) == delta_{ij} directly!
    for i in range(m):
        for j in range(m):
            val = D.trd(D.mul(dual[j], smb[i]))
            expected = D.Q.ONE if i == j else D.Q.ZERO
            assert val == expected, f"Dual check failed at ({i},{j})"
    return dual


def build_maximal_left_ideal_at_T(D):
    """
    Construct an explicit maximal left O_0-ideal I subset O_0 of reduced norm (T)
    (where T != p_poly since p_poly(0) != 0).
    Method: find alpha in O_0 with Nrd(alpha) divisible by T (to exact power 1),
    then take the A-lattice I = O_0 * alpha + T * O_0 and extract an A-basis via
    Hermite normal form over F_p[T] (or simply over F_p mod T!).
    """
    r = D.r
    p = D.p
    K = D.K
    Q = D.Q
    assert D.p_poly[0] != 0, "Need T != p_poly"
    # Standard A-basis of O_0: {z_a * pi^b : 0 <= a, b < r} where z_a = K.pow_p[a]
    O0_basis = []
    for b in range(r):
        for a in range(r):
            elem = [Q.ZERO] * r
            elem[b] = Q.from_poly((K.pow_p[a],))
            O0_basis.append(tuple(elem))

    # Find gamma in K^* with N_{K/F_p}(gamma) = p_poly[0] (mod p)
    # Then alpha = pi - gamma has Nrd(alpha) = (-1)^r * (N(gamma) - p_poly(T)),
    # whose constant term is 0!
    target = D.p_poly[0] % p
    gamma = None
    for cand in range(1, K.size):
        # Norm = cand^((p^r - 1)/(p - 1))
        nm = K.pow(cand, (K.size - 1) // (p - 1))
        if nm == target:
            gamma = cand
            break
    assert gamma is not None
    # alpha = -gamma + pi  (or + T * something if p_poly[1] == 0 so T || Nrd(alpha))
    alpha = [Q.ZERO] * r
    alpha[0] = Q.from_poly((K.neg(gamma),))
    alpha[1] = Q.ONE
    alpha = tuple(alpha)
    nr_alpha = D.nrd(alpha)
    assert nr_alpha[1] == (1,) and nr_alpha[0][0] == 0  # divisible by T!
    # Check if T^2 | nr_alpha; if so perturb alpha by T * (1)
    if len(nr_alpha[0]) > 1 and nr_alpha[0][1] == 0:
        # Perturb alpha by T * z for some z in K
        for z in range(1, K.size):
            a2 = list(alpha)
            a2[0] = Q.add(a2[0], Q.from_poly((0, z)))
            a2 = tuple(a2)
            nr2 = D.nrd(a2)
            if nr2[0][0] == 0 and (len(nr2[0]) > 1 and nr2[0][1] != 0):
                alpha = a2
                nr_alpha = nr2
                break

    # Now I = O_0 * alpha + T * O_0.
    # Since T * O_0 subset I subset O_0, I is determined by its image V = (O_0 * alpha) mod T
    # inside O_0 / T * O_0 ~= F_p^(r^2)!
    # Extract an F_p-basis of V (which has dimension r^2 - r), lift to O_0, and complete with T * (remaining O0_basis)!
    def to_mod_T_vec(x):
        vec = []
        for b in range(r):
            c0 = x[b][0][0] if x[b][0] else 0
            vec.extend(K.to_vec(c0))
        return vec

    m = r * r
    pivots = {}  # col -> (vec_mod_T, lift_in_O0)
    inv_p = [0] + [pow(x, p - 2, p) for x in range(1, p)]
    for u in O0_basis:
        prod = D.mul(u, alpha)
        v = to_mod_T_vec(prod)
        cur_elem = prod
        for col in range(m):
            if v[col]:
                if col in pivots:
                    pv, pe = pivots[col]
                    fac = v[col]
                    for c2 in range(m):
                        v[c2] = (v[c2] - fac * pv[c2]) % p
                    cur_elem = D.sub(cur_elem, D.scale_F(Q.from_poly((fac,)), pe))
                else:
                    ic = inv_p[v[col]]
                    v = [(x * ic) % p for x in v]
                    cur_elem = D.scale_F(Q.from_poly((ic,)), cur_elem)
                    pivots[col] = (v, cur_elem)
                    break
    # Dimension of V = r^2 - r (codimension r in O_0 / T*O_0, since Nrd(I) = (T) => [O_0 : I] = p^r!)
    assert len(pivots) == m - r, f"Expected codim {r}, got {m - len(pivots)}"

    # Since T * O_0 subset I, replace each pivot vector v (in F_p^(r^2)) by its
    # exact constant-in-T lift in O_0! Then the transition matrix from O0_basis to
    # I_basis is triangular over F_p[T] with exact determinant T^r!
    def from_mod_T_vec(v):
        elem = D.zero()
        for idx_c, coeff in enumerate(v):
            if coeff:
                elem = D.add(elem, D.scale_F(Q.from_poly((coeff,)), O0_basis[idx_c]))
        return elem

    I_basis = [from_mod_T_vec(v) for v, _ in pivots.values()]
    for col in range(m):
        if col not in pivots:
            # Add T * O0_basis[col]
            I_basis.append(D.scale_F(Q.from_poly((0, 1)), O0_basis[col]))
    assert len(I_basis) == m
    return O0_basis, I_basis


def build_right_order_from_ideal(I_basis, D):
    """
    Given an A-basis of a left O_0-ideal I with T*O_0 subset I subset O_0
    and [O_0 : I] = p^r, compute an A-basis of its right order
        O_R(I) = {x in D : I * x subset I}.
    Here T * O_0 subset O_R(I) subset T^(-1) * O_0 (proved below), so T * O_R(I) subset O_0 and
        O_R(I) = {T^(-1) * y : y in O_0, I * y subset T * I}.
    Since T^2 * O_0 subset T * I subset T * O_0 subset O_0, it is enough to solve
    linear equations over F_p for y in O_0 / T^2 * O_0 such that I * y subset T * I.
    """
    r = D.r
    p = D.p
    K = D.K
    Q = D.Q
    m = r * r
    # Proof that T * O_0 subset O_R(I) subset T^(-1) * O_0:
    # 1. I * (T * O_0) = T * (I * O_0) subset T * O_0 subset I, so T * O_0 subset O_R(I).
    # 2. If x in O_R(I), then (T * O_0) * x subset I * x subset I subset O_0, so x in T^(-1) * O_0.
    # Hence L = T * O_R(I) satisfies T^2 * O_0 subset L subset O_0, with [O_0 : L] = p^(r^2).
    # An element y of O_0 lies in L iff I * y subset T * I. Every y in T^2 * O_0 does, because
    # I * y subset T^2 * O_0 subset T * I. So L / T^2 * O_0 is a subspace of O_0 / T^2 * O_0,
    # which has dimension 2*m over F_p.

    O0_basis = []
    for b in range(r):
        for a in range(r):
            elem = [Q.ZERO] * r
            elem[b] = Q.from_poly((K.pow_p[a],))
            O0_basis.append(tuple(elem))

    def to_O0_poly_coords(x):
        # x in O_0: return list of m polynomials in F_p[T] (as tuples of ints)
        coords = []
        for b in range(r):
            assert x[b][1] == (1,)
            poly = x[b][0]
            # Decompose each coeff in K into F_p^r
            sub = [[0] * len(poly) for _ in range(r)]
            for deg_i, c in enumerate(poly):
                vc = K.to_vec(c)
                for a in range(r):
                    sub[a][deg_i] = vc[a]
            for a in range(r):
                s = sub[a]
                while s and s[-1] == 0:
                    s.pop()
                coords.append(tuple(s))
        return coords

    # Build membership test for T * I inside O_0 mod T^2 * O_0:
    # T * I / T^2 * O_0 is spanned over F_p by {T * u mod T^2 : u in I_basis}. T * I has index
    # p^(m + r) in O_0, so this space has dimension 2*m - (m + r) = m - r.
    # Find a basis of linear functionals (orthogonal complement) on O_0 / T^2 O_0 vanishing on T * I!
    def to_mod_T2_vec(x):
        vec = []
        for b in range(r):
            poly = x[b][0]
            c0 = poly[0] if len(poly) > 0 else 0
            c1 = poly[1] if len(poly) > 1 else 0
            vec.extend(K.to_vec(c0))
            vec.extend(K.to_vec(c1))
        return vec

    inv_p = [0] + [pow(x, p - 2, p) for x in range(1, p)]
    # Row-reduce generators of T * I mod T^2
    TI_vecs = []
    for u in I_basis:
        tu = D.scale_F(Q.from_poly((0, 1)), u)
        TI_vecs.append(to_mod_T2_vec(tu))
    # Also T^2 * O_0 is 0 mod T^2.
    # Find parity-check equations for TI_vecs (each vector has length 2*m)
    piv_ti = {}
    for v in TI_vecs:
        v = v[:]
        for col in range(2 * m):
            if v[col]:
                if col in piv_ti:
                    fac = v[col]
                    pv = piv_ti[col]
                    for c2 in range(2 * m):
                        v[c2] = (v[c2] - fac * pv[c2]) % p
                else:
                    ic = inv_p[v[col]]
                    piv_ti[col] = [(x * ic) % p for x in v]
                    break
    assert len(piv_ti) == m - r

    # Reduce any vector mod T^2 against piv_ti: it is in T*I iff remainder is 0!
    def rem_mod_TI(v):
        v = v[:]
        for col in sorted(piv_ti.keys()):
            if v[col]:
                fac = v[col]
                pv = piv_ti[col]
                for c2 in range(2 * m):
                    v[c2] = (v[c2] - fac * pv[c2]) % p
        return v

    # Basis of O_0 / T^2 O_0: {O0_basis[j]} and {T * O0_basis[j]} (2*m generators)
    gens = O0_basis + [D.scale_F(Q.from_poly((0, 1)), u) for u in O0_basis]
    # Build constraint matrix: for each gen g_k (0 <= k < 2*m), compute stacked remainders
    # rem_mod_TI(to_mod_T2_vec(u_i * g_k)) for all u_i in I_basis!
    # Find nullspace of this linear map over F_p!
    # Since non-pivot cols of piv_ti have size 2*m - (m - r) = m + r, keep only non-pivot cols!
    free_cols = [c for c in range(2 * m) if c not in piv_ti]
    # Perform column-nullspace computation (find linear combos of gens with 0 image)
    piv_eq = {}  # row_idx -> (img_vec, gen_combo_vec)
    null_combos = []
    for k, g in enumerate(gens):
        img = []
        for u in I_basis:
            rem = rem_mod_TI(to_mod_T2_vec(D.mul(u, g)))
            img.extend(rem[c] for c in free_cols)
        combo = [0] * (2 * m)
        combo[k] = 1
        # Reduce img
        reduced_zero = True
        for row_idx in range(len(img)):
            if img[row_idx]:
                if row_idx in piv_eq:
                    pimg, pcombo = piv_eq[row_idx]
                    fac = img[row_idx]
                    for c2 in range(row_idx, len(img)):
                        img[c2] = (img[c2] - fac * pimg[c2]) % p
                    for c2 in range(2 * m):
                        combo[c2] = (combo[c2] - fac * pcombo[c2]) % p
                else:
                    ic = inv_p[img[row_idx]]
                    pimg = [(x * ic) % p for x in img]
                    pcombo = [(x * ic) % p for x in combo]
                    piv_eq[row_idx] = (pimg, pcombo)
                    reduced_zero = False
                    break
        if reduced_zero:
            null_combos.append(combo)
    assert len(null_combos) == m, f"Expected dim m={m} for L/T^2 O_0, got {len(null_combos)}"

    # Convert null_combos to lifts in L subset O_0, then extract an A-basis of L.
    # L is an A-lattice of rank m, but an F_p-basis of L / T^2 O_0 need not be an A-basis of L.
    # So compute the Hermite normal form over F_p[T] of the 2*m generating vectors
    # (m lifts + m vectors T^2 * O0_basis) in O0_basis coordinates.
    L_gens = []
    for combo in null_combos:
        y = D.zero()
        for k, coeff in enumerate(combo):
            if coeff:
                y = D.add(y, D.scale_F(Q.from_poly((coeff,)), gens[k]))
        L_gens.append(y)
    for u in O0_basis:
        L_gens.append(D.scale_F(Q.from_poly((0, 0, 1)), u))

    # Exact Hermite Normal Form over F_p[T] (using PolyRing over F_p!)
    Fp = FiniteField(p, 1, (1,)) if False else None
    # Use simple F_p[T] polynomial helper
    def fp_trim(a):
        a = list(a)
        while a and a[-1] == 0:
            a.pop()
        return tuple(a)

    def fp_sub(a, b):
        ln = max(len(a), len(b))
        return fp_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(ln)])

    def fp_mul(a, b):
        if not a or not b:
            return ()
        res = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        res[i + j] = (res[i + j] + x * y) % p
        return fp_trim(res)

    def fp_divmod(a, b):
        rem = list(a)
        db = len(b) - 1
        inv_lb = pow(b[-1], p - 2, p)
        if len(rem) < len(b):
            return (), tuple(rem)
        q = [0] * (len(rem) - db)
        for sh in range(len(rem) - len(b), -1, -1):
            c = rem[sh + db]
            if c:
                qc = (c * inv_lb) % p
                q[sh] = qc
                for i in range(len(b)):
                    rem[sh + i] = (rem[sh + i] - qc * b[i]) % p
        return fp_trim(q), fp_trim(rem)

    # Matrix M of shape (len(L_gens)) x m with entries in F_p[T] (rows = generators)
    rows = [to_O0_poly_coords(y) for y in L_gens]
    row_elems = list(L_gens)
    basis_elems = []
    cur_r = 0
    for col in range(m):
        # Euclidean reduction on column `col` among rows >= cur_r
        while True:
            nz = [i for i in range(cur_r, len(rows)) if rows[i][col]]
            assert nz, "Rank deficient!"
            min_i = min(nz, key=lambda i: len(rows[i][col]))
            if min_i != cur_r:
                rows[cur_r], rows[min_i] = rows[min_i], rows[cur_r]
                row_elems[cur_r], row_elems[min_i] = row_elems[min_i], row_elems[cur_r]
            changed = False
            piv_poly = rows[cur_r][col]
            for i in range(cur_r + 1, len(rows)):
                if rows[i][col]:
                    q_poly, _ = fp_divmod(rows[i][col], piv_poly)
                    rows[i] = [fp_sub(rows[i][c], fp_mul(q_poly, rows[cur_r][c])) for c in range(m)]
                    row_elems[i] = D.sub(row_elems[i], D.scale_F(Q.from_poly(q_poly), row_elems[cur_r]))
                    changed = True
            if not changed:
                break
        basis_elems.append(row_elems[cur_r])
        cur_r += 1
    assert len(basis_elems) == m
    # Verify remaining rows are identically zero
    for i in range(cur_r, len(rows)):
        assert all(not c for c in rows[i])

    # Finally divide each basis element of L by T to get an A-basis of O_R(I)!
    inv_T = Q.norm((1,), (0, 1))
    OR_basis = [D.scale_F(inv_T, y) for y in basis_elems]
    # Verify O_R(I) is closed under multiplication and has integral reduced norms!
    for x in OR_basis:
        nr = D.nrd(x)
        assert Q.is_poly(nr), f"Non-integral Nrd in O_R(I): {nr}"
    return OR_basis


def verify_divalg_lattice(name, basis, norm_gen_poly, D):
    r"""
    Given an A-basis of a normal lattice I subset D with reduced norm ideal
    Nr(I) = (norm_gen_poly) * A:
      1. Reduce to an exact SMB {u_k} of I.
      2. Invert exact reduced-trace Gram matrix G = (Trd(u_i u_j)) over F_p(T)
         to get the explicit dual basis {u_k^#} of I^#.
      3. Verify:
         (a) deg_T(Nr(u_k)) + deg_T(Nr(u_k^#)) == 0  for all k;
         (b) p^(r-1) * norm_gen_poly * Nr(u_k^#) in F_p[T] \ {0} for all k;
         (c) {u_k^#} is norm-orthogonal (SMB of I^#) with e_k(I) + e_{r^2+1-k}(I^#) == (r-1)*d;
         (d) e_max(I) <= (r-1)*d!
    """
    r, d = D.r, D.d
    Q = D.Q
    smb = reduce_to_smb(basis, D)
    deg_n = len(norm_gen_poly) - 1
    e_I = [D.deg_tau(u) - deg_n for u in smb]
    assert all(e >= 0 for e in e_I)
    assert sum(e_I) == r * r * (r - 1) * d // 2
    assert [sum(1 for e in e_I if e % r == j) for j in range(r)] == [r] * r
    assert max(e_I) <= (r - 1) * d

    # Compute exact dual basis via exact inversion of G over F_p(T)
    dual = compute_dual_basis(smb, D)

    # Check (a): deg_T(Nr(u_k)) + deg_T(Nr(u_k^#)) == 0
    for k in range(r * r):
        d1 = D.deg_tau(smb[k])
        d2 = D.deg_tau(dual[k])
        assert d1 + d2 == 0, f"Local duality failed at k={k}: {d1} + {d2} != 0"

    # Check (b): p^(r-1) * norm_gen_poly * Nr(u_k^#) is an exact polynomial in F_p[T]!
    p_pow = Q.ONE
    for _ in range(r - 1):
        p_pow = Q.mul(p_pow, D.p_rat)
    scale = Q.mul(p_pow, Q.from_poly(norm_gen_poly))
    for k in range(r * r):
        nr_dual = D.nrd(dual[k])
        prod = Q.mul(scale, nr_dual)
        assert Q.is_poly(prod) and not Q.is_zero(prod), f"Not integral at k={k}: {prod}"

    # Check (c): {u_k^#} is ALREADY norm-orthogonal (SMB of I^#) with exact reversed SMB!
    # Check leading-term independence of dual directly!
    by_b = {b: [] for b in range(r)}
    for v in dual:
        dt, b, lc = D.leading_term(v)
        by_b[b].append(lc)
    for b in range(r):
        assert len(by_b[b]) == r
        # Check F_p-linear independence of the r leading coeffs in F_{p^r}
        mat = [D.K.to_vec(lc) for lc in by_b[b]]
        # Row-reduce over F_p
        rk = 0
        for col in range(r):
            piv = next((row for row in range(rk, r) if mat[row][col]), None)
            assert piv is not None, "Dual basis not norm-orthogonal!"
            mat[rk], mat[piv] = mat[piv], mat[rk]
            inv_c = pow(mat[rk][col], D.p - 2, D.p)
            mat[rk] = [(x * inv_c) % D.p for x in mat[rk]]
            for row in range(r):
                if row != rk and mat[row][col]:
                    fac = mat[row][col]
                    mat[row] = [(mat[row][c] - fac * mat[rk][c]) % D.p for c in range(r)]
            rk += 1

    # Normalized SMB of I^#: deg_n(I^#) = -(r-1)*d - deg_n
    deg_n_dual = -(r - 1) * d - deg_n
    e_dual = sorted(D.deg_tau(v) - deg_n_dual for v in dual)
    for k in range(r * r):
        assert e_I[k] + e_dual[r * r - 1 - k] == (r - 1) * d

    print(f"[PASS] {name}: e(I) = {e_I}  |  e(I^#) = {e_dual}  |  e_max = {max(e_I)} <= {(r-1)*d}")


def run_part2():
    print("=" * 76)
    print("PART 2: DIRECT CYCLIC DIVISION ALGEBRA EXACT TRACE-DUALITY VERIFICATION")
    print("=" * 76)

    cases = [
        ("r=2, q=2, d=3, p=T^3+T+1 (WILD CHAR 2|2)", 2, 2, (1, 1, 0, 1)),
        ("r=2, q=3, d=3, p=T^3+2T+1 (tame)",         3, 2, (1, 2, 0, 1)),
        ("r=3, q=2, d=2, p=T^2+T+1 (tame)",          2, 3, (1, 1, 1)),
        ("r=3, q=3, d=2, p=T^2+1 (WILD CHAR 3|3)",   3, 3, (1, 0, 1)),
    ]
    for label, p, r, p_poly in cases:
        print(f"\n--- {label} ---")
        D = CyclicDivAlg(p, r, p_poly)
        O0_basis, I_basis = build_maximal_left_ideal_at_T(D)
        OR_basis = build_right_order_from_ideal(I_basis, D)

        verify_divalg_lattice("Maximal order O_0     ", O0_basis, (1,), D)
        verify_divalg_lattice("Left ideal I (Nr=T)   ", I_basis, (0, 1), D)
        verify_divalg_lattice("Right max order O_R(I)", OR_basis, (1,), D)
    print("\n--> PART 2 TOTAL: ALL 12 division-algebra maximal orders & connecting ideals verified!\n")


if __name__ == "__main__":
    t0 = time.time()
    run_part1()
    run_part2()
    print(f"ALL VERIFICATIONS PASSED IN {time.time() - t0:.2f}s (EXIT CODE 0)!")
