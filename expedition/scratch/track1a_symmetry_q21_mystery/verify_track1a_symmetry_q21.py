"""Certified exact Z/Q verifier: Track 1A symmetry and Q21 mysteries.

Standard library only. Integer and Fraction arithmetic only.
No floats. No bare asserts; every check goes through require().

Definitions (c = -4), as in the two certified primary inputs:
  V(N, m, s) = sum_k C(N,k) (-4)^(N-k) C(2k,k) C(mN+sk, sk),
  with C(-L, t) read as (-1)^t C(L-1, t) for negative upper argument.
  Delta_1(s,p,m) = V(p,m,s) - V(1,m,s);  P_{s,p}(m) = (Delta_1/p) mod p.
  W(s,p) = sum_{k=1}^{floor(p/2)} floor(sk/p) * (-C(2k,k)/(k 4^k)).
  a_k(s,p) = floor(s k / p),  w_k = C(2k,k) / (k 4^(k-1)) in Q.

Mystery 1 law (verified on s=3..20, primes 5<=p<=73):
  P_{s,p}(m) = sum_{k=1}^{(p-1)/2} w_k * (C(m+a_k, a_k) - 1)   in F_p,
  hence, when max a_k < p, with unsigned Stirling numbers of the
  first kind |s(.,.)|:
  c_j(s,p) = sum_k w_k * |s(a_k+1, j+1)| / a_k!   (mod p),  c_0 = 0.
  P_{s,p} depends on s only through the carry list (a_k)_k; in
  particular consecutive s,s+1 give identical formal polynomials
  iff their carry lists coincide, and the reflection s -> p-s acts
  by a_k -> k-1-a_k (p not dividing s). No affine reflection of
  P_s(m) itself holds (tested forms counted in the certificate).

Mystery 2 law (verified on named cases and a small sweep):
  With L the backward shift in r, D_r = V(n p^r)-V(n p^(r-1)),
  Q1 = 1 - a p L + p^3 L^2, Q2 = 1 - a p^2 L + p^5 L^2 (a = a_p(E_s)),
  A = Q1 D, B_r = A_r - a p^2 A_{r-1}, Q21 = Q2 Q1 D = B + p^5 L^2 A.
  Stage 1: the monomials of A_r pair at equal valuation
  (D_r with a p D_{r-1} if a != 0; D_r with p^3 D_{r-2} if a = 0)
  and cancel to v(A_r) = 2r-1 (a != 0) resp. floor(5r/2)-2 (a = 0).
  Stage 2: v(B_r) = v(p^5 A_{r-2}) (2r resp. floor(5r/2)-2) and the
  leading units cancel, giving v((Q21)_r) >= 3r-4, sharp. This
  holds although the single-step defect v(D_r)-r is 0 at (3,5,1,1,1)
  (resp. < 2r throughout the family), because the cancellation is
  two-step in r at both stages. For s=5 with the E3 trace the bound
  fails, showing the matched trace a_p(E_s), s in {3,4}, is essential.
"""
import hashlib
import json
from fractions import Fraction
from math import comb, factorial, isqrt
from pathlib import Path

CHECKS = [0]
FAILURES = [0]


def require(ok, evidence):
    CHECKS[0] += 1
    if not ok:
        FAILURES[0] += 1
        raise ValueError("FAILED: " + str(evidence))


def vp_int(x, p):
    if x == 0:
        return 999
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def vp_fraction(x, p):
    if x == 0:
        return 999
    num = x.numerator
    den = x.denominator
    c = 0
    while num % p == 0:
        num //= p
        c += 1
    while den % p == 0:
        den //= p
        c -= 1
    return c


def vp_residue(x, p, cap):
    if x % (p ** cap) == 0:
        return cap
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def eval_exact_int(N, m, s):
    M = m * N
    total = 0
    for k in range(N + 1):
        t = s * k
        if M >= 0:
            bn = comb(M + t, t)
        else:
            L = -M
            if t > L - 1:
                bn = 0
            else:
                bn = (-1 if (t & 1) else 1) * comb(L - 1, t)
        total += comb(N, k) * ((-4) ** (N - k)) * comb(2 * k, k) * bn
    return total


def eval_mod(N, m, s, p, E):
    q = p ** E
    M = m * N
    inv_m4 = pow(-4, -1, q)
    ppow = [p ** i for i in range(E)]
    if M >= 0:
        kmax = N
    else:
        kmax = min(N, (-M - 1) // s)
    total = pow(-4, N, q)
    e = 0
    U = total % q
    B = 512
    k = 0
    while k < kmax:
        kend = min(k + B, kmax)
        alist = []
        denlist = []
        exps = []
        A = 1
        ee = e
        for kk in range(k, kend):
            num = 1
            d = 0
            f = N - kk
            while f % p == 0:
                f //= p
                d += 1
            num = f
            f = 2 * (2 * kk + 1)
            while f % p == 0:
                f //= p
                d += 1
            num = num * f % q
            base = M + s * kk
            for i in range(1, s + 1):
                f = base + i
                while f % p == 0:
                    f //= p
                    d += 1
                num = num * f % q
            f = kk + 1
            vd = 0
            while f % p == 0:
                f //= p
                vd += 1
            d -= 2 * vd
            den = f * f % q
            for i in range(1, s + 1):
                f = s * kk + i
                while f % p == 0:
                    f //= p
                    d -= 1
                den = den * f % q
            A = A * num % q
            ee += d
            alist.append(A)
            denlist.append(den)
            exps.append(ee)
        dd = 1
        for den in denlist:
            dd = dd * den % q
        inv_dd = pow(dd, -1, q)
        suffix = 1
        pow_inv = pow(inv_m4, len(alist), q)
        UA = U * inv_dd % q
        for j in range(len(alist) - 1, -1, -1):
            if exps[j] < E:
                total = (total + UA * alist[j] % q * pow_inv % q * suffix % q * ppow[exps[j]]) % q
            suffix = suffix * denlist[j] % q
            pow_inv = pow_inv * (-4) % q
        U = U * alist[-1] % q * pow(inv_m4, len(alist), q) % q * inv_dd % q
        e = exps[-1]
        k = kend
    return total


def a_p(p, s):
    if s == 4:
        const, lin = 0, -1
    else:
        const, lin = 1, 0
    pts = 0
    for x in range(p):
        val = (x * x * x + lin * x + const) % p
        if val == 0:
            pts += 1
        elif pow(val, (p - 1) // 2, p) == 1:
            pts += 2
    return p - pts


def primes_upto(hi):
    out = []
    for n in range(5, hi + 1):
        if all(n % d != 0 for d in range(2, isqrt(n) + 1)):
            out.append(n)
    return out


def W_fraction(s, p):
    w = Fraction(0)
    for k in range(1, p // 2 + 1):
        c = (s * k) // p
        if c:
            w += c * Fraction(-comb(2 * k, k), k * 4 ** k)
    return w


def p_value_exact(s, p, m):
    d = eval_exact_int(p, m, s) - eval_exact_int(1, m, s)
    require(d % p == 0, ("Delta1_not_divisible_by_p_exact", s, p, m))
    return (d // p) % p


def p_value_mod(s, p, m):
    q = p * p
    vp_ = eval_mod(p, m, s, p, 2)
    v1 = eval_mod(1, m, s, p, 2)
    d = (vp_ - v1) % q
    require(d % p == 0, ("Delta1_not_divisible_by_p_mod", s, p, m))
    return (d // p) % p


def interp_coeffs(xs, ys, p):
    n = len(xs)
    A = [[pow(xs[i] % p, j, p) for j in range(n)] + [ys[i] % p] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] % p:
                piv = r
                break
        require(piv is not None, ("singular_interpolation", xs, p))
        A[col], A[piv] = A[piv], A[col]
        inv = pow(A[col][col], -1, p)
        A[col] = [(v * inv) % p for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] % p:
                f = A[r][col]
                A[r] = [(aa - f * bb) % p for aa, bb in zip(A[r], A[col])]
    return [A[i][n] % p for i in range(n)]


def polyval(coeffs, x, p):
    total = 0
    for j, c in enumerate(coeffs):
        total = (total + c * pow(x % p, j, p)) % p
    return total


def trimmed(coeffs):
    out = list(coeffs)
    while out and out[-1] == 0:
        out.pop()
    return out


def stirling1_unsigned_table(nmax):
    # stirling[n][k] = unsigned Stirling number of the first kind |s(n,k)|.
    stirling = [[0] * (nmax + 1) for _ in range(nmax + 1)]
    stirling[0][0] = 1
    for n in range(1, nmax + 1):
        for k in range(1, n + 1):
            stirling[n][k] = stirling[n - 1][k - 1] + (n - 1) * stirling[n - 1][k]
    return stirling


def binom_poly_coeffs_q(a):
    """Coefficients (over Q) of C(m+a, a) as a polynomial in m."""
    poly = [Fraction(1)]
    for i in range(1, a + 1):
        nxt = [Fraction(0)] * (len(poly) + 1)
        for j, v in enumerate(poly):
            nxt[j] += v * i
            nxt[j + 1] += v
        poly = nxt
    fa = factorial(a)
    return [v / fa for v in poly]


def binom_generalized_value(m, a):
    """C(m+a, a) for any integer m, as an exact Fraction."""
    num = 1
    for i in range(1, a + 1):
        num *= (m + i)
    return Fraction(num, factorial(a))


def part1_grid(primes):
    stirling = stirling1_unsigned_table(30)
    # Stirling/elem-symmetric identity underlying c_j, checked over Q:
    # coeff of m^j in C(m+a,a) equals |s(a+1,j+1)| / a! for a <= 20.
    for a in range(0, 21):
        coeffs_q = binom_poly_coeffs_q(a)
        for j in range(0, a + 1):
            expect = Fraction(stirling[a + 1][j + 1], factorial(a))
            require(coeffs_q[j] == expect, ("stirling_coeff_identity", a, j,
                                            str(coeffs_q[j]), str(expect)))
    vals_mod = {}
    formal = {}
    carries = {}
    uniform_function = []
    uniform_formal = []
    named = {}
    for s in range(3, 21):
        d_bound = (s - 1) // 2
        for p in primes:
            aks = [(s * k) // p for k in range(1, p // 2 + 1)]
            max_a = max(aks) if aks else 0
            carries[(s, p)] = aks
            require(max_a <= d_bound, ("max_carry_above_degree_bound", s, p, max_a, d_bound))
            wk_mod = []
            wk_frac = []
            for k in range(1, p // 2 + 1):
                wf = Fraction(comb(2 * k, k), k * 4 ** (k - 1))
                wk_frac.append(wf)
                require(wf.denominator % p != 0, ("wk_denominator_divisible_by_p", s, p, k))
                wk_mod.append(wf.numerator * pow(wf.denominator, -1, p) % p)
            # Q-identity at m=1: sum_k w_k a_k = -4 W(s,p).
            lhs = sum(wk_frac[i] * aks[i] for i in range(len(aks)))
            w = W_fraction(s, p)
            require(lhs == -4 * w, ("candidate_at_1_eq_minus4W_q", s, p, str(lhs), str(-4 * w)))
            # Candidate values on F_p (m >= 0 representatives), integer mod p.
            cand_vals = []
            for m in range(p):
                tot = 0
                for i in range(len(aks)):
                    a = aks[i]
                    if a:
                        tot = (tot + wk_mod[i] * (comb(m + a, a) - 1)) % p
                cand_vals.append(tot)
            # Independent mod-p^2 route at every residue.
            mod_vals = [p_value_mod(s, p, m) for m in range(p)]
            vals_mod[(s, p)] = mod_vals
            require(mod_vals == cand_vals, ("candidate_eq_modroute_all_residues", s, p))
            require(mod_vals[0] == 0, ("P_at_0_not_zero", s, p, mod_vals[0]))
            # P(1) = -4W (mod p).
            require(w.denominator % p != 0, ("W_denominator_divisible_by_p", s, p, str(w)))
            wm = w.numerator * pow(w.denominator, -1, p) % p
            require(polyval_from_values(mod_vals, 1) == (-4 * wm) % p, ("P1_ne_minus4W", s, p))
            # Exact small-m route, including negative m (generalized binom).
            # Boundary effect: when max_a >= p, the generalized-binomial
            # values at negative representatives need not agree with the
            # F_p residue-class values (a! is not invertible mod p), so
            # negative-m comparisons are made only in the formal domain
            # max_a < p; nonnegative representatives are compared always.
            for m in (-2, -1, 0, 1, 2):
                ve = p_value_exact(s, p, m)
                if m >= 0 or max_a < p:
                    require(ve == mod_vals[m % p], ("exact_vs_mod", s, p, m, ve))
                if m < 0 and max_a >= p:
                    continue
                totq = Fraction(0)
                for i in range(len(aks)):
                    a = aks[i]
                    if a:
                        totq += wk_frac[i] * (binom_generalized_value(m, a) - 1)
                require(totq.denominator % p != 0, ("cand_neg_denominator", s, p, m))
                require(totq.numerator * pow(totq.denominator, -1, p) % p == ve,
                        ("candidate_eq_exact_small_m", s, p, m))
            if all(v == 0 for v in mod_vals):
                uniform_function.append([s, p])
            # Formal coefficients when max_a < p (so a! is invertible mod p).
            if max_a < p:
                coeffs_f = [0] * (max_a + 1)
                for i in range(len(aks)):
                    a = aks[i]
                    if a == 0:
                        continue
                    cq = binom_poly_coeffs_q(a)
                    invfa = pow(factorial(a), -1, p)
                    for j in range(1, a + 1):
                        cj = (cq[j].numerator * pow(cq[j].denominator, -1, p)) % p if cq[j] else 0
                        require(cj == (stirling[a + 1][j + 1] % p) * invfa % p,
                                ("stirling_coeff_mod_identity", a, j, p))
                        coeffs_f[j] = (coeffs_f[j] + wk_mod[i] * cj) % p
                formal[(s, p)] = coeffs_f
                if all(v == 0 for v in coeffs_f):
                    uniform_formal.append([s, p])
                # Independent interpolation from exact values at 0..d_bound.
                if d_bound < p:
                    xs = list(range(d_bound + 1))
                    ys = [p_value_exact(s, p, x) for x in xs]
                    coeffs_e = interp_coeffs(xs, ys, p)
                    L = max(len(coeffs_f), len(coeffs_e))
                    pad_f = coeffs_f + [0] * (L - len(coeffs_f))
                    pad_e = coeffs_e + [0] * (L - len(coeffs_e))
                    require(pad_f == pad_e, ("formal_coeffs_eq_interp", s, p, coeffs_f, coeffs_e))
                    require(coeffs_e[0] == 0, ("constant_coeff_not_zero", s, p, coeffs_e))
                    for m in range(p):
                        require(polyval(coeffs_e, m, p) == mod_vals[m],
                                ("interp_poly_eq_modroute", s, p, m))
            else:
                formal[(s, p)] = None
            if (s, p) in ((9, 11), (10, 11), (4, 7)):
                named[str(s) + "," + str(p)] = {
                    "s": s, "p": p, "carries_a_k": aks,
                    "wk_mod_p": wk_mod,
                    "formal_coeffs_trimmed": trimmed(formal[(s, p)]) if formal[(s, p)] is not None else None,
                    "roots_nonzero": [m for m in range(1, p) if mod_vals[m] == 0],
                    "W_fraction": str(w.numerator) + "/" + str(w.denominator),
                }
    return {
        "vals_mod": vals_mod, "formal": formal, "carries": carries,
        "uniform_function": uniform_function, "uniform_formal": uniform_formal,
        "named": named, "stirling": stirling,
    }


def polyval_from_values(vals, m):
    return vals[m % len(vals)]


def part1_pairing(grid, primes):
    vals_mod = grid["vals_mod"]
    formal = grid["formal"]
    carries = grid["carries"]
    pair_report = {}
    for k in range(2, 11):
        s1 = 2 * k - 1
        s2 = s1 + 1
        floormatch_primes = []
        identical_function_primes = []
        identical_formal_primes = []
        for p in primes:
            fm = carries[(s1, p)] == carries[(s2, p)]
            if fm:
                floormatch_primes.append(p)
            idf = vals_mod[(s1, p)] == vals_mod[(s2, p)]
            if idf:
                identical_function_primes.append(p)
            # Floormatch always implies identical values (candidate and
            # mod route agree), on the whole grid including p < s.
            require((not fm) or idf, ("floormatch_not_identical_function", s1, s2, p))
            f1, f2 = formal[(s1, p)], formal[(s2, p)]
            if f1 is not None and f2 is not None:
                L = max(len(f1), len(f2))
                same_formal = (f1 + [0] * (L - len(f1))) == (f2 + [0] * (L - len(f2)))
                if same_formal:
                    identical_formal_primes.append(p)
                require(same_formal == fm, ("formal_identical_iff_floormatch", s1, s2, p,
                                           same_formal, fm))
        pair_report[str(s1) + "," + str(s2)] = {
            "odd_s": s1, "even_s": s2,
            "floormatch_primes": floormatch_primes,
            "identical_function_primes": identical_function_primes,
            "identical_formal_primes_where_defined": identical_formal_primes,
        }
    # Consecutive-pair converse on the formal domain (all s, not only odd/even).
    converse_count = 0
    for s in range(3, 20):
        for p in primes:
            f1, f2 = formal[(s, p)], formal[(s + 1, p)]
            if f1 is None or f2 is None:
                continue
            fm = carries[(s, p)] == carries[(s + 1, p)]
            L = max(len(f1), len(f2))
            same_formal = (f1 + [0] * (L - len(f1))) == (f2 + [0] * (L - len(f2)))
            require(same_formal == fm, ("consecutive_formal_iff_floormatch", s, p,
                                        same_formal, fm))
            converse_count += 1
    # Reflection s <-> p-s: carry law a_k(p-s) = k-1-a_k(s) for p not | s,
    # and falsification of the simple affine transform forms for P itself.
    refl_carry_ok = 0
    refl_carry_tot = 0
    for s in range(3, 21):
        for p in primes:
            if p <= s or s % p == 0:
                continue
            reflected = [(p - s) * kk // p for kk in range(1, p // 2 + 1)]
            expect = [kk - 1 - (s * kk) // p for kk in range(1, p // 2 + 1)]
            refl_carry_tot += 1
            require(reflected == expect, ("reflection_carry_law", s, p))
            refl_carry_ok += 1
    transform_names = ["-P_s(-m)", "-P_s(-m-1)", "P_s(-m)", "-P_s(m)",
                       "P_s(m)", "-P_s(1-m)", "P_s(-m-1)"]
    transform_matches = dict((name, 0) for name in transform_names)
    transform_tot = 0
    for s in range(3, 21):
        for p in primes:
            s2 = p - s
            if s2 < 3 or s2 > 20 or s2 == s:
                continue
            v = vals_mod[(s, p)]
            w = vals_mod[(s2, p)]
            transform_tot += 1
            cand = {
                "-P_s(-m)": [(-v[(-m) % p]) % p for m in range(p)],
                "-P_s(-m-1)": [(-v[(-m - 1) % p]) % p for m in range(p)],
                "P_s(-m)": [v[(-m) % p] for m in range(p)],
                "-P_s(m)": [(-v[m]) % p for m in range(p)],
                "P_s(m)": list(v),
                "-P_s(1-m)": [(-v[(1 - m) % p]) % p for m in range(p)],
                "P_s(-m-1)": [v[(-m - 1) % p] for m in range(p)],
            }
            for name in transform_names:
                if cand[name] == w:
                    transform_matches[name] += 1
    for name in transform_names:
        require(transform_matches[name] < transform_tot,
                ("affine_reflection_unexpectedly_universal", name))
    return {
        "odd_even_pairs": pair_report,
        "consecutive_formal_iff_floormatch_pairs_checked": converse_count,
        "reflection_carry_law_pairs_checked": refl_carry_tot,
        "reflection_carry_law_ok": refl_carry_ok,
        "affine_reflection_transforms_tested": transform_names,
        "affine_reflection_matches": transform_matches,
        "affine_reflection_pairs": transform_tot,
    }


def deltas_q(p, s, m, n, maxr, E):
    q = p ** E
    a = a_p(p, s)
    vs = [eval_mod(n * (p ** r), m, s, p, E) for r in range(maxr + 1)]
    D = [0] + [(vs[r] - vs[r - 1]) % q for r in range(1, maxr + 1)]

    def apply(seq, twist):
        out = [0] * len(seq)
        c1 = (p ** twist) * a
        c2 = p ** (2 * twist + 1)
        for r in range(2, len(seq)):
            out[r] = (seq[r] - c1 * seq[r - 1] + c2 * seq[r - 2]) % q
        return out

    Q1 = apply(D, 1)
    Q21 = apply(Q1, 2)
    return D, Q1, Q21, vs


def apply_Q(seq, a, p, twist, E):
    q = p ** E
    out = [0] * len(seq)
    c1 = (p ** twist) * a
    c2 = p ** (2 * twist + 1)
    for r in range(len(seq)):
        v = seq[r]
        if r >= 1:
            v -= c1 * seq[r - 1]
        if r >= 2:
            v += c2 * seq[r - 2]
        out[r] = v % q
    return out


def part2_operator_identity():
    # Convolution Q1*Q2 = 1 - a(p+p^2)L + (p^3+p^5+a^2 p^3)L^2
    #                     - a(p^5+p^6)L^3 + p^8 L^4, checked at exact
    # integer specializations of (a,p).
    for a in (-4, -2, -1, 0, 1, 2, 3):
        for p in (5, 7, 11, 13):
            q1 = [1, -a * p, p ** 3]
            q2 = [1, -a * p ** 2, p ** 5]
            conv = [0] * 5
            for i, x in enumerate(q1):
                for j, y in enumerate(q2):
                    conv[i + j] += x * y
            expect = [1, -a * (p + p ** 2), p ** 3 + p ** 5 + a * a * p ** 3,
                      -a * (p ** 5 + p ** 6), p ** 8]
            require(conv == expect, ("operator_expansion", a, p, conv, expect))
    # Telescoping: with v_r = V(n p^r), A_r = (Q1 v)_r - (Q1 v)_{r-1}
    # and (Q21)_r = (Q2 Q1 v)_r - (Q2 Q1 v)_{r-1}, checked on residues
    # in part2_named below for each named case.


def stage1_pred(a, r):
    return (2 * r - 1) if a != 0 else (5 * r) // 2 - 2


def stage2_pred(a, r):
    return (2 * r) if a != 0 else (5 * r) // 2 - 2


def part2_named_case(p, s, m, n, maxr, sharp):
    E = 3 * maxr + 6
    q = p ** E
    a = a_p(p, s)
    D, A, Q21, vs = deltas_q(p, s, m, n, maxr, E)
    # Exact operator/telescoping identities on residues.
    A_direct = apply_Q(D, a, p, 1, E)
    require(A_direct[2:] == A[2:], ("Q1_apply_mismatch", s, p, m, n))
    Bv = apply_Q(vs, a, p, 1, E)
    for r in range(3, maxr + 1):
        require((Bv[r] - Bv[r - 1]) % q == A[r], ("A_telescoping_in_v", s, p, m, n, r))
    Cv = apply_Q(Bv, a, p, 2, E)
    for r in range(5, maxr + 1):
        require((Cv[r] - Cv[r - 1]) % q == Q21[r], ("Q21_telescoping_in_v", s, p, m, n, r))
    # Expanded D-monomial form of Q21.
    coeffs = [1, -a * (p + p ** 2), p ** 3 + p ** 5 + a * a * p ** 3,
              -a * (p ** 5 + p ** 6), p ** 8]
    for r in range(4, maxr + 1):
        tot = 0
        for j, c in enumerate(coeffs):
            tot = (tot + c * D[r - j]) % q
        require(tot == Q21[r], ("Q21_expanded_monomials", s, p, m, n, r))
    vD = [vp_residue(D[r], p, E) for r in range(maxr + 1)]
    vA = [vp_residue(A[r], p, E) for r in range(maxr + 1)]
    vQ = [vp_residue(Q21[r], p, E) for r in range(maxr + 1)]
    Bseq = [0] * (maxr + 1)
    vB = [None] * (maxr + 1)
    vp5A = [None] * (maxr + 1)
    for r in range(maxr + 1):
        b = A[r]
        if r >= 1:
            b = (b - a * p * p * A[r - 1]) % q
        Bseq[r] = b
        vB[r] = vp_residue(b, p, E)
        if r >= 2:
            vp5A[r] = vp_residue((p ** 5 * A[r - 2]) % q, p, E)
    info = {
        "s": s, "p": p, "m": m, "n": n, "a_p_E3_or_E4": a, "maxr": maxr,
        "vD_r0_to_maxr": vD, "vA_Q1_r0_to_maxr": vA,
        "vB_r0_to_maxr": vB, "v_p5A_rminus2_r0_to_maxr": vp5A,
        "vQ21_r0_to_maxr": vQ,
    }
    if not sharp:
        return info
    # Sharp named cases (m=1): stage-1 monomial pairing and valuation.
    for r in range(3, maxr + 1):
        if a != 0:
            v_apD = vp_residue((-a * p * D[r - 1]) % q, p, E)
            v_p3D = vp_residue((p ** 3 * D[r - 2]) % q, p, E)
            require(vD[r] == r and v_apD == r, ("stage1_pair_noninert", s, p, r, vD[r], v_apD))
            require(v_p3D == r + 1, ("stage1_third_monomial_noninert", s, p, r, v_p3D))
        else:
            v_p3D = vp_residue((p ** 3 * D[r - 2]) % q, p, E)
            require(vD[r] == v_p3D, ("stage1_pair_inert", s, p, r, vD[r], v_p3D))
        require(vA[r] == stage1_pred(a, r), ("stage1_vA_sharp", s, p, r, vA[r], stage1_pred(a, r)))
    for r in range(2, maxr + 1):
        if a == 0:
            require(vA[r] == stage1_pred(a, r), ("stage1_vA_sharp_r2", s, p, r, vA[r]))
    # Stage 2: v(B_r) = v(p^5 A_{r-2}) = stage2_pred, and their sum
    # (which is Q21_r) has valuation at least 3r-4; a genuine leading
    # unit cancellation (strict increase) for r >= 5.
    r_start = 5 if a != 0 else 4
    for r in range(r_start, maxr + 1):
        require(vB[r] == stage2_pred(a, r), ("stage2_vB", s, p, r, vB[r], stage2_pred(a, r)))
        require(vp5A[r] == stage2_pred(a, r), ("stage2_vp5A", s, p, r, vp5A[r]))
    for r in range(5, maxr + 1):
        require(vQ[r] > stage2_pred(a, r), ("stage2_unit_cancellation", s, p, r, vQ[r]))
    for r in range(2, maxr + 1):
        require(vQ[r] >= 3 * r - 4, ("q21_bound_named", s, p, r, vQ[r]))
    info["stage1_pred_by_r"] = [stage1_pred(a, r) for r in range(maxr + 1)]
    info["stage2_pred_by_r"] = [stage2_pred(a, r) for r in range(maxr + 1)]
    info["bound_3r_minus_4_by_r"] = [3 * r - 4 for r in range(maxr + 1)]
    return info


def part2_q21():
    part2_operator_identity()
    named = {}
    # Inert sharp cases (a = 0): (3,5), (4,7), (3,11) at m=n=1.
    for (p, s, maxr) in [(5, 3, 6), (7, 4, 5), (11, 3, 4)]:
        key = str(s) + "," + str(p) + ",1,1"
        named[key] = part2_named_case(p, s, 1, 1, maxr, True)
        require(named[key]["a_p_E3_or_E4"] == 0, ("named_not_inert", s, p))
    # Non-inert sharp cases (a != 0): (3,7) a=-4, (4,5) a=-2.
    for (p, s, maxr) in [(7, 3, 5), (5, 4, 5)]:
        key = str(s) + "," + str(p) + ",1,1"
        named[key] = part2_named_case(p, s, 1, 1, maxr, True)
        require(named[key]["a_p_E3_or_E4"] != 0, ("named_unexpectedly_inert", s, p))
    # Single-step defect at (3,5,1,1): v(D_r)-r < 2r for r=1..6.
    E = 24
    D, A, Q21, vs = deltas_q(5, 3, 1, 1, 6, E)
    quad = [vp_residue(D[r], 5, E) - r for r in range(1, 7)]
    require(quad[:5] == [0, 1, 1, 2, 2], ("s3p5_quad_defect", quad))
    for r in range(1, 7):
        require(quad[r - 1] < 2 * r, ("single_step_defect_below_2r", r, quad[r - 1]))
    # vD patterns on the sharp cases, r >= 1.
    for key, info in named.items():
        p = info["p"]
        a = info["a_p_E3_or_E4"]
        if a == 0 and not (info["s"] == 4 and p == 7):
            for r in range(1, info["maxr"] + 1):
                require(info["vD_r0_to_maxr"][r] == (3 * r) // 2,
                        ("vD_floor_3r_over_2_inert", key, r))
        if a != 0:
            for r in range(1, info["maxr"] + 1):
                require(info["vD_r0_to_maxr"][r] == r, ("vD_eq_r_noninert", key, r))
    s4p7 = named["4,7,1,1"]
    require(s4p7["vD_r0_to_maxr"][1:] == [2, 3, 5, 6, 8],
            ("s4p7_vD_odd_lift_pattern", s4p7["vD_r0_to_maxr"]))
    # Small sweep: bound (not sharpness) for s=3,4 inert primes.
    sweep_families = 0
    sweep_rchecks = 0
    for (p, s, maxr) in [(5, 3, 6), (7, 4, 5)]:
        for m in (-2, -1, 0, 1, 2):
            for n in (1, 2):
                E2 = 3 * maxr + 6
                D2, A2, Q2, _vs = deltas_q(p, s, m, n, maxr, E2)
                sweep_families += 1
                for r in range(2, maxr + 1):
                    v = vp_residue(Q2[r], p, E2)
                    require(v >= 3 * r - 4, ("q21_bound_sweep", s, p, m, n, r, v))
                    sweep_rchecks += 1
                    va = vp_residue(A2[r], p, E2)
                    require(va >= (5 * r) // 2 - 2, ("q1_floor_bound_sweep", s, p, m, n, r, va))
    # s=5 counterexamples with the E3 trace convention: the 3r-4 bound
    # fails, with the E3 trace mismatched to the s=5 step.
    s5_rows = []
    for (p, maxr, r_fail, v_fail) in [(5, 4, 3, 4), (7, 4, 4, 5), (11, 4, 3, 3)]:
        info = part2_named_case(p, 5, 1, 1, maxr, False)
        vq = info["vQ21_r0_to_maxr"][r_fail]
        require(vq == v_fail and vq < 3 * r_fail - 4, ("s5_counterexample", p, r_fail, vq))
        first_fail = None
        for r in range(2, maxr + 1):
            if info["vQ21_r0_to_maxr"][r] < 3 * r - 4:
                first_fail = r
                break
        s5_rows.append({
            "s": 5, "p": p, "m": 1, "n": 1, "a_used_E3_trace": info["a_p_E3_or_E4"],
            "vD": info["vD_r0_to_maxr"], "vQ1": info["vA_Q1_r0_to_maxr"],
            "vQ21": info["vQ21_r0_to_maxr"], "first_failure_r": first_fail,
            "counterexample_r_v_bound": [r_fail, v_fail, 3 * r_fail - 4],
        })
    return {
        "named_sharp_cases": named,
        "single_step_quad_defect_vD_minus_r_s3_p5_m1_n1_r1_6": quad,
        "sweep_families": sweep_families,
        "sweep_r_checks": sweep_rchecks,
        "s5_counterexamples_E3_trace": s5_rows,
    }


def part0_parity():
    cases = [
        (5, 3, 1, 1, 2), (5, 3, -1, 1, 2), (5, 3, -2, 3, 1),
        (7, 4, 1, 1, 2), (7, 4, -1, 2, 1), (11, 5, 1, 1, 1),
        (7, 5, -1, 1, 1), (13, 3, 2, 1, 1),
    ]
    for p, s, m, n, r in cases:
        N = n * (p ** r)
        E = 14
        vm = eval_mod(N, m, s, p, E)
        vi = eval_exact_int(N, m, s) % (p ** E)
        require(vm == vi, ("exact_parity", p, s, m, n, r, vm, vi))
    return {"count": len(cases), "cases": [[p, s, m, n, r] for p, s, m, n, r in cases]}


def main():
    primes = primes_upto(73)
    p0 = part0_parity()
    grid = part1_grid(primes)
    pairing = part1_pairing(grid, primes)
    require(grid["uniform_function"] == [[4, 7]],
            ("uniform_function_lifts", grid["uniform_function"]))
    require(grid["uniform_formal"] == [[4, 7]],
            ("uniform_formal_lifts", grid["uniform_formal"]))
    named911 = grid["named"]["9,11"]
    named1011 = grid["named"]["10,11"]
    require(named911["carries_a_k"] == [0, 1, 2, 3, 4], ("carries_9_11", named911))
    require(named1011["carries_a_k"] == [0, 1, 2, 3, 4], ("carries_10_11", named1011))
    require(named911["formal_coeffs_trimmed"] == [0, 2, 10, 6, 4], ("coeffs_9_11", named911))
    require(named1011["formal_coeffs_trimmed"] == [0, 2, 10, 6, 4], ("coeffs_10_11", named1011))
    require(named911["roots_nonzero"] == [1, 7], ("roots_9_11", named911))
    require(named1011["roots_nonzero"] == [1, 7], ("roots_10_11", named1011))
    require(grid["named"]["4,7"]["formal_coeffs_trimmed"] == [], ("coeffs_4_7_zero", grid["named"]["4,7"]))
    require(W_fraction(4, 7) == Fraction(-7, 24), ("W_4_7", str(W_fraction(4, 7))))
    q21 = part2_q21()
    pairing_law = (
        "P_{s,p}(m)=sum_{k=1}^{(p-1)/2} w_k*(C(m+a_k(s,p),a_k(s,p))-1) in F_p with "
        "a_k=floor(sk/p), w_k=C(2k,k)/(k*4^(k-1)); hence for consecutive s,s+1 "
        "the formal polynomials coincide iff floor(sk/p)=floor((s+1)k/p) for all "
        "k<=(p-1)/2 (verified where max a_k<p), and coincide as functions on "
        "F_p whenever the carry lists agree (whole grid incl p<s); reflection "
        "s->p-s (p∤s) acts by a_k->k-1-a_k, and no tested affine form "
        "±P_s(±m+c) equals P_{p-s} universally"
    )
    coeff_law = (
        "c_j(s,p)=sum_{k:a_k>=j} w_k*|s(a_k+1,j+1)|/a_k! mod p (c_0=0), equivalently "
        "sum_{v>=j} |s(v+1,j+1)|/v! * (sum_{k:floor(sk/p)=v} w_k); "
        "|s(a+1,j+1)|/a! is the m^j coefficient of C(m+a,a)"
    )
    q21_law = (
        "Q2*Q1 expanded in L (exact Z[a,p] identity) and A=Q1*Delta, "
        "B_r=A_r-a*p^2*A_{r-1}: stage1 monomials of A_r pair at equal valuation "
        "and cancel to v(A_r)=2r-1 (a≠0) resp floor(5r/2)-2 (a=0); stage2 "
        "v(B_r)=v(p^5*A_{r-2})=2r resp floor(5r/2)-2 and B_r+p^5*A_{r-2}=(Q21)_r "
        "cancels its leading unit for r>=5, giving v>=3r-4 sharp; the single-step "
        "defect v(D_r)-r=0 at (3,5,1,1,1) is bypassed by this two-step pairing; "
        "s=5 with E3 trace fails, so matched a_p(E_s), s in {3,4}, is essential"
    )
    lean_candidate = (
        "forall primes 5<=p<=73, s in 3..20: P_{s,p} equals the carry-binomial sum "
        "above (deg<=floor((s-1)/2) as function on F_p, c_0=0, P(1)=-4W); consecutive "
        "formal equality iff carry lists agree; reflection carry law a_k(p-s)=k-1-a_k(s); "
        "unique uniform lift (4,7); and for s in {3,4}, a=a_p(E_s), all m,n,r>=2: "
        "v_p((Q2 Q1 Delta)_r)>=3r-4 by the two-stage leading-unit cancellation"
    )
    cert = {
        "checks": CHECKS[0],
        "failures": FAILURES[0],
        "exact_int_parity": p0,
        "mystery1_grid": {
            "s_values": list(range(3, 21)),
            "primes_5_to_73": primes,
            "pairs": 18 * len(primes),
            "carry_binomial_formula_verified_all_residues": True,
            "uniform_lifts_function_on_Fp": grid["uniform_function"],
            "uniform_lifts_formal": grid["uniform_formal"],
            "named_9_11_and_10_11": [named911, named1011],
            "named_4_7": grid["named"]["4,7"],
            "W_4_7_fraction": "-7/24",
        },
        "mystery1_pairing": pairing,
        "mystery2_q21": q21,
        "laws": {
            "PAIRING_SYMMETRY_LAW": pairing_law,
            "COEFF_CLOSED_FORM": coeff_law,
            "Q21_EXACT_CANCELLATION_LAW": q21_law,
            "LEAN_THEOREM_CANDIDATE": lean_candidate,
        },
    }
    require(FAILURES[0] == 0, ("nonzero_failures", FAILURES[0]))
    cert["checks"] = CHECKS[0]
    path = Path(__file__).with_name("TRACK1A_SYMMETRY_Q21_CERT.json")
    data = (json.dumps(cert, indent=2, sort_keys=True) + "\n").encode()
    path.write_bytes(data)
    digest = hashlib.sha256(data).hexdigest()
    print("CHECKS=" + str(CHECKS[0]))
    print("FAILURES=0")
    print("CERT_SHA256=" + digest)
    print("PAIRING_SYMMETRY_LAW=" + pairing_law)
    print("COEFF_CLOSED_FORM=" + coeff_law)
    print("EXTENDED_UNIFORM_LIFTS=" + json.dumps(grid["uniform_function"]))
    print("Q21_EXACT_CANCELLATION_LAW=" + q21_law)
    print("LEAN_THEOREM_CANDIDATE=" + lean_candidate)
    print("ALL CHECKS PASS")


if __name__ == "__main__":
    main()




