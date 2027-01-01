#!/usr/bin/env python3
"""Bare-operator probes for Seki elimination and Enri acceleration.

Historical anchor for the n=5 shuffle table and the mod-4 sign law:
Naoki Osada, "Determinants by Seki Takakazu from the group-theoretic
viewpoint", ASPM 79 (2018), 83-99. Permutations are the cycles Osada
reads off Kaifukudai no ho (1683). Signs in `seki_signed_sum` are
Osada's Proposition 1 (correct WHEN the shuffles are a D_n transversal).
`verbal_odd_shajo` is the manuscript's uniform odd-order rule
(left creative, right annihilative), i.e. an extra (-1)^t, which is
Proposition 1 only for n ≡ 3 (mod 4).

No third-party packages. Exact rationals via Fraction; high precision
via decimal.
"""

from __future__ import annotations

import itertools
import math
import random
from decimal import Decimal, getcontext, localcontext
from fractions import Fraction


# ---------------------------------------------------------------------------
# Permutations, dihedral group, Leibniz det, Seki expansion
# ---------------------------------------------------------------------------

def compose(p, q):
    """p after q: i |-> p[q[i]]."""
    return tuple(p[q[i]] for i in range(len(q)))


def inverse(p):
    inv = [0] * len(p)
    for i, j in enumerate(p):
        inv[j] = i
    return tuple(inv)


def perm_pow(p, k):
    r = tuple(range(len(p)))
    for _ in range(k % order_bound(p)):
        r = compose(p, r)
    return r


def order_bound(p):
    # safe cap; we only power by < n in the expansion, so callers pass small k
    return max(len(p), 1)


def sgn(p):
    inv = 0
    n = len(p)
    for i in range(n):
        for j in range(i + 1, n):
            if p[i] > p[j]:
                inv += 1
    return 1 if inv % 2 == 0 else -1


def from_cycles_1based(n, cycles):
    """Image tuple of a product of disjoint 1-based cycles. (2 3) means 2→3, 3→2."""
    p = list(range(n))
    for cyc in cycles:
        if len(cyc) < 2:
            continue
        zero = [c - 1 for c in cyc]
        img = {zero[i]: zero[(i + 1) % len(zero)] for i in range(len(zero))}
        for a, b in img.items():
            p[a] = b
    return tuple(p)


def sigma_tau(n):
    """Osada (7)(8): sigma = (1 2 ... n), tau fixes 1 and reverses 2..n."""
    sigma = tuple((i + 1) % n for i in range(n))
    tau = [0] * n
    tau[0] = 0
    for i in range(1, n):
        # 1-based i+1 maps to: 2->n, 3->n-1, ..., n->2
        # 0-based i maps to n-i (since 1-based (i+1) -> n+2-(i+1) = n+1-i, 0-based n-i)
        tau[i] = n - i
    return sigma, tuple(tau)


def dihedral(n):
    sigma, tau = sigma_tau(n)
    elems = []
    seen = set()
    for t in (0, 1):
        for s in range(n):
            g = perm_pow(sigma, s)
            if t:
                g = compose(tau, g)
            if g not in seen:
                seen.add(g)
                elems.append(g)
    return elems


def all_perms(n):
    return [tuple(p) for p in itertools.permutations(range(n))]


def det_leibniz(M):
    n = len(M)
    total = 0
    for p in all_perms(n):
        term = sgn(p)
        for j in range(n):
            term *= M[p[j]][j]
        total += term
    return total


def prop1_sign(n, s, t, sg):
    r = n % 4
    if r == 0:
        return (1 if (s + t) % 2 == 0 else -1) * sg
    if r == 1:
        return sg
    if r == 2:
        return (1 if s % 2 == 0 else -1) * sg
    return (1 if t % 2 == 0 else -1) * sg


def verbal_odd_sign(n, s, t, sg):
    """Manuscript sentence: odd order => left +, right -.

    Applied uniformly, times sgn(shuffle). Equals Proposition 1 only for n≡3 (mod 4).
    """
    return (1 if t % 2 == 0 else -1) * sg


def expansion(M, leaders, sign_fn):
    n = len(M)
    sigma, tau = sigma_tau(n)
    total = 0
    for rho in leaders:
        sg = sgn(rho)
        for t in (0, 1):
            for s in range(n):
                idx = rho
                # row map = rho ∘ tau^t ∘ sigma^s
                g = perm_pow(sigma, s)
                if t:
                    g = compose(tau, g)
                idx = compose(rho, g)
                term = sign_fn(n, s, t, sg)
                for j in range(n):
                    term *= M[idx[j]][j]
                total += term
    return total


def left_coset_keys(leaders, D):
    keys = []
    for rho in leaders:
        key = frozenset(compose(rho, d) for d in D)
        keys.append(key)
    return keys


def greedy_transversal(n):
    D = dihedral(n)
    seen = set()
    leaders = []
    for p in all_perms(n):
        key = frozenset(compose(p, d) for d in D)
        if key not in seen:
            seen.add(key)
            leaders.append(p)
        if len(leaders) == math.factorial(n) // len(D):
            break
    return leaders


def seki_n5_leaders():
    """Osada §6.2, cycles on {1,2,3,4,5}."""
    cycles = [
        [],
        [(2, 3), (4, 5)],
        [(2, 4), (3, 5)],
        [(2, 5), (3, 4)],
        [(3, 4, 5)],
        [(2, 4, 3)],
        [(2, 5, 4)],
        [(2, 3, 5)],
        [(3, 5, 4)],
        [(2, 5, 3)],
        [(2, 3, 4)],
        [(2, 4, 5)],
    ]
    return [from_cycles_1based(5, c) for c in cycles]


def rand_matrix(n, rng, lo=-3, hi=3):
    return [[rng.randint(lo, hi) for _ in range(n)] for _ in range(n)]


def singular_swap(M):
    A = [row[:] for row in M]
    A[1] = A[0][:]
    return A


# ---------------------------------------------------------------------------
# Seki-Bernoulli via the +1/2 convention recurrence, power sums, Haytham
# ---------------------------------------------------------------------------

def binom(n, k):
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    c = 1
    for i in range(k):
        c = c * (n - i) // (i + 1)
    return c


def seki_bernoulli(up_to):
    """B_0..B_up_to with B_1 = +1/2, from sum_{j=0}^m C(m+1,j) B_j = m+1."""
    B = [Fraction(1)]
    for m in range(1, up_to + 1):
        acc = Fraction(0)
        for j in range(m):
            acc += binom(m + 1, j) * B[j]
        B.append((Fraction(m + 1) - acc) / (m + 1))
    return B


def power_sum_poly_coeffs(p, B):
    """Coeffs of sum_{k=1}^n k^p, lowest degree first, length p+2.
    sum = 1/(p+1) * sum_{j=0}^p C(p+1,j) B_j n^{p+1-j}.
    """
    coeffs = [Fraction(0)] * (p + 2)  # index = power of n
    for j in range(p + 1):
        power = p + 1 - j
        coeffs[power] += binom(p + 1, j) * B[j] / (p + 1)
    return coeffs


def eval_poly(coeffs, n):
    # lowest degree first
    acc = Fraction(0)
    pow_n = Fraction(1)
    for c in coeffs:
        acc += c * pow_n
        pow_n *= n
    return acc


def direct_power_sum(p, n):
    return sum(k ** p for k in range(1, n + 1))


def newton_forward_poly(values_at_0_through):
    """values[i] = f(i). Return Newton coefficients c_k = Δ^k f(0),
    so f(n) = sum c_k C(n,k). Also convert to monomial coeffs, low first.
    """
    m = len(values_at_0_through) - 1
    diff = [list(values_at_0_through)]
    for k in range(m):
        prev = diff[-1]
        diff.append([prev[i + 1] - prev[i] for i in range(len(prev) - 1)])
    c = [row[0] for row in diff]
    # monomial conversion: C(n,k) = sum_{j=0}^k s(k,j) n^j / k! but exact via stirling
    # Build poly as sum c_k * binom(n,k)
    mono = [Fraction(0)] * (m + 1)
    for k, ck in enumerate(c):
        # binom(n,k) = 1/k! * n(n-1)...(n-k+1)
        # expand falling factorial
        fall = [Fraction(1)]  # low first, represents 1
        for j in range(k):
            # multiply by (n - j)
            nxt = [Fraction(0)] * (len(fall) + 1)
            for i, coef in enumerate(fall):
                nxt[i] += coef * Fraction(-j)
                nxt[i + 1] += coef
            fall = nxt
        scale = Fraction(ck, math.factorial(k))
        for i, coef in enumerate(fall):
            mono[i] += scale * coef
    return c, mono


def haytham_fourth(n):
    n = Fraction(n)
    return n * (n + 1) * (2 * n + 1) * (3 * n * n + 3 * n - 1) / 30


# ---------------------------------------------------------------------------
# Zoyaku / Richardson
# ---------------------------------------------------------------------------

def zoyaku_tableau(vals):
    """vals[i] sits at step h, h/2, h/4, ... 
    Column m+1 from column m uses ratio 4^{m+1}:
    (4^{m+1} fine - coarse) / (4^{m+1} - 1),
    which is r_{k,m+1} = (4^m r_{k,m} - r_{k-1,m}) / (4^m - 1)
    if m in the user's formula is 1-based on the eliminated power.
    Here `m` in the loop is 1-based already.
    """
    T = [[v] for v in vals]
    for m in range(1, len(vals)):
        ratio = 4 ** m
        for i in range(m, len(vals)):
            fine = T[i][m - 1]
            coarse = T[i - 1][m - 1]
            T[i].append((ratio * fine - coarse) / (ratio - 1))
    return T


def aitken(a, b, c):
    den = c - 2 * b + a
    if den == 0:
        return None
    return c - (c - b) ** 2 / den


def wynn_last_even(seq):
    """Return ε2 and ε4 at the most recent index, or None if a zero difference appears."""
    s = [Decimal(x) for x in seq]
    n = len(s)
    # columns[order][i] = ε_order(s_i), order from -1
    # store dict order -> list
    col = {-1: [Decimal(0)] * n, 0: s}
    results = {}
    for k in range(0, 4):  # build ε_1 .. ε_4
        prev = col[k]
        prevm = col[k - 1]
        nxt = []
        width = len(prev) - 1
        # ε_{k+1}(s_i) defined for i = 0 .. n-(k+1)-? standard: length n-k-1
        for i in range(len(prev) - 1):
            diff = prev[i + 1] - prev[i]
            if diff == 0:
                return results
            # ε_{k-1}(s_{i+1}) = prevm[i+1]
            nxt.append(prevm[i + 1] + Decimal(1) / diff)
        col[k + 1] = nxt
        if (k + 1) % 2 == 0 and nxt:
            results[k + 1] = nxt[-1]
    return results


# ---------------------------------------------------------------------------
# High precision pi, polygon perimeters
# ---------------------------------------------------------------------------

def machin_pi(prec):
    getcontext().prec = prec

    def atan_unit_frac(a, terms):
        # arctan(1/a), a integer >= 2
        a = Decimal(a)
        inv = Decimal(1) / a
        inv2 = inv * inv
        term = inv
        acc = term
        k = 1
        for n in range(1, terms):
            term *= -inv2
            k += 2
            acc += term / Decimal(k)
        return acc

    # error of arctan series after N terms is < next term
    # 4*atan(1/5) - atan(1/239)
    terms = prec + 5
    pi = 4 * (4 * atan_unit_frac(5, terms) - atan_unit_frac(239, terms))
    return pi


def polygon_sequences(max_n, prec):
    """Inscribed perimeter p_n = n sin(pi/n) and circumscribed q_n = n tan(pi/n)
    for the circle of diameter 1, built from the half-angle radical tower
    starting at the square. Both tend to pi.
    """
    getcontext().prec = prec
    ns = []
    n = 4
    while n <= max_n:
        ns.append(n)
        n *= 2
    sqrt2 = Decimal(2).sqrt()
    c = sqrt2 / 2  # sin(pi/4)
    ps = []
    qs = []
    for n in ns:
        one_minus = Decimal(1) - c * c
        # guard tiny negative from rounding
        if one_minus < 0:
            one_minus = Decimal(0)
        cos = one_minus.sqrt()
        p = Decimal(n) * c
        q = Decimal(n) * (c / cos)
        ps.append(p)
        qs.append(q)
        # double the angle subscript: c <- sin(theta/2)
        c = ((Decimal(1) - cos) / 2).sqrt()
    return ns, ps, qs


def count_matching_digits(approx, pi):
    """Count leading matching decimal digits after the integer part."""
    a = f"{approx:.{getcontext().prec}f}"
    b = f"{pi:.{getcontext().prec}f}"
    # align at decimal point
    if a.split(".")[0] != b.split(".")[0]:
        return 0
    da, db = a.split(".")[1], b.split(".")[1]
    n = 0
    for x, y in zip(da, db):
        if x != y:
            break
        n += 1
    return n


# ---------------------------------------------------------------------------
# Quadrature
# ---------------------------------------------------------------------------

def trap_poly(coeffs_low_first, N):
    """Trapezoid of a rational polynomial on [0,1], h=1/N, exact Fraction."""
    def f(x):
        return eval_poly(coeffs_low_first, x)

    h = Fraction(1, N)
    s = (f(Fraction(0)) + f(Fraction(1))) / 2
    for k in range(1, N):
        s += f(Fraction(k, N))
    return s * h


def zoyaku_fraction(vals):
    T = [[v] for v in vals]
    for m in range(1, len(vals)):
        ratio = 4 ** m
        for i in range(m, len(vals)):
            fine = T[i][m - 1]
            coarse = T[i - 1][m - 1]
            T[i].append(Fraction(ratio * fine - coarse, ratio - 1))
    return T


# ---------------------------------------------------------------------------
# Series: arcsin and (arcsin sqrt x)^2
# ---------------------------------------------------------------------------

def asin_coeffs(n_terms):
    """c_n such that asin(z) = sum c_n z^{2n+1}, c_n = C(2n,n) / (4^n (2n+1))."""
    cs = []
    c = Fraction(1)
    for n in range(n_terms):
        cs.append(c)
        # c_{n+1} = c_n * (2n+1)^2 / ( (2n+2) (2n+3) ) * (n+1)/(n+1) wait
        # C(2n+2,n+1)/C(2n,n) = (2n+2)(2n+1)/((n+1)(n+1))
        # 4^{n+1}/4^n = 4
        # (2n+3) vs (2n+1) in the denominator
        # c_{n+1}/c_n = [C(2n+2,n+1)/C(2n,n)] * [4^n/4^{n+1}] * [(2n+1)/(2n+3)]
        # = [(2n+2)(2n+1)/((n+1)^2)] * [1/4] * [(2n+1)/(2n+3)]
        # Standard recurrence: c_{n} = c_{n-1} * (2n-1)^2 / (2n (2n+1))
        c = c * Fraction((2 * n + 1) ** 2, (2 * n + 2) * (2 * n + 3))
    return cs


def cauchy_square(cs):
    """(sum c_n t^n)^2 coefficients."""
    n = len(cs)
    out = [Fraction(0)] * n
    for i in range(n):
        for j in range(n - i):
            out[i + j] += cs[i] * cs[j]
    return out


def claimed_arcsin_sq_coeff(n):
    """User formula: (2n)!!^2 / (2n+2)! * 4^n, with (2n)!! = 2^n n!."""
    return Fraction((2 ** (2 * n) * math.factorial(n) ** 2) * (4 ** n), math.factorial(2 * n + 2))


def takebe_step_ratio_from_text(i):
    """SCIAMVS reading of Tetsujutsu: Q/P = 2 i^2 / ((2i+1)(i+1)), same for even and odd."""
    return Fraction(2 * i * i, (2 * i + 1) * (i + 1))


# ---------------------------------------------------------------------------
# Somos-4 and rational-ratio kernel
# ---------------------------------------------------------------------------

def somos4(n_terms):
    a = [1, 1, 1, 1]
    while len(a) < n_terms:
        n = len(a)
        # a_n a_{n-4} = a_{n-1} a_{n-3} + a_{n-2}^2, with n 1-based index = len+1
        # for the new term a_{k} where k = len (0-based index of new), the
        # standard index m = k+1 (1-based). Relation for m >= 5:
        # a_m = (a_{m-1} a_{m-3} + a_{m-2}^2) / a_{m-4}
        m = len(a)  # 0-based index of the term we are about to append = 1-based m? 
        # list index: a[0]=a_1. Want a_m with m = len(a)+1.
        # a_m = (a_{m-1}*a_{m-3} + a_{m-2}^2) / a_{m-4}
        am1 = a[-1]
        am2 = a[-2]
        am3 = a[-3]
        am4 = a[-4]
        num = am1 * am3 + am2 * am2
        if num % am4 != 0:
            raise RuntimeError("Somos-4 left the integers")
        a.append(num // am4)
    return a


def ratio_annihilator_minor(seq, deg, start, rows):
    """For unknown rational ratio (sum_{j=0}^d p_j n^j) / (sum_{j=0}^d q_j n^j),
    the cross relation sum p_j n^j a_n - sum q_j n^j a_{n+1} = 0.
    Build a `rows` x (2d+2) integer matrix at n = start .. and return
    whether the only rational solution is p=q=0, by exact Gaussian rank.
    seq is indexed 0-based; we use seq[n], seq[n+1] with n starting at `start`
    as the mathematical index (so pass the coefficient list directly).
    """
    cols = 2 * (deg + 1)
    M = []
    for t in range(rows):
        n = start + t
        an = seq[n]
        an1 = seq[n + 1]
        row = []
        pow_n = 1
        for j in range(deg + 1):
            row.append(pow_n * an)
            pow_n *= n
        pow_n = 1
        for j in range(deg + 1):
            row.append(-pow_n * an1)
            pow_n *= n
        M.append(row)
    return matrix_rank_fraction(M)


def matrix_rank_fraction(M):
    if not M:
        return 0
    A = [[Fraction(x) for x in row] for row in M]
    rows = len(A)
    cols = len(A[0])
    rank = 0
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if A[i][c] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        A[r], A[pivot] = A[pivot], A[r]
        piv = A[r][c]
        for j in range(c, cols):
            A[r][j] /= piv
        for i in range(rows):
            if i == r or A[i][c] == 0:
                continue
            factor = A[i][c]
            for j in range(c, cols):
                A[i][j] -= factor * A[r][j]
        r += 1
        rank += 1
        if r == rows:
            break
    return rank


# ---------------------------------------------------------------------------
# Square-free gcd, as the real-vs-complex witness
# ---------------------------------------------------------------------------

def poly_trim(p):
    a = list(p)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_sub_mul(a, b, q_lead_scale, shift):
    """a - (q_lead_scale * x^shift) * b, high degree LAST (low first)."""
    out = list(a) + [Fraction(0)] * max(0, len(b) + shift - len(a))
    for i, coef in enumerate(b):
        out[i + shift] -= q_lead_scale * coef
    return poly_trim(out)


def poly_gcd(a, b):
    a = poly_trim([Fraction(x) for x in a])
    b = poly_trim([Fraction(x) for x in b])
    while len(b) > 1 or (b and b[0] != 0 and not (len(b) == 1 and b[0] == 0)):
        if len(b) == 1 and b[0] == 0:
            break
        # a = q*b + r, Euclidean, low-first
        while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
            shift = len(a) - len(b)
            scale = a[-1] / b[-1]
            a = poly_sub_mul(a, b, scale, shift)
            a = poly_trim(a)
            if len(a) == 1 and a == [Fraction(0)]:
                break
        a, b = b, a if not (len(a) == 1 and a[0] == 0) else [Fraction(0)]
        if b == [Fraction(0)]:
            break
    # monic
    if a and a[-1] != 0:
        lead = a[-1]
        a = [c / lead for c in a]
    return poly_trim(a)


def poly_derivative(p):
    return [p[i] * i for i in range(1, len(p))]


def quad_disc(p):
    """Disc of c + b x + a x^2, low first, length 3."""
    c, b, a = p
    return b * b - 4 * a * c


# ---------------------------------------------------------------------------
# Binomial series for sqrt(1-x^2) integrated on [0,1]
# ---------------------------------------------------------------------------

def binom_half(k):
    """C(1/2, k)."""
    if k == 0:
        return Fraction(1)
    acc = Fraction(1)
    for i in range(k):
        acc *= Fraction(1, 2) - i
        acc /= i + 1
    return acc


def sqrt_series_partial_integral(K):
    """Partial sum_{k=0}^{K-1} C(1/2, k) (-1)^k / (2k+1) = truncated ∫_0^1 sqrt(1-x^2) dx."""
    s = Fraction(0)
    for k in range(K):
        s += binom_half(k) * ((-1) ** k) / (2 * k + 1)
    return s


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def section(title):
    print("\n" + "=" * 78)
    print(title)
    print("=" * 78)


def main():
    rng = random.Random(498)

    section("1. Dihedral transversals and the 1683 n=5 koshiki table")
    for n in (3, 4, 5, 6):
        D = dihedral(n)
        sigma, tau = sigma_tau(n)
        print(
            f"n={n}: |D_n|={len(D)} (expect {2*n}), "
            f"sgn(sigma)={sgn(sigma)}, sgn(tau)={tau and sgn(tau)}, "
            f"tau in A_n? {sgn(tau)==1}"
        )

    leaders5 = seki_n5_leaders()
    D5 = dihedral(5)
    keys = left_coset_keys(leaders5, D5)
    uniq = {frozenset(k): None for k in keys}
    # recount properly
    uniq_keys = []
    for k in keys:
        if k not in uniq_keys:
            uniq_keys.append(k)
    parities = [sgn(p) for p in leaders5]
    print(f"Seki 12 shuffles: parities {parities}")
    print(f"distinct left D_5-cosets among the 12: {len(uniq_keys)} (full transversal has {120//10})")
    # pair collisions ρ and ρτ
    tau5 = sigma_tau(5)[1]
    collisions = 0
    for i, p in enumerate(leaders5):
        pt = compose(p, tau5)
        for j, q in enumerate(leaders5):
            if i < j and pt == q:
                collisions += 1
                print(f"  rho[{i}] ∘ tau = rho[{j}]  (same left coset)")
    print(f"explicit rho∘tau collisions inside the list: {collisions}")

    section("2. Expansion vs Leibniz det (exact integer matrices)")
    trials = 30
    for n in (3, 4):
        leaders = greedy_transversal(n)
        mism = 0
        for _ in range(trials):
            M = rand_matrix(n, rng)
            d = det_leibniz(M)
            e = expansion(M, leaders, prop1_sign)
            if d != e:
                mism += 1
        print(f"n={n}: greedy transversal + Prop-1 signs mismatches {mism}/{trials}")

    # n=5 Seki leaders, two sign laws, vs a true transversal
    good5 = greedy_transversal(5)
    stat = {
        "seki_prop1": 0,
        "seki_verbal": 0,
        "good_prop1": 0,
        "good_verbal": 0,
        "seki_prop1_singular_nonzero": 0,
        "seki_verbal_singular_nonzero": 0,
    }
    witness = None
    sing_witness = None
    sing_trials = 0
    for t in range(trials):
        M = rand_matrix(5, rng, -2, 2)
        d = det_leibniz(M)
        sp = expansion(M, leaders5, prop1_sign)
        sv = expansion(M, leaders5, verbal_odd_sign)
        gp = expansion(M, good5, prop1_sign)
        gv = expansion(M, good5, verbal_odd_sign)
        if sp != d:
            stat["seki_prop1"] += 1
            if witness is None and d != 0 and sp != 0:
                witness = (M, d, sp, sv)
        if sv != d:
            stat["seki_verbal"] += 1
        if gp != d:
            stat["good_prop1"] += 1
        if gv != d:
            stat["good_verbal"] += 1
        S = singular_swap(M)
        ds = det_leibniz(S)
        assert ds == 0
        sing_trials += 1
        sps = expansion(S, leaders5, prop1_sign)
        svs = expansion(S, leaders5, verbal_odd_sign)
        if sps != 0:
            stat["seki_prop1_singular_nonzero"] += 1
            if sing_witness is None:
                sing_witness = (S, sps, svs)
        if svs != 0:
            stat["seki_verbal_singular_nonzero"] += 1
    print("n=5 mismatch counts over", trials, "random matrices:")
    for k, v in stat.items():
        if "singular" in k:
            print(f"  {k}: {v}/{sing_trials}")
        else:
            print(f"  {k}: {v}/{trials}")
    if witness:
        M, d, sp, sv = witness
        print("  witness det != Seki (Prop-1 signs on the 1683 list):")
        print("   M =", M)
        print("   det =", d, " seki_prop1 =", sp, " seki_verbal =", sv)
    if sing_witness:
        S, sps, svs = sing_witness
        print("  singular witness (row0==row1 so det=0) but 1683 expansion nonzero:")
        print("   S =", S)
        print("   seki_prop1 =", sps, " seki_verbal =", svs)

    # n=6 true transversal sanity (fewer trials)
    good6 = greedy_transversal(6)
    mism6 = 0
    for _ in range(5):
        M = rand_matrix(6, rng, -1, 1)
        if det_leibniz(M) != expansion(M, good6, prop1_sign):
            mism6 += 1
    print(f"n=6: greedy transversal + Prop-1 mismatches {mism6}/5 (sign law n≡2 mod 4)")

    section("3. Real-vs-complex: resultant vanishing is not a real-root certificate")
    # f_C = (x^2+1)^2 = 1 + 0x + 2x^2 + 0x^3 + x^4
    # f_R = x^2 (x-1)^2 = 0 + 0x + 1 x^2 - 2 x^3 + x^4
    fC = [Fraction(1), Fraction(0), Fraction(2), Fraction(0), Fraction(1)]
    fR = [Fraction(0), Fraction(0), Fraction(1), Fraction(-2), Fraction(1)]
    gC = poly_gcd(fC, poly_derivative(fC))
    gR = poly_gcd(fR, poly_derivative(fR))
    print("gcd(f_C, f_C') monic low-first =", gC, " disc of this quadratic =", quad_disc(gC) if len(gC) == 3 else "n/a")
    print("gcd(f_R, f_R') monic low-first =", gR, " disc =", quad_disc(gR) if len(gR) == 3 else "n/a")
    print("Both resultants Res(f,f') vanish (deg gcd>0). Square-free discs have opposite sign:")
    print("  complex double roots: disc", quad_disc(gC), "<0 (no real root)")
    print("  real double roots:    disc", quad_disc(gR), ">0 (two distinct real roots)")

    section("4. Seki-Bernoulli B_1=+1/2, Haytham p=4, Zhu Newton table")
    B = seki_bernoulli(12)
    print("B_0..B_12 =", [str(b) for b in B])
    # expected classical with B1=+1/2
    expected = {
        0: Fraction(1),
        1: Fraction(1, 2),
        2: Fraction(1, 6),
        3: Fraction(0),
        4: Fraction(-1, 30),
        5: Fraction(0),
        6: Fraction(1, 42),
        7: Fraction(0),
        8: Fraction(-1, 30),
        9: Fraction(0),
        10: Fraction(5, 66),
        11: Fraction(0),
        12: Fraction(-691, 2730),
    }
    badB = [j for j, v in expected.items() if B[j] != v]
    print("mismatch vs Katsuyo table / classical B1=+1/2 through B_12:", badB if badB else "none")
    for p in range(1, 9):
        coeffs = power_sum_poly_coeffs(p, B)
        ok = all(eval_poly(coeffs, n) == direct_power_sum(p, n) for n in range(0, 15))
        print(f"  power sum p={p}: polynomial matches direct sum n=0..14? {ok}")
    # Haytham
    hy_ok = all(haytham_fourth(n) == direct_power_sum(4, n) for n in range(0, 30))
    print("Ibn al-Haytham closed form for sum k^4 matches p=4 Seki polynomial?", hy_ok)
    # Zhu: Newton table of S_4 on 0..6 recovers the same monomials
    vals = [direct_power_sum(4, n) for n in range(0, 8)]
    c_newton, mono = newton_forward_poly(vals)
    seki_mono = power_sum_poly_coeffs(4, B)
    # mono may be longer
    mono_c = mono[: len(seki_mono)]
    print("Newton coeffs Δ^k S_4(0) =", [str(x) for x in c_newton])
    print("monomials from Newton vs Seki B formula equal?", mono_c == seki_mono)
    print("  Newton mono", [str(x) for x in mono_c])
    print("  Seki mono  ", [str(x) for x in seki_mono])

    section("5. Zoyaku on inner/outer 2^k-gons, digit yield of the 1024-gon tableau")
    prec = 90
    pi = machin_pi(prec)
    ns, ps, qs = polygon_sequences(1024, prec)
    # rebind pi at this prec (polygon_sequences reset prec)
    pi = machin_pi(prec)
    Tp = zoyaku_tableau(ps)
    Tq = zoyaku_tableau(qs)
    print("n list", ns)
    print(f"{'n':>6} {'inner digits':>14} {'outer digits':>14} {'best col digits':>16} {'inner<pi<outer?':>16}")
    for i, n in enumerate(ns):
        # compare each column that exists
        best = 0
        for col, val in enumerate(Tp[i]):
            best = max(best, count_matching_digits(val, pi))
        for col, val in enumerate(Tq[i]):
            best = max(best, count_matching_digits(val, pi))
        inn_ok = ps[i] < pi
        out_ok = qs[i] > pi
        print(
            f"{n:6d} {count_matching_digits(ps[i], pi):14d} "
            f"{count_matching_digits(qs[i], pi):14d} {best:16d} "
            f"{str(bool(inn_ok and out_ok)):>16}"
        )
    print("-- accelerated enclosure check: every tableau entry --")
    cross_below = []
    cross_above = []
    for i, n in enumerate(ns):
        for col, val in enumerate(Tp[i]):
            if val > pi:
                cross_above.append((n, col, "inner"))
        for col, val in enumerate(Tq[i]):
            if val < pi:
                cross_below.append((n, col, "outer"))
    print("inner extrapolants that crossed ABOVE pi:", cross_above if cross_above else "none")
    print("outer extrapolants that crossed BELOW pi:", cross_below if cross_below else "none")
    # width of the raw bracket vs the deepest common column at n=1024
    i_last = len(ns) - 1
    raw_width = qs[i_last] - ps[i_last]
    # deepest column present at last row
    deep_p = Tp[i_last][-1]
    deep_q = Tq[i_last][-1]
    deep_width = abs(deep_q - deep_p)
    print("raw bracket width at n=1024 (outer-inner):", f"{raw_width:.6e}")
    print("deepest-column outer-inner width:", f"{deep_width:.6e}")
    print("deepest inner digits", count_matching_digits(deep_p, pi), "outer digits", count_matching_digits(deep_q, pi))
    print("deepest inner - pi =", f"{(deep_p - pi):.6e}", "deepest outer - pi =", f"{(deep_q - pi):.6e}")
    print("signed (outer_extrapolant - pi) at n=1024 by column:")
    for col, val in enumerate(Tq[i_last]):
        print(f"  col {col}: {(val - pi):.6e}")
    print("signed (inner_extrapolant - pi) at n=1024 by column:")
    for col, val in enumerate(Tp[i_last]):
        print(f"  col {col}: {(val - pi):.6e}")

    # Aitken and Wynn on the inner doubling sequence
    section("6. Aitken / Wynn-eps vs fixed-ratio-4 on the same inner perimeters")
    # use the last three inner perimeters for one Aitken step, and full Wynn
    a, b, c = ps[-3], ps[-2], ps[-1]
    ait = aitken(a, b, c)
    print("one Aitken step on last 3 inner perimeters, digits", count_matching_digits(ait, pi))
    print("  Aitken - pi =", f"{(ait - pi):.6e}")
    print("  one zoyaku step on last two, digits", count_matching_digits(Tp[-1][1] if len(Tp[-1])>1 else ps[-1], pi))
    # The first acceleration column at the last level is Tp[-1][1]
    w = wynn_last_even(ps)
    for order, val in sorted(w.items()):
        print(f"  Wynn eps_{order} at last index: digits {count_matching_digits(val, pi)}, err {val - pi:.3e}")
    print(f"  full zoyaku corner digits {count_matching_digits(deep_p, pi)} err {deep_p - pi:.3e}")

    section("7. Wrong spectrum: 4^m on Leibniz partial sums vs 2^m vs Madhava R3")
    def leibniz(n):
        s = Fraction(0)
        for k in range(n):
            s += Fraction((-1) ** k, 2 * k + 1)
        return s

    pi4 = pi / 4
    # build partial sums at n = 8,16,32,64,128
    def frac_to_dec(fr):
        return Decimal(fr.numerator) / Decimal(fr.denominator)

    bases = [8, 16, 32, 64, 128]
    sums = [leibniz(n) for n in bases]
    T4 = zoyaku_tableau([frac_to_dec(s) for s in sums])  # 4^m, the circle / trapezoid ratio
    # 2^m Richardson: ratio (2^m) instead of 4^m, because tail ~ 1/(2n), doubling halves the error
    def richardson_ratio(vals, base):
        T = [[v] for v in vals]
        for m in range(1, len(vals)):
            ratio = base ** m
            for i in range(m, len(vals)):
                fine = T[i][m - 1]
                coarse = T[i - 1][m - 1]
                T[i].append((ratio * fine - coarse) / (ratio - 1))
        return T

    sums_d = [frac_to_dec(s) for s in sums]
    T2 = richardson_ratio(sums_d, 2)
    print(f"{'n':>6} {'raw':>12} {'4^m corner-so-far':>20} {'2^m corner-so-far':>20} {'Madhava R3':>14}")
    for i, n in enumerate(bases):
        raw = abs(sums_d[i] - pi4)
        e4 = abs(T4[i][-1] - pi4)
        e2 = abs(T2[i][-1] - pi4)
        S = sums[i]
        # next term has sign (-1)^n, and n here is the count of terms already summed
        R3 = Fraction(n * n + 1, 4 * n ** 3 + 5 * n)
        mad = frac_to_dec(S + (Fraction(-1) ** n) * R3)
        em = abs(mad - pi4)
        print(f"{n:6d} {raw:12.3e} {e4:20.3e} {e2:20.3e} {em:14.3e}")

    section("8. Singular stall vs exact zoyaku on a polynomial jet")
    # polynomial x^6 on [0,1], integral 1/7. Degree 6 => errors h^2,h^4,h^6 only.
    coeffs = [Fraction(0)] * 6 + [Fraction(1)]
    Ns = [2, 4, 8, 16]
    traps = [trap_poly(coeffs, N) for N in Ns]
    Tz = zoyaku_fraction(traps)
    target = Fraction(1, 7)
    print("∫_0^1 x^6 dx = 1/7. Trapezoid + zoyaku in exact Fraction:")
    for i, N in enumerate(Ns):
        errs = [Tz[i][c] - target for c in range(len(Tz[i]))]
        print(f"  N={N}: " + " ".join(str(e) for e in errs))
    # Steinmetz slice: ∫_{-1}^{1} 4(1-x^2) dx = 16/3.
    # Map to [0,1] by x=2u-1: dx=2 du, 1-x^2 = 1-(2u-1)^2 = 4u(1-u)
    # ∫_0^1 4*4u(1-u)*2 du = ∫_0^1 32 u(1-u) du = 32*(1/2-1/3)=32/6=16/3.
    stein_coeffs = [Fraction(0), Fraction(32), Fraction(-32)]  # 32u - 32u^2
    traps_s = [trap_poly(stein_coeffs, N) for N in Ns]
    Ts = zoyaku_fraction(traps_s)
    print("Steinmetz volume (quadratic slice, exact value 16/3) trapezoid errors:")
    for i, N in enumerate(Ns):
        errs = [Ts[i][c] - Fraction(16, 3) for c in range(len(Ts[i]))]
        print(f"  N={N}: " + " ".join(str(e) for e in errs))

    # singular sqrt
    def f_sqrt(x):
        return (Decimal(1) - x * x).sqrt() if x * x <= 1 else Decimal(0)

    def trap_decimal(f, N):
        h = Decimal(1) / Decimal(N)
        s = (f(Decimal(0)) + f(Decimal(1))) / 2
        for k in range(1, N):
            s += f(Decimal(k) * h)
        return s * h

    getcontext().prec = 50
    pi = machin_pi(50)
    pi4 = pi / 4
    Ns_s = [4, 8, 16, 32, 64, 128]
    tr_s = [trap_decimal(f_sqrt, N) for N in Ns_s]
    Tsing = zoyaku_tableau(tr_s)
    print("4^m zoyaku on trapezoids of ∫_0^1 sqrt(1-x^2) dx (branch at x=1):")
    for i, N in enumerate(Ns_s):
        errs = [abs(Tsing[i][c] - pi4) for c in range(len(Tsing[i]))]
        print(f"  N={N:4d}: " + " ".join(f"{e:.3e}" for e in errs))
    # empirical order of the RAW trapezoid
    print("raw error ratios err(N)/err(2N) (pure h^2 would give ~4):")
    for i in range(len(Ns_s) - 1):
        e1 = abs(tr_s[i] - pi4)
        e2 = abs(tr_s[i + 1] - pi4)
        print(f"  N={Ns_s[i]}->{Ns_s[i+1]}: {(e1/e2):.4f}")

    # endpoint x^{-1/3} midpoint, then exactness after t^3
    def mid_alpha(N, alpha=Fraction(1, 3)):
        # ∫_0^1 x^{-1/3} dx, midpoint, Decimal
        h = Decimal(1) / Decimal(N)
        s = Decimal(0)
        for k in range(N):
            x = (Decimal(k) + Decimal("0.5")) * h
            s += x ** (-alpha) if not isinstance(alpha, Fraction) else x ** (Decimal(-1) / Decimal(3))
        return s * h

    getcontext().prec = 40
    pi = machin_pi(40)  # keep context
    exact_sing = Decimal(3) / Decimal(2)
    print("midpoint on ∫_0^1 x^{-1/3} dx = 3/2, then 4^m zoyaku:")
    mids = [mid_alpha(N) for N in Ns_s]
    Tm = zoyaku_tableau(mids)
    for i, N in enumerate(Ns_s):
        errs = [abs(Tm[i][c] - exact_sing) for c in range(len(Tm[i]))]
        print(f"  N={N:4d}: " + " ".join(f"{e:.3e}" for e in errs))
    print("raw midpoint ratios (h^{2/3}-class, not 4):")
    for i in range(len(Ns_s) - 1):
        e1 = abs(mids[i] - exact_sing)
        e2 = abs(mids[i + 1] - exact_sing)
        print(f"  N={Ns_s[i]}->{Ns_s[i+1]}: {(e1/e2):.4f}")
    # after x=t^3, integrand 3t on [0,1], trapezoid exact
    lin = [Fraction(0), Fraction(3)]
    traps_lin = [trap_poly(lin, N) for N in (1, 2, 4)]
    print("after x=t^3 the integral is ∫_0^1 3t dt, trapezoid values", traps_lin, "target", Fraction(3, 2))

    section("9. Wada binomial tail for ∫ sqrt(1-x^2), slow endpoint")
    pi = machin_pi(40)
    pi4 = pi / 4
    print("binomial partial integrals of sqrt(1-x^2) on [0,1] vs pi/4:")
    for K in (5, 10, 20, 40, 80):
        s = frac_to_dec(sqrt_series_partial_integral(K))
        print(f"  K={K:3d}: err {abs(s - pi4):.3e}")

    section("10. (arcsin sqrt x)^2 coefficients vs the double-factorial formula")
    cs = asin_coeffs(14)
    sq = cauchy_square(cs)
    mismatches = []
    ratios = []
    for n in range(12):
        claim = claimed_arcsin_sq_coeff(n)
        if sq[n] != claim:
            mismatches.append((n, sq[n], claim))
        if n >= 1:
            ratios.append((n, sq[n] / sq[n - 1]))
    print("Cauchy square of asin coeffs vs (2n)!!^2/(2n+2)! * 4^n mismatches:", mismatches if mismatches else "none")
    print("exact step ratios a_n/a_{n-1}:")
    for n, r in ratios:
        # compare to 8 n^2 / ((2n+1)(n+1)) ? let's just print and test a few closed forms
        print(f"  n={n}: {r}")
    # Fit against Takebe's printed multiplier indexed at i=n
    print("comparison of a_n/a_{n-1} with candidate closed forms:")
    for n, r in ratios:
        c1 = Fraction(8 * n * n, (2 * n + 1) * (n + 1))
        c2 = Fraction(8 * n * n, (2 * n + 1) * (n + 1) * 1)  # placeholder
        # from earlier derivation a_{n}/a_{n-1} = 8 n^2 / ((2n+1)(n+1))? let the print decide
        c_takebe_i = takebe_step_ratio_from_text(n)  # 2 n^2 / ((2n+1)(n+1))
        print(
            f"  n={n}: ratio={r} takebe_Q/P(i=n)={c_takebe_i} "
            f"4*takebe={4*c_takebe_i} equal_takebe={r==c_takebe_i} equal_4takebe={r==4*c_takebe_i}"
        )

    section("11. Rational-ratio annihilator: arcsin-sq coeffs vs Somos-4")
    # Ground-truth coefficients are the Cauchy square, not the claimed closed form.
    coeff_seq = list(sq) + [Fraction(0)] * 4
    rank_arc = ratio_annihilator_minor(coeff_seq, deg=2, start=1, rows=8)
    print(f"arcsin-sq coeff ratio model deg<=2: matrix 8 x 6 rank {rank_arc} (kernel if rank<6)")
    som = somos4(18)
    print("Somos-4:", som)
    # integrity
    ok_som = True
    for m in range(4, len(som)):
        # 0-based m is a_{m+1}. Check a[m]*a[m-4] == a[m-1]*a[m-3] + a[m-2]^2
        if som[m] * som[m - 4] != som[m - 1] * som[m - 3] + som[m - 2] ** 2:
            ok_som = False
    print("Somos-4 Ptolemy identity through a_18:", ok_som)
    rank_som = ratio_annihilator_minor(som, deg=2, start=4, rows=8)
    rank_som3 = ratio_annihilator_minor(som, deg=3, start=4, rows=10)
    print(f"Somos-4 ratio model deg<=2: 8x6 rank {rank_som} (full 6 => no rational ratio of deg<=2)")
    print(f"Somos-4 ratio model deg<=3: 10x8 rank {rank_som3} (full 8 => no rational ratio of deg<=3)")
    # Ising K4 coefficient list is finite; report ratios only
    u = Fraction(1, 2)
    pal = [Fraction(1), 4 * u ** 3, 6 * u ** 4, 4 * u ** 3, Fraction(1)]
    print("K4 Lee-Yang coeffs at u=1/2:", [str(c) for c in pal], "palindrome", pal == pal[::-1])
    print("finite length", len(pal), ": an order-1 rational-ratio model is an interpolation on 4 ratios, not a series discovery")


if __name__ == "__main__":
    main()
