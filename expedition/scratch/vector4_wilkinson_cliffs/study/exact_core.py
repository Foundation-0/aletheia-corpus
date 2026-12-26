"""Zero-float exact oracles over Q for the Vector 4 binary64 cliff atlas.

Standard library only. No float literal, no float() call and no math module is
used anywhere in this file; every quantity is an int or a fractions.Fraction.

Oracles
  det_bareiss(A)            integer Bareiss determinant with row pivoting
  det_fraction_lu(M)        Fraction Gaussian elimination, largest-pivot rule
  inertia_jacobi(A)         signs of leading principal minors (Jacobi rule),
                            None when a leading minor vanishes
  inertia_ldl(M)            Fraction congruence with 1x1 / 2x2 pivots
  charpoly_fl(A)            Faddeev-LeVerrier over Z (exact integer division)
  inertia_descartes(c)      inertia of a real-rooted polynomial by sign changes
  sigma_min_bracket(M, b)   dyadic bracket of min |eigenvalue| of symmetric M
"""
from fractions import Fraction

U64 = Fraction(1, 2 ** 53)  # unit roundoff of IEEE-754 binary64 (round to nearest)


class OracleDisagreement(Exception):
    pass


# --------------------------------------------------------------------------
# dyadic encoding of binary64 data (exact, no float involved)
# --------------------------------------------------------------------------
def parse_hex_float(s):
    """Exact Fraction of a Python float.hex() string such as '-0x1.8p+3'."""
    t = s.strip()
    sign = 1
    if t[0] in "+-":
        sign = -1 if t[0] == "-" else 1
        t = t[1:]
    if not t.startswith("0x"):
        raise ValueError("not a hex float: " + s)
    t = t[2:]
    mant, _, exp = t.partition("p")
    if not exp:
        raise ValueError("missing exponent: " + s)
    whole, _, frac = mant.partition(".")
    digits = whole + frac
    num = int(digits, 16)
    e = int(exp) - 4 * len(frac)
    if e >= 0:
        return Fraction(sign * num * (2 ** e))
    return Fraction(sign * num, 2 ** (-e))


def is_binary64(x):
    """True iff Fraction x is exactly a finite normal-or-subnormal binary64 value."""
    if x == 0:
        return True
    q = abs(x)
    num, den = q.numerator, q.denominator
    if den & (den - 1):
        return False
    k = den.bit_length() - 1  # q = num * 2^-k with num odd when k > 0
    if k == 0:
        tz = (num & -num).bit_length() - 1
        num >>= tz
        k = -tz
    if num.bit_length() > 53:
        return False
    e_top = num.bit_length() - 1 - k  # exponent of the leading bit
    return e_top <= 1023 and k <= 1074


def binary64_bits(x):
    """IEEE-754 binary64 bit pattern (as an int) of a Fraction that is exactly a
    finite binary64 value; zero maps to +0. Integer arithmetic only."""
    x = Fraction(x)
    if not is_binary64(x):
        raise ValueError("not a binary64 value")
    if x == 0:
        return 0
    sgn = 1 if x < 0 else 0
    q = -x if sgn else x
    e = q.numerator.bit_length() - q.denominator.bit_length()
    if Fraction(2) ** e > q:
        e -= 1
    elif Fraction(2) ** (e + 1) <= q:
        e += 1
    if e < -1022:  # subnormal
        mant = q * Fraction(2) ** 1074
        return (sgn << 63) | int(mant)
    mant = q / Fraction(2) ** e * 2 ** 52 - 2 ** 52
    return (sgn << 63) | ((e + 1023) << 52) | int(mant)


def binary64_digest(M):
    """SHA-256 of the row-major little-endian binary64 bytes of matrix M (or vector)."""
    import hashlib
    h = hashlib.sha256()
    rows = M if (M and isinstance(M[0], list)) else [M]
    for row in rows:
        for x in row:
            h.update(binary64_bits(x).to_bytes(8, "little"))
    return h.hexdigest()


def to_int_matrix(M):
    """Return (A, D) with A integer and M = A / D, D a positive integer."""
    D = 1
    for row in M:
        for x in row:
            d = Fraction(x).denominator
            D = D * d // gcd(D, d)
    A = [[int(Fraction(x) * D) for x in row] for row in M]
    return A, D


def to_int_rows(M):
    """Integer matrix whose rows are positive multiples of the rows of M (det sign kept)."""
    out = []
    for row in M:
        D = 1
        for x in row:
            d = Fraction(x).denominator
            D = D * d // gcd(D, d)
        out.append([int(Fraction(x) * D) for x in row])
    return out


def congruence_int(M):
    """Integer matrix S M S with S positive diagonal (inertia kept), symmetric M."""
    n = len(M)
    d = []
    for row in M:
        D = 1
        for x in row:
            den = Fraction(x).denominator
            D = D * den // gcd(D, den)
        d.append(D)
    return [[Fraction(M[i][j]) * d[i] * d[j] for j in range(n)] for i in range(n)]


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def encode_matrix(M):
    """JSON-safe exact encoding {'den': D, 'int': [[...]]} with entries as decimal strings."""
    A, D = to_int_matrix(M)
    return {"den": str(D), "int": [[str(v) for v in row] for row in A]}


def decode_matrix(obj):
    D = int(obj["den"])
    if D <= 0:
        raise ValueError("bad denominator")
    return [[Fraction(int(v), D) for v in row] for row in obj["int"]]


# --------------------------------------------------------------------------
# determinants
# --------------------------------------------------------------------------
def det_bareiss(A):
    """Exact determinant of an integer matrix (fraction-free, row pivoting)."""
    n = len(A)
    a = [list(r) for r in A]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            p = next((i for i in range(k + 1, n) if a[i][k] != 0), None)
            if p is None:
                return 0
            a[k], a[p] = a[p], a[k]
            sign = -sign
        akk = a[k][k]
        rk = a[k]
        for i in range(k + 1, n):
            ri = a[i]
            aik = ri[k]
            for j in range(k + 1, n):
                ri[j] = (akk * ri[j] - aik * rk[j]) // prev
            ri[k] = 0
        prev = akk
    return sign * a[n - 1][n - 1]


def det_fraction_lu(M):
    """Exact determinant by Fraction elimination with the largest-|pivot| rule."""
    n = len(M)
    a = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for k in range(n):
        p = max(range(k, n), key=lambda i: abs(a[i][k]))
        if a[p][k] == 0:
            return Fraction(0)
        if p != k:
            a[k], a[p] = a[p], a[k]
            det = -det
        piv = a[k][k]
        det *= piv
        for i in range(k + 1, n):
            f = a[i][k] / piv
            if f:
                ri, rk = a[i], a[k]
                for j in range(k + 1, n):
                    ri[j] -= f * rk[j]
    return det


def sign(x):
    return (x > 0) - (x < 0)


def det_sign(M, second_oracle=True):
    """Sign of det(M) from two independent exact oracles; raise on disagreement."""
    s1 = sign(det_bareiss(to_int_rows(M)))
    if not second_oracle:
        return s1
    s2 = sign(det_fraction_lu(M))
    if s1 != s2:
        raise OracleDisagreement("det sign: bareiss %d vs fraction-lu %d" % (s1, s2))
    return s1


# --------------------------------------------------------------------------
# inertia of symmetric matrices
# --------------------------------------------------------------------------
def leading_minors(A):
    """Leading principal minors D_1..D_n of an integer matrix by Bareiss without
    pivoting. Returns None if some D_k (k < n) vanishes."""
    n = len(A)
    a = [list(r) for r in A]
    prev = 1
    minors = []
    for k in range(n):
        akk = a[k][k]
        minors.append(akk)
        if k == n - 1:
            break
        if akk == 0:
            return None
        rk = a[k]
        for i in range(k + 1, n):
            ri = a[i]
            aik = ri[k]
            for j in range(k + 1, n):
                ri[j] = (akk * ri[j] - aik * rk[j]) // prev
            ri[k] = 0
        prev = akk
    return minors


def inertia_jacobi(M):
    """(n+, n0, n-) by Jacobi's rule on leading principal minors; None if not applicable."""
    A = [[int(x) for x in row] for row in congruence_int(M)]
    n = len(A)
    minors = leading_minors(A)
    if minors is None:
        return None
    if minors[-1] == 0:
        # D_1..D_{n-1} nonzero and D_n = 0: rank n-1, sign changes among D_0..D_{n-1}
        seq = [1] + minors[:-1]
        neg = sum(1 for i in range(len(seq) - 1) if sign(seq[i]) != sign(seq[i + 1]))
        return (n - 1 - neg, 1, neg)
    seq = [1] + minors
    neg = sum(1 for i in range(n) if sign(seq[i]) != sign(seq[i + 1]))
    return (n - neg, 0, neg)


def inertia_ldl(M):
    """(n+, n0, n-) by exact symmetric congruence with 1x1 and 2x2 pivots over Fraction."""
    n = len(M)
    a = [[Fraction(x) for x in row] for row in M]
    for i in range(n):
        for j in range(i):
            if a[i][j] != a[j][i]:
                raise ValueError("matrix is not symmetric")
    idx = list(range(n))
    pos = neg = 0
    while idx:
        # 1x1 pivot: any nonzero diagonal (largest magnitude for smaller growth)
        k = max(idx, key=lambda i: abs(a[i][i]))
        if a[k][k] != 0:
            piv = a[k][k]
            if piv > 0:
                pos += 1
            else:
                neg += 1
            rest = [i for i in idx if i != k]
            rk = a[k]
            for i in rest:
                f = rk[i] / piv
                if f:
                    ri = a[i]
                    for j in rest:
                        ri[j] -= f * rk[j]
            idx = rest
            continue
        # all remaining diagonal entries vanish; look for a nonzero off-diagonal
        pair = next(((i, j) for i in idx for j in idx if i < j and a[i][j] != 0), None)
        if pair is None:
            break  # remaining block is zero
        i0, j0 = pair
        b = a[i0][j0]
        # 2x2 block [[0, b], [b, 0]] has eigenvalues +|b|, -|b|
        pos += 1
        neg += 1
        rest = [i for i in idx if i not in (i0, j0)]
        # eliminate with inverse [[0, 1/b], [1/b, 0]]
        for i in rest:
            ui, vi = a[i][i0], a[i][j0]
            if ui == 0 and vi == 0:
                continue
            for j in rest:
                uj, vj = a[i0][j], a[j0][j]
                a[i][j] -= (ui * vj + vi * uj) / b
        idx = rest
    zero = n - pos - neg
    return (pos, zero, neg)


def charpoly_fl(A):
    """Characteristic polynomial det(xI - A) of integer A by Faddeev-LeVerrier.
    Returns integer coefficients [c_0 = 1, c_1, ..., c_n] of x^n + c_1 x^{n-1} + ..."""
    n = len(A)
    Mk = [[0] * n for _ in range(n)]
    coeffs = [1]
    c = 1
    for k in range(1, n + 1):
        # M_k = A M_{k-1} + c_{k-1} I
        if k == 1:
            Mk = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        else:
            AM = [[sum(A[i][t] * Mk[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
            for i in range(n):
                AM[i][i] += c
            Mk = AM
        tr = sum(sum(A[i][t] * Mk[t][i] for t in range(n)) for i in range(n))
        if tr % k:
            raise OracleDisagreement("Faddeev-LeVerrier division not exact")
        c = -(tr // k)
        coeffs.append(c)
    return coeffs


def inertia_descartes(coeffs):
    """Inertia (n+, n0, n-) of the roots of a real-rooted monic polynomial
    x^n + c_1 x^{n-1} + ... + c_n, by Descartes' rule (exact for real-rooted)."""
    n = len(coeffs) - 1
    zero = 0
    while zero < n and coeffs[n - zero] == 0:
        zero += 1
    core = coeffs[: n - zero + 1]
    nz = [c for c in core if c != 0]
    pos = sum(1 for i in range(len(nz) - 1) if sign(nz[i]) != sign(nz[i + 1]))
    # p(-x): coefficient of x^{m-i} gets (-1)^{m-i}
    m = len(core) - 1
    alt = [c * (-1) ** (m - i) for i, c in enumerate(core)]
    nz2 = [c for c in alt if c != 0]
    neg = sum(1 for i in range(len(nz2) - 1) if sign(nz2[i]) != sign(nz2[i + 1]))
    if pos + neg + zero != n:
        raise OracleDisagreement("Descartes counts do not sum to n (not real-rooted?)")
    return (pos, zero, neg)


def inertia(M, third_oracle_max_n=0):
    """Exact inertia from two independent oracles (Jacobi minors when applicable,
    Fraction LDL always), plus Faddeev-LeVerrier/Descartes when n is small."""
    r_ldl = inertia_ldl(M)
    r_jac = inertia_jacobi(M)
    if r_jac is not None and r_jac != r_ldl:
        raise OracleDisagreement("inertia: jacobi %r vs ldl %r" % (r_jac, r_ldl))
    if len(M) <= third_oracle_max_n:
        A, _ = to_int_matrix(M)
        r_fl = inertia_descartes(charpoly_fl(A))
        if r_fl != r_ldl:
            raise OracleDisagreement("inertia: faddeev-leverrier %r vs ldl %r" % (r_fl, r_ldl))
    return r_ldl


def inertia_fast(M):
    """Jacobi rule when applicable (integer Bareiss), else Fraction LDL."""
    r = inertia_jacobi(M)
    return r if r is not None else inertia_ldl(M)


# --------------------------------------------------------------------------
# exact spectral brackets
# --------------------------------------------------------------------------
def shifted(M, mu):
    n = len(M)
    return [[(M[i][j] - mu) if i == j else M[i][j] for j in range(n)] for i in range(n)]


def count_below(M, mu):
    """Number of eigenvalues of symmetric M strictly below mu."""
    return inertia_fast(shifted(M, mu))[2]


def count_open_band(M, mu):
    """Number of eigenvalues of symmetric M in the open interval (-mu, mu), mu > 0."""
    below_hi = count_below(M, mu)
    p, z, n = inertia_fast(shifted(M, -mu))
    return below_hi - (n + z)


def frob2(M):
    return sum(Fraction(x) * Fraction(x) for row in M for x in row)


def sigma_min_bracket(M, mant_bits=12, lo_exp=-400, hi_exp=200):
    """Dyadic bracket (lo, hi] with lo < min|lambda_i(M)| <= hi for symmetric M.
    Returns (0, 0) if M is singular. Uses only exact inertia counts."""
    if inertia_fast(M)[1] > 0:
        return (Fraction(0), Fraction(0))
    # exponent search: find e with sigma_min in [2^e, 2^{e+1})
    lo, hi = lo_exp, hi_exp
    if count_open_band(M, Fraction(2) ** hi) == 0:
        raise ValueError("spectrum beyond search range")
    if count_open_band(M, Fraction(2) ** lo) > 0:
        return (Fraction(0), Fraction(2) ** lo)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if count_open_band(M, Fraction(2) ** mid) > 0:
            hi = mid
        else:
            lo = mid
    a, b = Fraction(2) ** lo, Fraction(2) ** hi  # sigma in [a, b)
    for _ in range(mant_bits):
        mid = (a + b) / 2
        if count_open_band(M, mid) > 0:
            b = mid
        else:
            a = mid
    # count_open_band(M, a) == 0 so sigma >= a; count_open_band(M, b) > 0 so sigma < b
    return (a, b)


def fmt_sci(x, digits=4):
    """Decimal scientific string of a Fraction, computed with integers only."""
    x = Fraction(x)
    if x == 0:
        return "0"
    s = "-" if x < 0 else ""
    x = abs(x)
    e = len(str(x.numerator)) - len(str(x.denominator))
    while x >= Fraction(10) ** (e + 1):
        e += 1
    while x < Fraction(10) ** e:
        e -= 1
    scaled = x / Fraction(10) ** e * 10 ** (digits - 1)
    m = (scaled.numerator * 2 + scaled.denominator) // (2 * scaled.denominator)
    if m >= 10 ** digits:
        m //= 10
        e += 1
    ms = str(m)
    return "%s%s.%se%+d" % (s, ms[0], ms[1:], e)
