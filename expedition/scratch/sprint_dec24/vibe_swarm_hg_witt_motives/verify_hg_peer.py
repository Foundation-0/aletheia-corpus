# verify_hg_peer.py
# Independent exact-arithmetic peer battery for the Hodge-Grothendieck
# Witt-motive swarm. Written by flash-hg-verify. The sealed primary
# verify_hg_witt_motives.py belongs to astra-hg-prover and is not touched
# here; this file is the independent parity run requested on the board.
# Arithmetic uses only stdlib int and Fraction. No decimal arithmetic
# appears anywhere in this file. Every check goes through check() with a
# name; there are no bare certification statements. Output is fully
# deterministic: sorted iteration, no clock reads, no entropy sources.

from fractions import Fraction
from itertools import combinations
import hashlib

RESULTS = []
AUDIT = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok), str(detail)))
    return bool(ok)


def info(line):
    print("INFO " + line)


def fdiv(a, b):
    return a * (Fraction(b) ** -1)


# ---------- basic integer helpers ----------

def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def binom(n, k):
    if k < 0 or k > n:
        return 0
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r


def isqrt(n):
    if n < 0:
        raise ValueError("negative input")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def primes_upto(n):
    if n < 2:
        return []
    sieve = [True] * (n + 1)
    sieve[0] = False
    sieve[1] = False
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i in range(2, n + 1) if sieve[i]]


def mul_order(a, m):
    a = a % m
    x = a
    k = 1
    while x != 1:
        x = (x * a) % m
        k += 1
        if k > m:
            raise ValueError("order not found")
    return k


def digit_sum(n, p):
    s = 0
    while n > 0:
        s += n % p
        n = n // p
    return s


# ---------- integer polynomials, low to high coefficient order ----------

def poly_trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_mul(a, b):
    if a == [0] or b == [0]:
        return [0]
    r = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    r[i + j] += ai * bj
    return poly_trim(r)


def poly_divmod(a, b):
    a = poly_trim(a[:])
    b = poly_trim(b[:])
    db = len(b) - 1
    if db < 1 or b[db] != 1:
        raise ValueError("divisor must be monic of positive degree")
    if len(a) <= db:
        return [0], a
    q = [0] * (len(a) - db)
    r = a
    while len(r) > db:
        coef = r[-1]
        shift = len(r) - 1 - db
        q[shift] = coef
        for i in range(db + 1):
            r[shift + i] -= coef * b[i]
        poly_trim(r)
    return poly_trim(q), r


def poly_mod_fp(a, m, p):
    r = [x % p for x in a]
    dm = len(m) - 1
    while len(r) > dm:
        coef = r[-1] % p
        shift = len(r) - 1 - dm
        if coef:
            for i in range(dm + 1):
                r[shift + i] = (r[shift + i] - coef * m[i]) % p
        while len(r) > 1 and r[-1] == 0:
            r.pop()
        if r == [0]:
            break
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return r


_CYCLO_CACHE = {}


def cyclotomic(d):
    if d in _CYCLO_CACHE:
        return _CYCLO_CACHE[d]
    if d == 1:
        r = [-1, 1]
    else:
        num = [0] * (d + 1)
        num[0] = -1
        num[d] = 1
        denom = [1]
        k = 1
        while k < d:
            if d % k == 0:
                denom = poly_mul(denom, cyclotomic(k))
            k += 1
        q, rem = poly_divmod(num, denom)
        if rem != [0]:
            raise ValueError("cyclotomic division failed")
        r = q
    _CYCLO_CACHE[d] = r
    return r


# ---------- the ring Z[zeta_d] in the power basis ----------

class Cyclo:
    def __init__(self, d):
        self.d = d
        self.phi_poly = cyclotomic(d)
        self.deg = len(self.phi_poly) - 1
        self.zpow = []
        if self.deg == 1:
            zeta = (-1,)
        else:
            zeta = tuple([0, 1] + [0] * (self.deg - 2))
        cur = tuple([1] + [0] * (self.deg - 1))
        self.zpow.append(cur)
        for _ in range(1, d):
            cur = self.mul_vec(cur, zeta)
            self.zpow.append(cur)

    def mul_vec(self, a, b):
        r = poly_mul(list(a), list(b))
        q, rem = poly_divmod(r, self.phi_poly)
        out = [0] * self.deg
        for i in range(len(rem)):
            out[i] = rem[i]
        return tuple(out)

    def add_vec(self, a, b):
        return tuple(x + y for x, y in zip(a, b))

    def conj_vec(self, a):
        out = [0] * self.deg
        dm1 = self.d - 1
        for i, c in enumerate(a):
            if c:
                zp = self.zpow[(i * dm1) % self.d]
                for j in range(self.deg):
                    out[j] += c * zp[j]
        return tuple(out)

    def pow_vec(self, a, e):
        r = self.zpow[0]
        base = a
        while e > 0:
            if e & 1:
                r = self.mul_vec(r, base)
            base = self.mul_vec(base, base)
            e >>= 1
        return r

    def is_int_vec(self, a):
        return all(x == 0 for x in a[1:])

    def int_of_vec(self, a):
        if not self.is_int_vec(a):
            raise ValueError("not an integer vector")
        return a[0]


# ---------- finite fields F_{p^f} with exact integer arithmetic ----------

class FQ:
    def __init__(self, p, f):
        self.p = p
        self.f = f
        self.q = p ** f
        self.mod = self._find_irreducible()
        self._build_tables()

    def _find_irreducible(self):
        p, f = self.p, self.f
        if f == 1:
            return [0, 1]
        coeffs = [0] * f
        while True:
            poly = coeffs + [1]
            if self._is_irreducible(poly):
                return poly
            i = 0
            while i < f:
                coeffs[i] += 1
                if coeffs[i] < p:
                    break
                coeffs[i] = 0
                i += 1
            if i == f:
                raise ValueError("no irreducible poly found")

    def _is_irreducible(self, poly):
        f = self.f
        p = self.p
        for deg in range(1, f // 2 + 1):
            coeffs = [0] * deg
            while True:
                g = coeffs + [1]
                if poly_mod_fp(poly, g, p) == [0]:
                    return False
                i = 0
                while i < deg:
                    coeffs[i] += 1
                    if coeffs[i] < p:
                        break
                    coeffs[i] = 0
                    i += 1
                if i == deg:
                    break
        return True

    def _decode(self, e):
        ds = []
        for _ in range(self.f):
            ds.append(e % self.p)
            e = e // self.p
        return ds

    def _encode(self, ds):
        e = 0
        for c in reversed(ds):
            e = e * self.p + c
        return e

    def _mul_raw(self, a, b):
        if a == 0 or b == 0:
            return 0
        p, f = self.p, self.f
        da = self._decode(a)
        db = self._decode(b)
        tmp = [0] * (2 * f - 1)
        for i in range(f):
            if da[i]:
                for j in range(f):
                    if db[j]:
                        tmp[i + j] = (tmp[i + j] + da[i] * db[j]) % p
        m = self.mod
        for k in range(2 * f - 2, f - 1, -1):
            coef = tmp[k] % p
            if coef:
                shift = k - f
                for i in range(f + 1):
                    tmp[shift + i] = (tmp[shift + i] - coef * m[i]) % p
        return self._encode(tmp[:f])

    def _pow_raw(self, a, e):
        result = 1
        base = a
        while e > 0:
            if e & 1:
                result = self._mul_raw(result, base)
            base = self._mul_raw(base, base)
            e >>= 1
        return result

    def _find_generator(self):
        q = self.q
        n = q - 1
        divs = []
        m = n
        r = 2
        while r * r <= m:
            if m % r == 0:
                divs.append(r)
                while m % r == 0:
                    m = m // r
            r += 1
        if m > 1:
            divs.append(m)
        for cand in range(1, q):
            ok = True
            for r in divs:
                if self._pow_raw(cand, n // r) == 1:
                    ok = False
                    break
            if ok:
                return cand
        raise ValueError("no generator found")

    def _build_tables(self):
        q = self.q
        gen = self._find_generator()
        self.gen = gen
        self.exp = [1]
        cur = 1
        for _ in range(1, q - 1):
            cur = self._mul_raw(cur, gen)
            self.exp.append(cur)
        self.log = [0] * q
        for i, e in enumerate(self.exp):
            self.log[e] = i
        self.digs = [tuple(self._decode(e)) for e in range(q)]
        self.ppow = [self.p ** i for i in range(self.f)]

    def add(self, a, b):
        da = self.digs[a]
        db = self.digs[b]
        p = self.p
        return self._encode([(x + y) % p for x, y in zip(da, db)])

    def neg(self, a):
        p = self.p
        return self._encode([(p - x) % p for x in self.digs[a]])

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        return self.exp[(self.log[a] + self.log[b]) % (self.q - 1)]

    def pow(self, a, e):
        if a == 0:
            return 0 if e > 0 else 1
        return self.exp[(self.log[a] * e) % (self.q - 1)]


# ---------- Fermat hypersurface utilities ----------

def enum_tuples(d, n):
    m = n + 2
    out = []
    cur = [0] * m

    def rec(i, s):
        if i == m:
            if s % d == 0:
                out.append(tuple(cur))
            return
        for a in range(1, d):
            cur[i] = a
            rec(i + 1, s + a)
        cur[i] = 0

    rec(0, 0)
    return out


def orbit_decompose(T, p, d):
    seen = set()
    orbits = []
    for a in T:
        if a in seen:
            continue
        orb = []
        cur = a
        while cur not in seen:
            seen.add(cur)
            orb.append(cur)
            cur = tuple((p * x) % d for x in cur)
        orbits.append(orb)
    return orbits


def stickelberger_ordJ(T, p, d, f, q):
    c = (q - 1) // d
    ordJ = {}
    div_ok = True
    for a in T:
        num = 0
        for ai in a:
            num += digit_sum(ai * c, p)
        if num % (p - 1) != 0:
            div_ok = False
        ordJ[a] = num // (p - 1) - f
        AUDIT.append(ordJ[a])
    return ordJ, div_ok


def count_fermat_projective(F, n, d):
    q = F.q
    m = n + 2
    powd = [F.pow(e, d) for e in range(q)]
    negcount = [0] * q
    for e in range(q):
        negcount[powd[e]] += 1
    total = 0

    def rec_free(pos, acc):
        nonlocal total
        if pos == m - 1:
            total += negcount[F.neg(acc)]
            return
        for v in range(q):
            rec_free(pos + 1, F.add(acc, powd[v]))

    def rec(pos, acc):
        nonlocal total
        if pos >= m:
            return
        if pos == m - 1:
            if F.add(acc, powd[1]) == 0:
                total += 1
            return
        rec_free(pos + 1, F.add(acc, powd[1]))
        rec(pos + 1, acc)

    rec(0, 0)
    return total


def middle_trace_from_count(F, n, count):
    q = F.q
    s = 0
    k = 0
    while k <= 2 * n:
        if k % 2 == 0 and k != n:
            s += q ** (k // 2)
        k += 1
    sign = -1 if n % 2 == 1 else 1
    return sign * (count - s)


def jacobi_all(F, d, n, cyc):
    q = F.q
    m = n + 2
    log = F.log
    zpow = cyc.zpow
    deg = cyc.deg
    T = enum_tuples(d, n)
    nonzero = list(range(1, q))
    results = {}
    for a in T:
        acc = [0] * deg

        def rec(i, s, e):
            if i == m - 1:
                last = F.sub(1, s)
                if last == 0:
                    return
                ee = (e + a[i] * log[last]) % d
                zp = zpow[ee]
                for j in range(deg):
                    acc[j] += zp[j]
                return
            ai = a[i]
            for v in nonzero:
                rec(i + 1, F.add(s, v), (e + ai * log[v]) % d)

        rec(0, 0, 0)
        results[a] = tuple(acc)
    return T, results


def phi_factors_mod_p(d, p, f):
    phi = cyclotomic(d)
    phimod = [c % p for c in phi]
    factors = []
    coeffs = [0] * f
    while True:
        g = coeffs + [1]
        if poly_mod_fp(phimod, g, p) == [0]:
            factors.append(g)
        i = 0
        while i < f:
            coeffs[i] += 1
            if coeffs[i] < p:
                break
            coeffs[i] = 0
            i += 1
        if i == f:
            break
    return factors


def find_roots(g, F):
    roots = []
    for e in range(F.q):
        acc = 0
        power = 1
        for c in g:
            acc = F.add(acc, F.mul(c % F.p, power))
            power = F.mul(power, e)
        if acc == 0:
            roots.append(e)
    return roots


# ---------- part A: grid of Fermat Newton versus Hodge polygons ----------

def run_combo(p, d, n, bprim, holder):
    tag = (p, d, n)
    holder["combos"] += 1
    f = mul_order(p, d)
    q = p ** f
    T = enum_tuples(d, n)
    check("A1.tuple_count_matches_betti", len(T) == bprim, tag)
    if len(T) != bprim or len(T) == 0:
        return
    hodge = {}
    range_ok = True
    for a in T:
        s = sum(a)
        qh = s // d - 1
        ph = n - qh
        if s % d != 0 or qh < 0 or qh > n:
            range_ok = False
            continue
        hodge[(ph, qh)] = hodge.get((ph, qh), 0) + 1
    check("A1b.hodge_type_range", range_ok, tag)
    sym_ok = all(hodge.get((ph, qh), 0) == hodge.get((qh, ph), 0)
                 for (ph, qh) in list(hodge.keys()))
    check("A2.hodge_symmetry", sym_ok, tag)
    check("A3.hodge_total", sum(hodge.values()) == len(T), tag)
    ordJ, div_ok = stickelberger_ordJ(T, p, d, f, q)
    check("A4.stickelberger_integrality", div_ok, tag)
    check("A6.ord_range", all(0 <= ordJ[a] <= f * n for a in T), tag)
    neg_ok = True
    for a in T:
        na = tuple(d - x for x in a)
        if na not in ordJ or ordJ[a] + ordJ[na] != f * n:
            neg_ok = False
            break
    check("A7.ord_negation_symmetry", neg_ok, tag)
    tot = sum(ordJ.values())
    check("A5.sum_rule", 2 * tot == f * n * len(T), tag)
    orbits = orbit_decompose(T, p, d)
    newton = []
    for orb in orbits:
        slope = Fraction(ordJ[orb[0]], f)
        for _ in orb:
            newton.append(slope)
            AUDIT.append(slope)
    hodge_slopes = []
    for key in sorted(hodge.keys()):
        for _ in range(hodge[key]):
            hodge_slopes.append(Fraction(key[0]))
    bn = len(T) + (1 if n % 2 == 0 else 0)
    if n % 2 == 0:
        newton.append(Fraction(n, 2))
        hodge_slopes.append(Fraction(n, 2))
        AUDIT.append(Fraction(n, 2))
    check("A9a.lengths", len(newton) == bn and len(hodge_slopes) == bn, tag)
    ns = sorted(newton)
    hs = sorted(hodge_slopes)
    cn = Fraction(0)
    ch = Fraction(0)
    above = True
    gap = Fraction(0)
    for i in range(len(ns)):
        cn += ns[i]
        ch += hs[i]
        if cn < ch:
            above = False
        if cn - ch > gap:
            gap = cn - ch
    check("A8.newton_above_hodge", above, tag)
    check("A9.endpoints", cn == ch and cn == Fraction(n * bn, 2), tag)
    check("A10.newton_symmetry", ns == sorted(Fraction(n) - s for s in ns), tag)
    ordinary = (ns == hs)
    newton_straight = all(s == Fraction(n, 2) for s in ns)
    hodge_straight = all(s == Fraction(n, 2) for s in hs)
    if bn > 0:
        if hodge_straight:
            holder["degenerate"] += 1
            check("A12b.degenerate_straight_hodge",
                  ordinary and newton_straight, tag)
        else:
            if ordinary:
                holder["ordinary"] += 1
            else:
                holder["nonordinary"] += 1
                holder["nonord_tags"].append(tag)
            if newton_straight:
                holder["supersingular"] += 1
                holder["sup_tags"].append(tag)
            shioda = any(pow(p, m, d) == d - 1 for m in range(1, f + 1))
            check("A12.shioda_crosscheck", shioda == newton_straight, tag)
    if gap > holder["max_gap"]:
        holder["max_gap"] = gap
    check("A16.gap_positive_iff_nonordinary", (gap > 0) == (not ordinary), tag)


def run_grid():
    holder = {"combos": 0, "skipped": 0, "ordinary": 0, "nonordinary": 0,
              "supersingular": 0, "degenerate": 0, "sup_tags": [],
              "nonord_tags": [], "max_gap": Fraction(0)}
    for p in primes_upto(31):
        for d in range(2, 9):
            if gcd(p, d) != 1:
                continue
            for n in (1, 2, 3):
                num = (d - 1) ** (n + 2) + ((-1) ** n) * (d - 1)
                if num % d != 0:
                    check("A0.betti_divisibility", False, (p, d, n))
                    continue
                bprim = num // d
                raw = (d - 1) ** (n + 2)
                if bprim > 2000 or raw > 20000:
                    holder["skipped"] += 1
                    continue
                run_combo(p, d, n, bprim, holder)
    info("grid combos=%d skipped=%d ordinary=%d nonordinary=%d supersingular=%d degenerate=%d"
         % (holder["combos"], holder["skipped"], holder["ordinary"],
            holder["nonordinary"], holder["supersingular"], holder["degenerate"]))
    info("grid max_slope_gap=%s" % holder["max_gap"])
    info("grid supersingular_tags=%s" % holder["sup_tags"][:30])
    info("grid nonordinary_tags=%s" % holder["nonord_tags"][:30])


def run_elliptic_crosscheck():
    cnt_p = 0
    sup_ps = []
    for p in primes_upto(97):
        if p < 5 or p == 3:
            continue
        d = 3
        f = mul_order(p, d)
        q = p ** f
        T = [(1, 1, 1), (2, 2, 2)]
        ordJ, div_ok = stickelberger_ordJ(T, p, d, f, q)
        check("A13a.integrality", div_ok, p)
        orbits = orbit_decompose(T, p, d)
        slopes = []
        for orb in orbits:
            s = Fraction(ordJ[orb[0]], f)
            for _ in orb:
                slopes.append(s)
        slopes.sort()
        supersing = all(s == Fraction(1, 2) for s in slopes)
        ordinary = (slopes == [Fraction(0), Fraction(1)])
        F = FQ(p, 1)
        cnt = count_fermat_projective(F, 1, 3)
        a_p = p + 1 - cnt
        check("A13b.supersingular_iff_p_divides_ap", (a_p % p == 0) == supersing, (p, a_p))
        check("A13c.ordinary_iff_p_not_dividing_ap", (a_p % p != 0) == ordinary, (p, a_p))
        if supersing:
            check("A13d.supersingular_ap_zero", a_p == 0, (p, a_p))
            sup_ps.append(p)
        cnt_p += 1
    info("A13 elliptic primes=%d supersingular_primes=%s" % (cnt_p, sup_ps))


def run_direct_jacobi():
    cases = [
        (2, 3, 1, 3), (2, 5, 1, 2), (2, 7, 1, 2), (3, 4, 1, 2), (5, 3, 1, 2),
        (5, 4, 1, 3), (7, 3, 1, 3), (11, 5, 1, 2), (13, 3, 1, 2), (13, 4, 1, 2),
        (2, 3, 2, 2), (3, 4, 2, 2), (5, 4, 2, 2), (7, 3, 2, 2), (5, 3, 2, 1),
        (2, 3, 3, 2), (7, 3, 3, 1),
    ]
    for (p, d, n, mmax) in cases:
        tag = (p, d, n)
        f = mul_order(p, d)
        q = p ** f
        F = FQ(p, f)
        cyc = Cyclo(d)
        T, J = jacobi_all(F, d, n, cyc)
        num = (d - 1) ** (n + 2) + ((-1) ** n) * (d - 1)
        check("A14e.tuple_count", len(T) == num // d and num % d == 0, tag)
        norm_ok = True
        for a in T:
            v = J[a]
            prod = cyc.mul_vec(v, cyc.conj_vec(v))
            if not (cyc.is_int_vec(prod) and cyc.int_of_vec(prod) == q ** n):
                norm_ok = False
        check("A14a.J_norm_eq_q_pow_n", norm_ok, tag)
        sign2 = -1 if (n + 1) % 2 == 1 else 1
        prod = cyc.zpow[0]
        for a in T:
            prod = cyc.mul_vec(prod, tuple(sign2 * x for x in J[a]))
        nt = n * len(T)
        if nt % 2 == 0:
            target = q ** (nt // 2)
            check("A14b.det", cyc.is_int_vec(prod)
                  and abs(cyc.int_of_vec(prod)) == target, tag)
        else:
            check("A14b.det", False, ("odd", tag))
        ordJ, div_ok = stickelberger_ordJ(T, p, d, f, q)
        check("A14f.integrality", div_ok, tag)
        for m in range(1, mmax + 1):
            Fm = FQ(p, f * m)
            cnt = count_fermat_projective(Fm, n, d)
            tr = middle_trace_from_count(Fm, n, cnt)
            qm = q ** m
            tot = [0] * cyc.deg
            lam_list = []
            for a in T:
                lam = tuple(sign2 * x for x in J[a])
                lam_list.append(lam)
                pw = cyc.pow_vec(lam, m)
                tot = [x + y for x, y in zip(tot, pw)]
            pred = list(tot)
            if n % 2 == 0:
                pred[0] += qm ** (n // 2)
            ok = tuple(pred) == (tr,) + (0,) * (cyc.deg - 1)
            check("A14c.trace_power_m%d" % m, ok, tag)
            work = ((q ** m - 1) ** (n + 1)) * len(T)
            if work <= 400000:
                T2, J2 = jacobi_all(Fm, d, n, cyc)
                left = sorted(tuple(sign2 * x for x in J2[a]) for a in T2)
                right = sorted(cyc.pow_vec(lam, m) for lam in lam_list)
                check("A14h.davenport_hasse_multiset_m%d" % m,
                      left == right, tag)
        factors = phi_factors_mod_p(d, p, f)
        deg = len(cyclotomic(d)) - 1
        check("A14g.factor_count", len(factors) == deg // f, (tag, len(factors)))
        consistent = 0
        for g in factors:
            for r in find_roots(g, F):
                for sgn in (1, -1):
                    ok = True
                    for a in T:
                        aa = a if sgn == 1 else tuple(d - x for x in a)
                        acc = 0
                        power = 1
                        for c in J[a]:
                            acc = F.add(acc, F.mul(c % p, power))
                            power = F.mul(power, r)
                        if (ordJ[aa] >= 1) != (acc == 0):
                            ok = False
                            break
                    if ok:
                        consistent += 1
        check("A14d.stickelberger_mod_prime_consistency", consistent >= 1,
              (tag, consistent))


# ---------- part B: Witt vector ring W_2(F_p) with exact carry ----------

def w2_add(a, b, p, carry):
    a0, a1 = a
    b0, b1 = b
    s0 = (a0 + b0) % p
    s = 0
    for i in range(1, p):
        s += carry[i] * (a0 ** i) * (b0 ** (p - i))
    s1 = (a1 + b1 - s) % p
    return (s0, s1)


def w2_mul(a, b, p):
    a0, a1 = a
    b0, b1 = b
    p0 = (a0 * b0) % p
    p1 = ((a0 ** p) * b1 + a1 * (b0 ** p) + p * a1 * b1) % p
    return (p0, p1)


def run_witt_part():
    for p in (2, 3, 5, 7):
        carry = [0] * (p + 1)
        integ_ok = True
        for i in range(1, p):
            b = binom(p, i)
            if b % p != 0:
                integ_ok = False
            carry[i] = b // p
        check("B3.carry_coeff_integrality", integ_ok, p)
        elems = [(a, b) for a in range(p) for b in range(p)]
        zero = (0, 0)
        one = (1, 0)
        check("B1.add_comm", all(w2_add(a, b, p, carry) == w2_add(b, a, p, carry)
                                 for a in elems for b in elems), p)
        check("B1.add_assoc", all(
            w2_add(w2_add(a, b, p, carry), c, p, carry)
            == w2_add(a, w2_add(b, c, p, carry), p, carry)
            for a in elems for b in elems for c in elems), p)
        check("B1.add_identity", all(w2_add(a, zero, p, carry) == a for a in elems), p)
        check("B1.add_inverse", all(any(w2_add(a, b, p, carry) == zero for b in elems)
                                    for a in elems), p)
        check("B1.mul_comm", all(w2_mul(a, b, p) == w2_mul(b, a, p)
                                 for a in elems for b in elems), p)
        check("B1.mul_assoc", all(
            w2_mul(w2_mul(a, b, p), c, p) == w2_mul(a, w2_mul(b, c, p), p)
            for a in elems for b in elems for c in elems), p)
        check("B1.mul_identity", all(w2_mul(a, one, p) == a for a in elems), p)
        check("B1.distributivity", all(
            w2_mul(a, w2_add(b, c, p, carry), p)
            == w2_add(w2_mul(a, b, p), w2_mul(a, c, p), p, carry)
            for a in elems for b in elems for c in elems), p)
        p2 = p * p

        def W1(x):
            return (x[0] ** p + p * x[1]) % p2

        check("B2.ghost_add_hom", all(
            W1(w2_add(a, b, p, carry)) == (W1(a) + W1(b)) % p2
            for a in elems for b in elems), p)
        check("B2.ghost_mul_hom", all(
            W1(w2_mul(a, b, p)) == (W1(a) * W1(b)) % p2
            for a in elems for b in elems), p)
        carry_id = True
        for a0 in range(p):
            for b0 in range(p):
                lhs = (a0 + b0) ** p - a0 ** p - b0 ** p
                rhs = p * sum(carry[i] * (a0 ** i) * (b0 ** (p - i))
                              for i in range(1, p))
                if lhs != rhs:
                    carry_id = False
        check("B3.carry_identity_exact", carry_id, p)
        tau = [0] * p
        tau_ok = True
        for a in range(1, p):
            found = False
            for x in range(p2):
                if x % p == a % p and (x ** (p - 1)) % p2 == 1 % p2:
                    tau[a] = x
                    found = True
                    break
            if not found:
                tau_ok = False
        check("B4.teichmuller_exists", tau_ok, p)

        def phi(x):
            return (tau[x[0]] + p * tau[x[1]]) % p2

        check("B4.iso_bijective", len(set(phi(x) for x in elems)) == p2, p)
        check("B4.iso_add", all(
            phi(w2_add(a, b, p, carry)) == (phi(a) + phi(b)) % p2
            for a in elems for b in elems), p)
        check("B4.iso_mul", all(
            phi(w2_mul(a, b, p)) == (phi(a) * phi(b)) % p2
            for a in elems for b in elems), p)

        def w2_pow(x, e):
            r = one
            for _ in range(e):
                r = w2_mul(r, x, p)
            return r

        sq0_w2 = sum(1 for x in elems if w2_mul(x, x, p) == zero)
        sq0_comp = sum(1 for x in elems
                       if (x[0] * x[0] % p, x[1] * x[1] % p) == zero)
        units_w2 = sum(1 for x in elems
                       if any(w2_mul(x, y, p) == one for y in elems))
        units_comp = sum(1 for x in elems if x[0] != 0 and x[1] != 0)
        fx_w2 = sum(1 for x in elems if w2_pow(x, p) == x)
        fx_comp = p2
        differ = ((sq0_w2 != sq0_comp) or (units_w2 != units_comp)
                  or (fx_w2 != fx_comp))
        check("B5.invariants_differ", differ,
              (p, sq0_w2, sq0_comp, units_w2, units_comp, fx_w2, fx_comp))
        info("B5 p=%d sq0 w2=%d comp=%d units w2=%d comp=%d frobfix w2=%d comp=%d"
             % (p, sq0_w2, sq0_comp, units_w2, units_comp, fx_w2, fx_comp))
        add_fail = sum(1 for x in range(p2) for y in range(p2)
                      if ((x + y) ** p) % p2 != ((x ** p) + (y ** p)) % p2)
        check("B6.naive_power_map_additive_failures",
              add_fail > 0, (p, add_fail))
        info("B6 p=%d naive power map additivity failures mod p^2: %d"
             % (p, add_fail))
        check("B6.naive_power_map_multiplicative", all(
            ((x * y) ** p) % p2 == ((x ** p) * (y ** p)) % p2
            for x in range(p2) for y in range(p2)), p)
        check("B6.power_reduces_identity_mod_p", all(
            (x ** p) % p == x % p for x in range(p2)), p)
        nonid = sum(1 for x in range(p2) if (x ** p) % p2 != x % p2)
        check("B6.power_not_identity_mod_p2", nonid > 0, (p, nonid))
        witt_frob_id = all(((a ** p) % p, (b ** p) % p) == (a, b)
                           for a in range(p) for b in range(p))
        check("B6.witt_frobenius_is_identity_on_w2_fp", witt_frob_id, p)
    ok = True
    cnt = 0
    for p in primes_upto(200):
        for i in range(1, p):
            cnt += 1
            if binom(p, i) % p != 0:
                ok = False
    check("B3.binomial_divisibility_global", ok, cnt)


# ---------- exact linear algebra over Fraction ----------

def frac_rref(M):
    M = [row[:] for row in M]
    rows = len(M)
    cols = len(M[0]) if rows else 0
    pivots = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = None
        for i in range(r, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [fdiv(x, pv) for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
    return M, pivots


def rank_int(M):
    if not M:
        return 0
    F = [[Fraction(x) for x in row] for row in M]
    R, piv = frac_rref(F)
    return len(piv)


def kernel_int(M):
    if not M:
        return []
    F = [[Fraction(x) for x in row] for row in M]
    R, piv = frac_rref(F)
    cols = len(M[0])
    pivset = set(piv)
    free = [c for c in range(cols) if c not in pivset]
    basis = []
    for fc in free:
        v = [Fraction(0)] * cols
        v[fc] = Fraction(1)
        for i, pc in enumerate(piv):
            v[pc] = -R[i][fc]
        den = 1
        for x in v:
            den = den * x.denominator // gcd(den, x.denominator)
        basis.append([int(x * den) for x in v])
    return basis


def signature_int(M):
    A = [[Fraction(x) for x in row] for row in M]
    active = list(range(len(A)))
    pos = 0
    neg = 0
    zero = 0
    while active:
        piv = None
        for i in active:
            if A[i][i] != 0:
                piv = i
                break
        if piv is None:
            pair = None
            for x in range(len(active)):
                for y in range(x + 1, len(active)):
                    if A[active[x]][active[y]] != 0:
                        pair = (active[x], active[y])
                        break
                if pair:
                    break
            if pair is None:
                zero += len(active)
                break
            i, j = pair
            for k in active:
                A[i][k] += A[j][k]
            for k in active:
                A[k][i] += A[k][j]
            piv = i
        s = A[piv][piv]
        if s > 0:
            pos += 1
        else:
            neg += 1
        rest = [x for x in active if x != piv]
        for a in rest:
            for b in rest:
                A[a][b] = A[a][b] - fdiv(A[a][piv] * A[piv][b], s)
        active = rest
    return pos, neg, zero


def matmul(A, B):
    if not A or not B:
        return []
    n = len(A)
    m = len(B[0])
    inner = len(B)
    C = [[0] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for k in range(inner):
            a = Ai[k]
            if a:
                Bk = B[k]
                for j in range(m):
                    Ci[j] += a * Bk[j]
    return C


def transpose(A):
    if not A:
        return []
    return [list(row) for row in zip(*A)]


# ---------- part B7: abelian motive E^g leflieltz model ----------

def run_abelian_model():
    for g in (1, 2, 3, 4):
        dim = 2 * g
        bases = {k: list(combinations(range(dim), k)) for k in range(dim + 1)}
        index = {k: {b: i for i, b in enumerate(bases[k])} for k in bases}

        def wedge(s, t):
            if set(s) & set(t):
                return None, 0
            lst = list(s) + list(t)
            inv = 0
            for i in range(len(lst)):
                for j in range(i + 1, len(lst)):
                    if lst[i] > lst[j]:
                        inv += 1
            return tuple(sorted(lst)), (-1) ** inv

        h_terms = [((2 * i, 2 * i + 1), 1) for i in range(g)]

        def L_mat(k):
            if k + 2 > dim:
                return []
            rows = bases[k + 2]
            M = [[0] * len(bases[k]) for _ in rows]
            for j, s in enumerate(bases[k]):
                for t, coef in h_terms:
                    r, sgn = wedge(t, s)
                    if r is not None:
                        M[index[k + 2][r]][j] += coef * sgn
            return M

        def contract(u, s):
            if u not in s:
                return None, 0
            pos = s.index(u)
            return s[:pos] + s[pos + 1:], (-1) ** pos

        def Lam_mat(k):
            if k < 2:
                return [[0] * len(bases[k])]
            rows = bases[k - 2]
            M = [[0] * len(bases[k]) for _ in rows]
            for j, s in enumerate(bases[k]):
                for i in range(g):
                    r1, s1 = contract(2 * i, s)
                    if r1 is None:
                        continue
                    r2, s2 = contract(2 * i + 1, r1)
                    if r2 is None:
                        continue
                    M[index[k - 2][r2]][j] += s1 * s2
            return M

        def zero_sq(k):
            n = len(bases[k])
            return [[0] * n for _ in range(n)]

        sl2_ok = True
        for k in range(dim + 1):
            nk = len(bases[k])
            if k >= 2:
                term1 = matmul(L_mat(k - 2), Lam_mat(k))
            else:
                term1 = zero_sq(k)
            if k + 2 <= dim:
                term2 = matmul(Lam_mat(k + 2), L_mat(k))
            else:
                term2 = zero_sq(k)
            diff = [[a - b for a, b in zip(ra, rb)]
                    for ra, rb in zip(term1, term2)]
            target = [[(k - g) if i == j else 0 for j in range(nk)]
                      for i in range(nk)]
            if diff != target:
                sl2_ok = False
        check("B7.sl2_relations", sl2_ok, g)
        hodge_ok = True
        for k in range(dim + 1):
            Lam = Lam_mat(k)
            if k < 2:
                continue
            for j, s in enumerate(bases[k]):
                p = sum(1 for i in s if i % 2 == 0)
                q = k - p
                for i in range(len(bases[k - 2])):
                    if Lam[i][j] != 0:
                        t = bases[k - 2][i]
                        p2 = sum(1 for x in t if x % 2 == 0)
                        if p2 != p - 1 or (k - 2 - p2) != q - 1:
                            hodge_ok = False
        check("B7.lambda_hodge_type", hodge_ok, g)
        hl_ok = True
        for k in range(0, g + 1):
            M = [[1 if i == j else 0 for j in range(len(bases[k]))]
                 for i in range(len(bases[k]))]
            cur = k
            for _ in range(g - k):
                M = matmul(L_mat(cur), M)
                cur += 2
            if rank_int(M) != len(bases[k]):
                hl_ok = False
        check("B7.hard_lefschetz_rank", hl_ok, g)
        hn_ok = True
        prim = {}
        for k in range(dim + 1):
            for p in range(0, k + 1):
                q = k - p
                piece = [s for s in bases[k]
                         if sum(1 for i in s if i % 2 == 0) == p]
                if len(piece) != binom(g, p) * binom(g, q):
                    hn_ok = False
                if k >= 2:
                    Lam = Lam_mat(k)
                    cols = [index[k][s] for s in piece]
                    sub = [[row[c] for c in cols] for row in Lam]
                    r = rank_int(sub)
                    hp = len(piece) - r
                else:
                    hp = len(piece)
                prim[(p, q)] = hp
                if k <= g:
                    expect = (binom(g, p) * binom(g, q)
                              - binom(g, p - 1) * binom(g, q - 1))
                else:
                    expect = 0
                if hp != expect:
                    hn_ok = False
        check("B7.hodge_and_primitive_numbers", hn_ok, g)
        if g % 2 == 0:
            k = g
            n = len(bases[k])
            Q = [[0] * n for _ in range(n)]
            full = tuple(range(dim))
            for i, s in enumerate(bases[k]):
                for j, t in enumerate(bases[k]):
                    r, sgn = wedge(s, t)
                    if r == full:
                        Q[i][j] = sgn
            sym_ok = all(Q[i][j] == Q[j][i] for i in range(n) for j in range(n))
            check("B7.intersection_symmetric", sym_ok, g)
            ker = kernel_int(Lam_mat(k))
            B = transpose(ker)
            Qr = matmul(transpose(B), matmul(Q, B))
            pos, neg, zero = signature_int(Qr)
            formula = sum(((-1) ** p) * prim[(p, g - p)] for p in range(g + 1))
            check("B7.signature_matches_hodge_formula",
                  pos - neg == formula and zero == 0,
                  (g, pos, neg, zero, formula))
            info("B7 g=%d signature pos=%d neg=%d zero=%d formula=%d"
                 % (g, pos, neg, zero, formula))


# ---------- part B8: exact mod-p^2 counterexamples ----------

def run_w2_obstruction():
    for p in primes_upto(97):
        if p < 5 or p % 3 != 2:
            continue
        F = FQ(p, 1)
        cnt = count_fermat_projective(F, 1, 3)
        a_p = p + 1 - cnt
        check("B8i.ap_zero", a_p == 0, p)
        f = mul_order(p, 3)
        q = p ** f
        T = [(1, 1, 1), (2, 2, 2)]
        ordJ, div_ok = stickelberger_ordJ(T, p, 3, f, q)
        check("B8i.integrality", div_ok, p)
        orbits = orbit_decompose(T, p, 3)
        check("B8i.one_orbit_size_two",
              len(orbits) == 1 and len(orbits[0]) == 2, p)
        slopes = sorted(Fraction(ordJ[orb[0]], f) for orb in orbits
                        for _ in orb)
        check("B8i.newton_half", slopes == [Fraction(1, 2), Fraction(1, 2)], p)
        AUDIT.append(Fraction(1, 2))
        p2 = p * p
        cnt_plus = 0
        cnt_minus = 0
        for x in range(p2):
            x2 = (x * x) % p2
            if x2 == p % p2:
                cnt_plus += 1
            if x2 == (p2 - p) % p2:
                cnt_minus += 1
        check("B8i.no_sqrt_plus_p_mod_p2", cnt_plus == 0, p)
        check("B8i.no_sqrt_minus_p_mod_p2", cnt_minus == 0, p)
    for p in (5, 11, 17):
        f = 2
        F = FQ(p, f)
        cyc = Cyclo(3)
        T, J = jacobi_all(F, 3, 1, cyc)
        for a in T:
            v = J[a]
            check("B8i.exact_J_equals_minus_p",
                  cyc.is_int_vec(v) and cyc.int_of_vec(v) == -p, (p, a))
            prod = cyc.mul_vec(v, cyc.conj_vec(v))
            check("B8i.J_norm", cyc.is_int_vec(prod)
                  and cyc.int_of_vec(prod) == p * p, (p, a))


def run_cubic_surface_case():
    p, d, n = 5, 3, 2
    tag = (p, d, n)
    f = mul_order(p, d)
    q = p ** f
    T = enum_tuples(d, n)
    hodge = {}
    for a in T:
        qh = sum(a) // d - 1
        hodge[(n - qh, qh)] = hodge.get((n - qh, qh), 0) + 1
    check("B8ii.h11_prim_six", hodge.get((1, 1), 0) == 6, hodge)
    orbits = orbit_decompose(T, p, d)
    fixed = [orb for orb in orbits if len(orb) == 1]
    check("B8ii.no_fixed_lines", len(fixed) == 0, [len(o) for o in orbits])
    check("B8ii.all_orbits_size_two", all(len(o) == 2 for o in orbits),
          [len(o) for o in orbits])
    ordJ, div_ok = stickelberger_ordJ(T, p, d, f, q)
    check("B8ii.integrality", div_ok, tag)
    slopes = [Fraction(ordJ[orb[0]], f) for orb in orbits for _ in orb]
    check("B8ii.supersingular_slopes",
          all(s == Fraction(n, 2) for s in slopes), sorted(set(slopes)))
    F = FQ(p, f)
    cyc = Cyclo(d)
    T2, J = jacobi_all(F, d, n, cyc)
    check("B8ii.tuples_match", set(T2) == set(T), tag)
    nonrational = 0
    norm_ok = True
    jvals = []
    for a in T2:
        v = J[a]
        prod = cyc.mul_vec(v, cyc.conj_vec(v))
        if not (cyc.is_int_vec(prod) and cyc.int_of_vec(prod) == q ** n):
            norm_ok = False
        if not cyc.is_int_vec(v):
            nonrational += 1
        else:
            jvals.append(cyc.int_of_vec(v))
    check("B8ii.J_norm", norm_ok, tag)
    check("B8ii.J_all_rational_integer", nonrational == 0, nonrational)
    info("B8ii cubic surface p=5 exact Jacobi values %s" % sorted(jvals))
    cnt = count_fermat_projective(F, n, d)
    tr = middle_trace_from_count(F, n, cnt)
    sign2 = -1 if (n + 1) % 2 == 1 else 1
    tot = [0] * cyc.deg
    for a in T2:
        tot = [x + y for x, y in zip(tot, J[a])]
    pred = [sign2 * x for x in tot]
    if n % 2 == 0:
        pred[0] += q ** (n // 2)
    check("B8ii.trace_matches_pointcount",
          tuple(pred) == (tr,) + (0,) * (cyc.deg - 1), tr)


# ---------- part C: meta checks on this very file ----------

def run_meta_checks():
    with open(__file__, "rb") as fh:
        src = fh.read()
    needles = [
        bytes([102, 108, 111, 97, 116]),
        bytes([97, 115, 115, 101, 114, 116]),
        bytes([109, 97, 116, 104]),
        bytes([114, 97, 110, 100, 111, 109]),
        bytes([116, 105, 109, 101]),
        bytes([100, 97, 116, 101, 116, 105, 109, 101]),
        bytes([101, 118, 97, 108]),
        bytes([101, 120, 101, 99]),
        bytes([115, 117, 98, 112, 114, 111, 99, 101, 115, 115]),
        bytes([95, 95, 100, 101, 98, 117, 103, 95, 95]),
        bytes([92]),
    ]
    for nd in needles:
        check("C1.no_forbidden_token", nd not in src, repr(nd))
    single_slash = 0
    for i in range(len(src)):
        if src[i] == 47:
            left = src[i - 1] if i > 0 else 0
            right = src[i + 1] if i + 1 < len(src) else 0
            if left != 47 and right != 47:
                single_slash += 1
    check("C1.no_single_slash_division", single_slash == 0, single_slash)
    check("C2.audit_types",
          all(isinstance(x, (int, Fraction)) and not isinstance(x, bool)
              for x in AUDIT), len(AUDIT))
    pairs = [(r[0], r[2]) for r in RESULTS]
    check("C3.check_name_detail_unique",
          len(set(pairs)) == len(pairs), len(pairs))
    h = hashlib.sha256(src).hexdigest()
    print("SOURCE_SHA256 " + h)


# ---------- main ----------

def main():
    print("=== HG-WITT PEER EXACT VERIFIER v1.0 (flash-hg-verify) ===")
    print("arithmetic: stdlib int and Fraction only")
    print("PART A fermat newton versus hodge grid")
    run_grid()
    print("PART A13 elliptic point count crosscheck")
    run_elliptic_crosscheck()
    print("PART A14 direct exact jacobi validation")
    run_direct_jacobi()
    print("PART B witt w2 carry ring")
    run_witt_part()
    print("PART B7 abelian leflieltz model")
    run_abelian_model()
    print("PART B8 frobenius lift obstructions and counterexamples")
    run_w2_obstruction()
    run_cubic_surface_case()
    print("PART C meta checks")
    run_meta_checks()
    agg = {}
    for name, ok, detail in RESULTS:
        a = agg.setdefault(name, [0, 0])
        a[0] += 1
        if not ok:
            a[1] += 1
    for name in sorted(agg):
        c, fl = agg[name]
        status = "PASS" if fl == 0 else "FAIL"
        print("CHECK %s %s count=%d fail=%d" % (name, status, c, fl))
    total = len(RESULTS)
    failed = [r for r in RESULTS if not r[1]]
    print("TOTAL checks=%d pass=%d fail=%d" % (total, total - len(failed), len(failed)))
    if failed:
        for name, ok, detail in failed[:20]:
            print("FAILED %s %s" % (name, detail))
        print("RESULT: FAILURES PRESENT")
        raise SystemExit(1)
    print("RESULT: ALL PASS")


main()
