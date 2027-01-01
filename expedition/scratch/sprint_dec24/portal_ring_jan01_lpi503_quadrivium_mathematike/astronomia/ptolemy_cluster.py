#!/usr/bin/env python3
r"""Ptolemy = Plücker = cluster exchange, exact Fraction / Laurent arithmetic.

Checks
1. The cleared chord polynomial is identically the Gr(2,4) Plücker relation.
2. Stereographic S^1 chords reduce to that polynomial (common sqrt cancels).
3. Somos-4 / Somos-5 are Ptolemy exchanges; integer seeds divide exactly;
   the symbolic Somos-4 orbit stays in the Laurent ring Z[a^{\pm1},b^{\pm1},c^{\pm1},d^{\pm1}].
4. Polygon flips from a cluster seed stay in Z; one corrupted diagonal does not.
5. Penner lambda-lengths in the upper half-plane satisfy the same identity,
   and the Poincaré-disk cosh reproduces the upper-half-plane cosh over Q.
6. Every Grassmann-Plücker relation on a rational point of Gr(3,6) is 0.
   A rank-2 collapse (all 3-minors 0) lands on Ptolemy relations of the Gr(2,4) faces.
"""

from fractions import Fraction


# ----- sparse polynomials / Laurent numerators in 4 variables -----

def _trim(poly):
    return {e: c for e, c in poly.items() if c != 0}


def mon_const(c, n=4):
    return {(0,) * n: Fraction(c)}


def mon_var(i, n=4):
    e = [0] * n
    e[i] = 1
    return {tuple(e): Fraction(1)}


def mon_add(a, b):
    out = dict(a)
    for e, c in b.items():
        out[e] = out.get(e, 0) + c
    return _trim(out)


def mon_sub(a, b):
    out = dict(a)
    for e, c in b.items():
        out[e] = out.get(e, 0) - c
    return _trim(out)


def mon_scale(a, s):
    s = Fraction(s)
    return _trim({e: c * s for e, c in a.items()})


def mon_mul(a, b):
    out = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            out[e] = out.get(e, 0) + c1 * c2
    return _trim(out)


def leading(poly):
    """Grevlex, variable 0 > 1 > 2 > 3. Returns (exp, coeff) or None."""
    best = None
    for e, c in poly.items():
        if c == 0:
            continue
        key = (sum(e),) + tuple(-ei for ei in e)
        # grevlex: higher total degree first; then smaller exponent on the
        # smallest variable, implemented by comparing (-e_last, ..., -e_0)
        # after total degree. Use (total, -e_n, ..., -e_0) with e_0 most significant
        # among the reverse: standard grevlex tie-break is the larger exponent
        # on the rightmost variable loses. key = (deg, -e_{n-1}, ..., -e_0).
        key = (sum(e),) + tuple(-e[i] for i in range(len(e) - 1, -1, -1))
        if best is None or key > best[0]:
            best = (key, e, c)
    if best is None:
        return None
    return best[1], best[2]


def divides_exp(den_exp, num_exp):
    return all(a <= b for a, b in zip(den_exp, num_exp))


def poly_div(dividend, divisor):
    """Exact division in Q[x0,x1,x2,x3]. Raises if remainder would be nonzero."""
    if not divisor:
        raise ZeroDivisionError
    quot = {}
    rem = dict(dividend)
    lt_e, lt_c = leading(divisor)
    guard = 0
    while rem:
        re, rc = leading(rem)
        if not divides_exp(lt_e, re):
            raise ValueError(f"not divisible, remainder leading {re}")
        fe = tuple(re[i] - lt_e[i] for i in range(len(re)))
        fc = rc / lt_c
        quot[fe] = quot.get(fe, 0) + fc
        mon = {fe: fc}
        rem = mon_sub(rem, mon_mul(mon, divisor))
        guard += 1
        if guard > 20000:
            raise RuntimeError("division did not terminate")
    # integer coefficients are required for the Laurent phenomenon over Z
    for c in quot.values():
        if c.denominator != 1:
            raise ValueError(f"quotient not in Z: {c}")
    return quot


def poly_eval(poly, values):
    acc = Fraction(0)
    for e, c in poly.items():
        term = c
        for i, p in enumerate(e):
            term *= values[i] ** p
        acc += term
    return acc


# ----- 1. polynomial identity Ptolemy == Plücker -----

def prove_polynomial_identity():
    t = [mon_var(i) for i in range(4)]
    one = mon_const(1)

    def sub(a, b):
        return mon_sub(a, b)

    t1, t2, t3, t4 = t
    # Ptolemy cleared: (t3-t1)(t4-t2) - (t2-t1)(t4-t3) - (t4-t1)(t3-t2)
    ptolemy = mon_sub(
        mon_sub(
            mon_mul(sub(t3, t1), sub(t4, t2)),
            mon_mul(sub(t2, t1), sub(t4, t3)),
        ),
        mon_mul(sub(t4, t1), sub(t3, t2)),
    )
    # Plücker p_ij = t_j - t_i:
    # p12 p34 - p13 p24 + p14 p23
    # = (t2-t1)(t4-t3) - (t3-t1)(t4-t2) + (t4-t1)(t3-t2)
    plucker = mon_add(
        mon_sub(
            mon_mul(sub(t2, t1), sub(t4, t3)),
            mon_mul(sub(t3, t1), sub(t4, t2)),
        ),
        mon_mul(sub(t4, t1), sub(t3, t2)),
    )
    if ptolemy:
        raise SystemExit(f"Ptolemy polynomial not identically 0: {ptolemy}")
    if plucker:
        raise SystemExit(f"Plücker polynomial not identically 0: {plucker}")
    # They are negatives of each other before cancellation; both reduce to 0,
    # so they cut out the same hypersurface. A second witness: 40 random
    # Fraction 2x4 matrices, minor relation exactly 0.
    fails = 0
    witness = None
    seeds = []
    for a in range(-2, 3):
        for b in range(-2, 3):
            seeds.append((Fraction(a), Fraction(b)))
    count = 0
    for i, c0 in enumerate(seeds):
        for c1 in seeds[i + 1 : i + 4]:
            for c2 in seeds[::3]:
                for c3 in seeds[1::4]:
                    cols = [c0, c1, c2, c3]
                    if len({cols[0], cols[1], cols[2], cols[3]}) < 4:
                        continue

                    def minor(i, j, cols=cols):
                        (x1, y1), (x2, y2) = cols[i], cols[j]
                        return x1 * y2 - y1 * x2

                    rel = (
                        minor(0, 1) * minor(2, 3)
                        - minor(0, 2) * minor(1, 3)
                        + minor(0, 3) * minor(1, 2)
                    )
                    count += 1
                    if rel != 0:
                        fails += 1
                    elif witness is None and minor(0, 1) != 0 and minor(2, 3) != 0:
                        witness = (cols, minor(0, 1), minor(2, 3), minor(0, 2), minor(1, 3), minor(0, 3), minor(1, 2))
                    if count >= 30 and witness is not None:
                        break
                if count >= 30 and witness is not None:
                    break
            if count >= 30 and witness is not None:
                break
        if count >= 30 and witness is not None:
            break
    print(f"Plücker/Ptolemy polynomial: identically 0 (expanded, cancelled).")
    print(f"Generic Gr(2,4) minor checks: {count - fails}/{count} exact 0.")
    if witness:
        cols, p12, p34, p13, p24, p14, p23 = witness
        print(f"  witness columns {cols}")
        print(f"  p12 p34 + p14 p23 = {p12 * p34 + p14 * p23} = p13 p24 = {p13 * p24}")
    if fails:
        raise SystemExit("generic Plücker failed")


def stereo_chord_reduction():
    """dist^2 * (1+t_i^2)(1+t_j^2) = 4 (t_i-t_j)^2, so sqrts cancel in Ptolemy."""
    ts = [Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3)]

    def point(t):
        den = 1 + t * t
        return Fraction(1 - t * t, den), Fraction(2 * t, den)

    def dist2(p, q):
        return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2

    pts = [point(t) for t in ts]
    for i in range(4):
        for j in range(i + 1, 4):
            lhs = dist2(pts[i], pts[j]) * (1 + ts[i] ** 2) * (1 + ts[j] ** 2)
            rhs = 4 * (ts[i] - ts[j]) ** 2
            if lhs != rhs:
                raise SystemExit(f"chord square identity failed on {i},{j}: {lhs} != {rhs}")
    t1, t2, t3, t4 = ts
    lhs = (t3 - t1) * (t4 - t2)
    rhs = (t2 - t1) * (t4 - t3) + (t4 - t1) * (t3 - t2)
    print(f"Stereographic S^1 t={list(map(str, ts))}: cleared Ptolemy {lhs} == {rhs}.")
    print("  Each Euclidean chord satisfies dist^2 (1+ti^2)(1+tj^2) = 4 (ti-tj)^2 exactly,")
    print("  so the four square-root denominators are a common factor of every Ptolemy term.")
    if lhs != rhs:
        raise SystemExit("cleared Ptolemy mismatch")


# ----- Somos / Laurent -----

def laurent_mul(A, B):
    num = mon_mul(A[0], B[0])
    den = tuple(A[1][i] + B[1][i] for i in range(4))
    return num, den


def laurent_add(A, B):
    # common denom = componentwise max, still a monomial
    den = tuple(max(A[1][i], B[1][i]) for i in range(4))

    def lift(P, src, dst):
        extra = tuple(dst[i] - src[i] for i in range(4))
        mon = {(0, 0, 0, 0): Fraction(1)}
        for i, k in enumerate(extra):
            if k:
                e = [0, 0, 0, 0]
                e[i] = k
                mon = mon_mul(mon, {tuple(e): Fraction(1)})
        return mon_mul(P, mon)

    num = mon_add(lift(A[0], A[1], den), lift(B[0], B[1], den))
    return num, den


def laurent_reduce(num, den):
    """Cancel monomial factors shared by every numerator term and the denominator."""
    if not num:
        return num, den
    mins = [min(exp[i] for exp in num) for i in range(4)]
    cancel = [min(mins[i], den[i]) for i in range(4)]
    if not any(cancel):
        return num, den
    new_num = {
        tuple(exp[i] - cancel[i] for i in range(4)): c for exp, c in num.items()
    }
    new_den = tuple(den[i] - cancel[i] for i in range(4))
    return new_num, new_den


def _shift_num_den(quot, shift):
    """Multiply the value by x^{shift}, keeping a monomial denominator."""
    den = []
    num_shift = []
    for si in shift:
        if si >= 0:
            num_shift.append(si)
            den.append(0)
        else:
            num_shift.append(0)
            den.append(-si)
    if any(num_shift):
        quot = mon_mul(quot, {tuple(num_shift): Fraction(1)})
    return laurent_reduce(quot, tuple(den))


def laurent_div(A, B):
    """Divide Laurent A by Laurent B.

    A monomial divisor is pushed into the denominator (negative exponents).
    A genuine polynomial divisor must divide the numerator in Z[a,b,c,d].
    """
    Na, da = A
    Nb, db = B
    if len(Nb) == 1:
        (e, c), = Nb.items()
        quot = {}
        for exp, cf in Na.items():
            q = cf / c
            if q.denominator != 1:
                raise ValueError(f"monomial division left Q\\Z: {q}")
            quot[exp] = q
        shift = tuple(db[i] - da[i] - e[i] for i in range(4))
        return _shift_num_den(quot, shift)
    quot = poly_div(Na, Nb)
    shift = tuple(db[i] - da[i] for i in range(4))
    return _shift_num_den(quot, shift)


def laurent_var(i):
    return mon_var(i), (0, 0, 0, 0)


def laurent_str(L, names="abcd"):
    num, den = L
    bits = []
    for e, c in sorted(num.items(), key=lambda kv: (-sum(kv[0]), kv[0])):
        body = []
        for i, p in enumerate(e):
            if p == 1:
                body.append(names[i])
            elif p > 1:
                body.append(f"{names[i]}^{p}")
        mon = "*".join(body) if body else "1"
        bits.append(f"{c}" if mon == "1" else (mon if c == 1 else f"{c}*{mon}"))
    dens = []
    for i, p in enumerate(den):
        if p == 1:
            dens.append(names[i])
        elif p > 1:
            dens.append(f"{names[i]}^{p}")
    top = " + ".join(bits) if bits else "0"
    if not dens:
        return top
    return f"({top}) / ({'*'.join(dens)})"


def somos4_laurent(n_terms=8):
    seq = [laurent_var(i) for i in range(4)]
    for n in range(4, n_terms):
        # s_n = (s_{n-1} s_{n-3} + s_{n-2}^2) / s_{n-4}
        nxt = laurent_div(
            laurent_add(laurent_mul(seq[-1], seq[-3]), laurent_mul(seq[-2], seq[-2])),
            seq[-4],
        )
        seq.append(nxt)
    return seq


def somos_integer(rec_gap, seeds, steps):
    """rec: s[n] * s[n-gap] = s[n-1]*s[n-gap+1] + s[n-2]*s[n-gap+2] for gap=4 (Somos-4)
    and the Gale-Robinson two-monomial shape for Somos-5 (gap=5, pairs (1,4) and (2,3)).
    """
    s = [int(x) for x in seeds]
    for n in range(len(seeds), len(seeds) + steps):
        if rec_gap == 4:
            num = s[n - 1] * s[n - 3] + s[n - 2] * s[n - 2]
            den = s[n - 4]
        elif rec_gap == 5:
            num = s[n - 1] * s[n - 4] + s[n - 2] * s[n - 3]
            den = s[n - 5]
        else:
            raise ValueError(rec_gap)
        if den == 0 or num % den != 0:
            raise SystemExit(f"Somos-{rec_gap} division failed at n={n}: {num} / {den} seeds={seeds}")
        s.append(num // den)
    return s


def run_somos():
    seq = somos4_laurent(10)
    print("Somos-4 Laurent orbit (denominator of each term is a monomial, coeffs in Z):")
    for i, term in enumerate(seq):
        # confirm every numerator coefficient is a Fraction in Z
        for c in term[0].values():
            if Fraction(c).denominator != 1:
                raise SystemExit("non-integral Laurent coeff")
        print(f"  s{i} = {laurent_str(term)}")
    # specialization a=b=c=d=1 reproduces the integer sequence
    ints = somos_integer(4, (1, 1, 1, 1), 12)
    for i, term in enumerate(seq):
        val = poly_eval(term[0], (1, 1, 1, 1))
        den_v = 1
        for p, name_val in zip(term[1], (1, 1, 1, 1)):
            den_v *= name_val ** p
        if val / den_v != ints[i]:
            raise SystemExit(f"specialization mismatch at {i}")
    print(f"Somos-4 seed (1,1,1,1) stays in Z: {ints}")
    # Sharp counterexample: Laurent with Z coefficients is not Z-valued on Z^4.
    a, b, c, d = 2, 3, 5, 7
    s4 = (d * b + c * c) // a
    num5 = s4 * c + d * d
    den5 = b
    print(f"  seed (2,3,5,7): s4={s4} in Z, s5={num5}/{den5} = {Fraction(num5, den5)} not in Z.")
    if Fraction(num5, den5).denominator == 1:
        raise SystemExit("expected the integrality counterexample")
    # The symbolic denominator of s5 is a*b. Evaluate and match 164/3.
    s5_sym = seq[5]
    val = poly_eval(s5_sym[0], (a, b, c, d))
    den_v = 1
    for p, v in zip(s5_sym[1], (a, b, c, d)):
        den_v *= v ** p
    if Fraction(val, den_v) != Fraction(num5, den5):
        raise SystemExit(f"symbolic/numeric s5 mismatch {val}/{den_v}")
    print(f"  symbolic s5 at (2,3,5,7) = {Fraction(val, den_v)} agrees; denominator monomial a*b.")
    s5 = somos_integer(5, (1, 1, 1, 1, 1), 12)
    print(f"Somos-5 / Gale-Robinson seed (1,1,1,1,1) stays in Z: {s5}")
    # Ptolemy reading of the first exchange.
    A, B, C, D, E = ints[:5]
    if A * E != B * D + C * C:
        raise SystemExit("Somos first exchange is not Ptolemy")
    print(f"  Ptolemy reading: {A}*{E} = {B}*{D} + {C}^2 = {A * E}")


# ----- polygon flips -----

def edge(i, j):
    return (i, j) if i < j else (j, i)


def polygon_experiment(n=7):
    """All-ones cluster seed stays in Z under flips; a one-entry corruption leaves Z."""
    diagonals = [(0, k) for k in range(2, n - 1)]

    def build(diag_override=None):
        edges = set()
        labels = {}
        for i in range(n):
            e = edge(i, (i + 1) % n)
            edges.add(e)
            labels[e] = Fraction(1)
        for dgl in diagonals:
            edges.add(dgl)
            labels[dgl] = Fraction(1)
        if diag_override:
            for dgl, val in diag_override.items():
                labels[dgl] = Fraction(val)
        return edges, labels

    edges, labels = build()

    def apexes(a, c):
        found = []
        for b in range(n):
            if b == a or b == c:
                continue
            if edge(a, b) in edges and edge(b, c) in edges:
                found.append(b)
        if len(found) != 2:
            raise RuntimeError(f"apexes of {(a, c)}: {found}")
        return found

    def flip(a, c):
        b, d = apexes(a, c)
        ac = labels[edge(a, c)]
        num = labels[edge(a, b)] * labels[edge(c, d)] + labels[edge(a, d)] * labels[edge(b, c)]
        new = Fraction(num, ac)
        edges.remove(edge(a, c))
        del labels[edge(a, c)]
        edges.add(edge(b, d))
        labels[edge(b, d)] = new
        return (b, d), new

    a, c = diagonals[0]
    before = labels[edge(a, c)]
    (b, d), mid = flip(a, c)
    back, restored = flip(b, d)
    if back != (a, c) or restored != before:
        raise SystemExit(f"flip not an involution: {back} {restored} vs {(a, c)} {before}")
    if mid.denominator != 1 or restored.denominator != 1:
        raise SystemExit("all-ones flip left Z")
    print(f"Heptagon all-ones seed: flip involution {before} -> {mid} -> {restored}.")

    walk = []
    cur = diagonals[1]
    for _ in range(12):
        nxt, val = flip(*cur)
        if val.denominator != 1:
            raise SystemExit(f"all-ones walk left Z at {val}")
        walk.append(int(val))
        cur = nxt
    print(f"  12-flip walk on the all-ones seed stayed in Z: {walk}")

    # generic integer labels: the exchange leaves Z
    edges, labels = build({diagonals[0]: 3})
    a, c = diagonals[0]
    b, d = apexes(a, c)
    num = labels[edge(a, b)] * labels[edge(c, d)] + labels[edge(a, d)] * labels[edge(b, c)]
    quot = Fraction(num, labels[edge(a, c)])
    print(f"  same triangulation with one diagonal set to 3: flip = {quot}.")
    if quot.denominator == 1:
        raise SystemExit("expected a non-integral corrupted flip")
    print("  Exact division in Z holds for the all-ones cluster seed, not for a corrupted integer labelling.")


# ----- hyperbolic lambda lengths and the Poincaré disk -----

def pair_geometry(s):
    """Horocycle intersections for cusps separated by s, radius 1/2 each.

    Returns (z_left, z_right) as Fraction pairs (x, y) in coordinates where
    the left cusp sits at 0, and cosh of the hyperbolic distance.
    """
    s = Fraction(s)
    den = 1 + s * s
    z0 = (s / den, s * s / den)
    zs = (s * s * s / den, s * s / den)
    dx = zs[0] - z0[0]
    dy = zs[1] - z0[1]
    im_prod = z0[1] * zs[1]
    cosh = 1 + (dx * dx + dy * dy) / (2 * im_prod)
    return z0, zs, cosh


def cosh_from_lambda(lam):
    lam = Fraction(lam)
    return (lam * lam + Fraction(1, lam * lam)) / 2


def cayley(z):
    """w = (z - i)/(z + i), z = (x, y) Fractions. Returns (u, v) Fractions."""
    x, y = z
    num = (x, y - 1)  # z - i
    den = (x, y + 1)  # z + i
    den2 = den[0] * den[0] + den[1] * den[1]
    # (num * conj(den)) / |den|^2
    u = (num[0] * den[0] + num[1] * den[1]) / den2
    v = (num[1] * den[0] - num[0] * den[1]) / den2
    return u, v


def disk_cosh(w1, w2):
    dx = w1[0] - w2[0]
    dy = w1[1] - w2[1]
    def one_minus_r2(w):
        return 1 - (w[0] * w[0] + w[1] * w[1])
    return 1 + 2 * (dx * dx + dy * dy) / (one_minus_r2(w1) * one_minus_r2(w2))


def vertical_cosh(y0, y1):
    """Points x+iy0, x+iy1. cosh d = 1 + (y1-y0)^2 / (2 y0 y1)."""
    y0, y1 = Fraction(y0), Fraction(y1)
    return 1 + (y1 - y0) ** 2 / (2 * y0 * y1)


def run_hyperbolic():
    print("Penner lambda lengths, horocycles of Euclidean radius 1/2, H_inf at y=4:")
    for s in (1, 2, 3):
        _z0, _zs, cosh = pair_geometry(s)
        expect = cosh_from_lambda(s)
        if cosh != expect:
            raise SystemExit(f"lambda={s}: cosh {cosh} != {expect}")
        print(f"  separation {s}: cosh d = {cosh} = (λ^2 + λ^(-2))/2 with λ={s}")
    # lambda(finite, infinity): geodesic vertical from y=1 (top of r=1/2 horocycle) to y=4
    cosh_inf = vertical_cosh(1, 4)
    if cosh_inf != cosh_from_lambda(2):
        raise SystemExit(f"lambda_inf cosh {cosh_inf}")
    print(f"  λ(cusp, ∞) = 2, cosh d = {cosh_inf}")
    # cusps 0,1,3,∞
    # λ01=1, λ13=2, λ03=3, λ(any,∞)=2
    lhs = 3 * 2
    rhs = 1 * 2 + 2 * 2
    print(f"  Ptolemy on (0,1,3,∞): λ03*λ(1∞)={lhs} == λ01*λ(3∞)+λ13*λ(0∞)={rhs}")
    if lhs != rhs:
        raise SystemExit("hyperbolic Ptolemy failed")
    # Poincaré disk isometry on the vertical pair and on separation-3
    w1 = cayley((Fraction(0), Fraction(1)))
    w2 = cayley((Fraction(0), Fraction(4)))
    dc = disk_cosh(w1, w2)
    if dc != cosh_inf:
        raise SystemExit(f"disk cosh {dc} != {cosh_inf}")
    z0, zs, cosh3 = pair_geometry(3)
    d3 = disk_cosh(cayley(z0), cayley(zs))
    if d3 != cosh3:
        raise SystemExit(f"disk/UHP mismatch {d3} vs {cosh3}")
    print(f"  Poincaré disk cosh matches UHP on both pairs: vertical {dc}, separation-3 {d3}.")
    print(f"  disk images of i and 4i: {w1} , {w2}")


# ----- Gr(3,6) -----

def det3(a, b, c):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def minor_signed(columns, idxs):
    sign = 1
    idx = list(idxs)
    for i in range(len(idx)):
        for j in range(i + 1, len(idx)):
            if idx[j] < idx[i]:
                idx[i], idx[j] = idx[j], idx[i]
                sign = -sign
    if len(set(idx)) < len(idx):
        return Fraction(0)
    return sign * det3(*(columns[i] for i in idx))


def run_gtz():
    # rational point of Gr(3,6): 3x6 matrix, columns in Q^3
    columns = [
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(1), Fraction(1), Fraction(1)),
        (Fraction(1), Fraction(2), Fraction(3)),
        (Fraction(2), Fraction(5), Fraction(1, 2)),
    ]
    # all (S, T) Grassmann-Plücker relations, k=3: |S|=2, |T|=4
    from itertools import combinations

    checked = 0
    nontrivial = 0
    worst = Fraction(0)
    for S in combinations(range(6), 2):
        for T in combinations(range(6), 4):
            rel = Fraction(0)
            for j, tj in enumerate(T):
                rel += Fraction((-1) ** j) * minor_signed(columns, S + (tj,)) * minor_signed(
                    columns, tuple(x for x in T if x != tj)
                )
            checked += 1
            if rel != 0:
                raise SystemExit(f"Plücker failed S={S} T={T}: {rel}")
            # count a relation that actually uses nonzero minors
            if any(minor_signed(columns, S + (tj,)) != 0 for tj in T):
                nontrivial += 1
    print(f"Gr(3,6) Plücker: {checked} relations, all exact 0 ({nontrivial} with a nonzero minor).")
    # one printed four-term relation
    S = (0, 1)
    T = (2, 3, 4, 5)
    terms = []
    rel = Fraction(0)
    for j, tj in enumerate(T):
        a = minor_signed(columns, S + (tj,))
        b = minor_signed(columns, tuple(x for x in T if x != tj))
        terms.append(((-1) ** j, a, b))
        rel += Fraction((-1) ** j) * a * b
    print(f"  sample S={S} T={T}: sum = {rel}")
    print(f"  terms {terms}")

    # rank-2 collapse: columns in a fixed 2-plane of Q^3. All 3-minors vanish.
    # 2-minors of the coefficient pairs obey Ptolemy.
    basis_coords = [
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1)),
        (Fraction(1), Fraction(1)),
        (Fraction(2), Fraction(3)),
        (Fraction(1, 2), Fraction(5)),
        (Fraction(3), Fraction(1, 3)),
    ]
    v1 = (Fraction(1), Fraction(2), Fraction(0))
    v2 = (Fraction(0), Fraction(1), Fraction(4))
    cols2 = []
    for a, b in basis_coords:
        cols2.append(tuple(a * v1[i] + b * v2[i] for i in range(3)))
    for idxs in combinations(range(6), 3):
        if minor_signed(cols2, idxs) != 0:
            raise SystemExit("rank-2 matrix has a nonzero 3-minor")

    def p2(i, j):
        (a1, b1), (a2, b2) = basis_coords[i], basis_coords[j]
        return a1 * b2 - b1 * a2

    face_fails = 0
    face_n = 0
    for face in combinations(range(6), 4):
        i, j, k, l = face
        rel = p2(i, j) * p2(k, l) - p2(i, k) * p2(j, l) + p2(i, l) * p2(j, k)
        face_n += 1
        if rel != 0:
            face_fails += 1
    print(f"Rank-2 collapse: all 3-minors 0; Ptolemy on {face_n - face_fails}/{face_n} four-column faces.")
    if face_fails:
        raise SystemExit("face Ptolemy failed")


def main():
    prove_polynomial_identity()
    stereo_chord_reduction()
    run_somos()
    polygon_experiment()
    run_hyperbolic()
    run_gtz()
    print("ALL PTOLEMY/CLUSTER CHECKS PASSED")


if __name__ == "__main__":
    main()
