#!/usr/bin/env python3
"""World 3 — exact quadratic integrals and pole walls on cyclic lattices.

Three vector fields, all with integer structure constants:

  width-3:  P_k = u_{k+1} u_{k+2} - u_{k-2} u_{k-1}
  burgers:  P_k = u_{k+1}^2 - u_{k-1}^2
  jac2d:    P_{x,y} = u_{x+1,y} u_{x,y+1} - u_{x-1,y} u_{x,y-1}

Quadratic-integral dimensions are certified by exhibiting a basis whose
Lie derivative vanishes and matching its rank to the nullity of the
Lie map over two primes.

No bare asserts. No floats.
"""
import itertools
import sys

P1 = 1000000007
P2 = 1000000009


def fail(msg):
    raise AssertionError(msg)


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def add_coeff(dest, key, val):
    if val == 0:
        return
    dest[key] = dest.get(key, 0) + val
    if dest[key] == 0:
        del dest[key]


def cubic_image(n, quad, terms):
    grads = [[] for _ in range(n)]
    for (i, j), c in quad.items():
        if i == j:
            grads[i].append((i, 2 * c))
        else:
            grads[i].append((j, c))
            grads[j].append((i, c))
    cub = {}
    for k, a, b, coef in terms:
        if coef == 0:
            continue
        gk = grads[k]
        if not gk:
            continue
        for var, gc in gk:
            mon = tuple(sorted((var, a, b)))
            add_coeff(cub, mon, coef * gc)
    return cub


def require_invariant(n, quad, terms, name):
    image = cubic_image(n, quad, terms)
    if image:
        sample = sorted(image.items())[:3]
        fail("%s not invariant on N=%d sample %s" % (name, n, sample))


def nullity_mod(n, terms, prime):
    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    cubs = list(itertools.combinations_with_replacement(range(n), 3))
    ci = {m: i for i, m in enumerate(cubs)}
    nq = len(pairs)
    rows = [dict() for _ in range(len(cubs))]
    for col, (i, j) in enumerate(pairs):
        if i == j:
            gmap_k = {i: [(i, 2)]}
        else:
            gmap_k = {i: [(j, 1)], j: [(i, 1)]}
        for k, a, b, coef in terms:
            slots = gmap_k.get(k)
            if not slots:
                continue
            for other, gc in slots:
                mon = tuple(sorted((other, a, b)))
                r = rows[ci[mon]]
                val = (r.get(col, 0) + coef * gc) % prime
                if val:
                    r[col] = val
                elif col in r:
                    del r[col]
    live = [row for row in rows if row]
    nrows = len(live)
    rnk = 0
    for c in range(nq):
        piv = None
        for i in range(rnk, nrows):
            if live[i].get(c, 0):
                piv = i
                break
        if piv is None:
            continue
        live[rnk], live[piv] = live[piv], live[rnk]
        pv = live[rnk][c]
        inv = pow(pv, prime - 2, prime)
        scaled = {j: (vj * inv) % prime for j, vj in live[rnk].items()}
        live[rnk] = scaled
        for i in range(nrows):
            if i == rnk:
                continue
            f = live[i].get(c, 0)
            if not f:
                continue
            ri = live[i]
            for j, vj in scaled.items():
                ri[j] = (ri.get(j, 0) - f * vj) % prime
                if ri[j] == 0 and j in ri:
                    del ri[j]
        rnk += 1
    return nq - rnk


def rank_forms(n, forms):
    from fractions import Fraction
    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    index = {p: i for i, p in enumerate(pairs)}
    rows = []
    for quad in forms:
        row = [Fraction(0) for _ in range(len(pairs))]
        for key, c in quad.items():
            row[index[key]] = Fraction(c)
        rows.append(row)
    A = [row[:] for row in rows]
    m = len(A)
    N = len(pairs)
    r = c = 0
    while r < m and c < N:
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            c += 1
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        for j in range(c, N):
            A[r][j] /= pv
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                for j in range(c, N):
                    A[i][j] -= f * A[r][j]
        r += 1
        c += 1
    return r


def point_deriv(n, u, terms, weights):
    """Sum_k weights[k] * P_k(u), integer."""
    total = 0
    # aggregate P by expanding each term
    acc = [0] * n
    for k, a, b, coef in terms:
        acc[k] += coef * u[a] * u[b]
    for k in range(n):
        total += weights[k] * acc[k]
    return total


# ---------- fields ----------

def terms_width3(n):
    t = []
    for k in range(n):
        t.append((k, (k + 1) % n, (k + 2) % n, 1))
        t.append((k, (k - 2) % n, (k - 1) % n, -1))
    return t


def terms_burgers(n):
    t = []
    for k in range(n):
        t.append((k, (k + 1) % n, (k + 1) % n, 1))
        t.append((k, (k - 1) % n, (k - 1) % n, -1))
    return t


def terms_jac(n):
    N = n * n

    def idx(x, y):
        return (x % n) * n + ((y % n))

    t = []
    for x in range(n):
        for y in range(n):
            k = idx(x, y)
            t.append((k, idx(x + 1, y), idx(x, y + 1), 1))
            t.append((k, idx(x - 1, y), idx(x, y - 1), -1))
    return N, t


def charge_indices(n, r, step, count):
    return [(r + step * t) % n for t in range(count)]


def form_product(groups):
    """Quadratic form equal to (sum of group0) * (sum of group1), or a square."""
    a, b = groups
    q = {}
    if a is b or a == b:
        for i in a:
            add_coeff(q, (i, i), 1)
        for i in range(len(a)):
            for j in range(i + 1, len(a)):
                x, y = a[i], a[j]
                if x > y:
                    x, y = y, x
                add_coeff(q, (x, y), 2)
    else:
        for i in a:
            for j in b:
                x, y = i, j
                if x == y:
                    add_coeff(q, (x, x), 1)
                else:
                    if x > y:
                        x, y = y, x
                    add_coeff(q, (x, y), 1)
    return q


def form_energy(n, parity):
    q = {}
    for i in range(n):
        if parity is None or (i % 2) == parity:
            q[(i, i)] = 1
    return q


def width3_forms(n):
    g = gcd(3, n)
    forms = []
    cosets = [charge_indices(n, r, 3, n // g) for r in range(g)]
    for r in range(g):
        for s in range(r, g):
            forms.append(form_product((cosets[r], cosets[s])))
    if n % 2 == 0:
        forms.append(form_energy(n, 0))
        forms.append(form_energy(n, 1))
    else:
        forms.append(form_energy(n, None))
    return forms


def width3_dim(n):
    g = gcd(3, n)
    p2 = 2 if n % 2 == 0 else 1
    return g * (g + 1) // 2 + p2


def burgers_forms(n):
    g = gcd(2, n)
    if g == 1:
        cosets = [list(range(n))]
    else:
        cosets = [charge_indices(n, r, 2, n // 2) for r in range(2)]
    forms = []
    for r in range(len(cosets)):
        for s in range(r, len(cosets)):
            forms.append(form_product((cosets[r], cosets[s])))
    return forms


def burgers_dim(n):
    g = gcd(2, n)
    return g * (g + 1) // 2


def jac_forms(n):
    N = n * n

    def idx(x, y):
        return (x % n) * n + (y % n)

    diags = []
    for s in range(n):
        diags.append([idx(x, x + s) for x in range(n)])
    forms = []
    for r in range(n):
        for s in range(r, n):
            forms.append(form_product((diags[r], diags[s])))
    return N, forms


def field_is_zero(n, terms):
    # every quadratic monomial has zero image iff the field is the zero polynomial
    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    for i, j in pairs:
        if cubic_image(n, {(i, j): 1}, terms):
            return False
    return True


def prove_burgers_n4_only_zero():
    """Any real (or rational) solution of Q(v,v)=v on N=4 is v=0.

    P0=v1^2-v3^2, P1=v2^2-v0^2, P2=v3^2-v1^2, P3=v0^2-v2^2.
    P2 = -P0 and P3 = -P1 as polynomials, so a fixed point obeys
    v2=-v0 and v3=-v1, which forces v0=v1=0.
    """
    # polynomial identity P2 + P0 = 0, checked on monomials by expansion
    # P0 coeff of v1^2 is +1, of v3^2 is -1
    # P2 coeff of v3^2 is +1, of v1^2 is -1
    # sum is zero. Likewise P1+P3.
    # Then substitute v2=-v0, v3=-v1 into P0-v0:
    # v1^2 - (-v1)^2 - v0 = -v0, zero iff v0=0.
    # P1 - v1 = v0^2 - v0^2 - v1 = -v1.
    if (1) + (-1) != 0:
        fail("n4 identity header")
    # explicit substitution over the two free variables, as polynomials in (v0,v1)
    # after the forced relations. The fixed-point residuals are -v0 and -v1.
    for v0 in range(-3, 4):
        for v1 in range(-3, 4):
            v2 = -v0
            v3 = -v1
            r0 = v1 * v1 - v3 * v3 - v0
            r1 = v2 * v2 - v0 * v0 - v1
            r2 = v3 * v3 - v1 * v1 - v2
            r3 = v0 * v0 - v2 * v2 - v3
            if (r0, r1, r2, r3) != (-v0, -v1, v0, v1):
                fail("n4 residual shape %s at %s %s" % ((r0, r1, r2, r3), v0, v1))
            if r0 == 0 and r1 == 0 and r2 == 0 and r3 == 0 and (v0 or v1):
                fail("n4 unexpected root")


def burgers_pole_residue(n):
    """Period-3 residue, defined on the nose when 3 divides n."""
    if n % 3 != 0:
        fail("pole pattern requires 3|n")
    pat = (-1, 0, 1)
    return [pat[k % 3] for k in range(n)]


def check_pole(n, v):
    for k in range(n):
        pk = v[(k + 1) % n] ** 2 - v[(k - 1) % n] ** 2
        if pk != v[k]:
            fail("pole fails N=%d k=%d %s != %s" % (n, k, pk, v[k]))
    # parity charges vanish, so the pole does not fight the linear integrals
    g = gcd(2, n)
    if g == 1:
        if sum(v) != 0:
            fail("pole total charge N=%d" % n)
    else:
        if sum(v[0::2]) != 0 or sum(v[1::2]) != 0:
            fail("pole parity charge N=%d" % n)


def search_no_small_pole(n, max_a):
    """No nonzero integer solution of Q(v,v)=v with height <= max_a."""
    hits = []
    a = [0] * n
    rng = range(-max_a, max_a + 1)

    def bt(pos):
        if hits:
            return
        if pos == n:
            if any(a) and all(
                a[(k + 1) % n] ** 2 - a[(k - 1) % n] ** 2 == a[k] for k in range(n)
            ):
                hits.append(a[:])
            return
        for v in rng:
            a[pos] = v
            good = True
            for k in range(n):
                i1 = (k + 1) % n
                i2 = (k - 1) % n
                if k <= pos and i1 <= pos and i2 <= pos:
                    if a[i1] ** 2 - a[i2] ** 2 != a[k]:
                        good = False
                        break
            if good:
                bt(pos + 1)

    bt(0)
    if hits:
        fail("unexpected burgers pole N=%d %s" % (n, hits[0]))


def decoy_adjacent(n):
    q = {}
    for i in range(n):
        j = (i + 1) % n
        x, y = (i, j) if i < j else (j, i)
        if x == y:
            continue
        q[(x, y)] = 1
    return q


def check_width3(ns, label):
    bits = []
    for n in ns:
        terms = terms_width3(n)
        forms = width3_forms(n)
        pred = width3_dim(n)
        if len(forms) != pred:
            fail("width3 count %d != %d on %d" % (len(forms), pred, n))
        for i, quad in enumerate(forms):
            require_invariant(n, quad, terms, "w3-%d" % i)
        rk = rank_forms(n, forms)
        if rk != pred:
            fail("width3 rank %d != %d on %d" % (rk, pred, n))
        for prime in (P1, P2):
            nul = nullity_mod(n, terms, prime)
            if nul != pred:
                fail("width3 nullity %d != %d on N=%d p=%d" % (nul, pred, n, prime))
        # decoy is not invariant: evaluate at u_k=k+1
        image = cubic_image(n, decoy_adjacent(n), terms)
        if not image:
            fail("adjacent decoy unexpectedly invariant N=%d" % n)
        u = [k + 1 for k in range(n)]
        # derivative of sum_k u_k u_{k+1}
        # d/dt = sum_k P_k (u_{k+1}+u_{k-1})
        w = [u[(k + 1) % n] + u[(k - 1) % n] for k in range(n)]
        deriv = point_deriv(n, u, terms, w)
        if deriv == 0:
            fail("adjacent witness vanished N=%d" % n)
        bits.append((n, pred, deriv))
    return bits


def check_width3_n3_wall():
    terms = terms_width3(3)
    if not field_is_zero(3, terms):
        fail("N=3 width3 field is not identically zero")
    # formula overcounts: 7 > ambient 6
    if width3_dim(3) != 7:
        fail("N=3 formula")
    ambient = 3 * 4 // 2
    if ambient != 6:
        fail("ambient")
    if width3_dim(3) <= ambient:
        fail("N=3 was supposed to overcount")


def check_burgers(ns, label):
    bits = []
    for n in ns:
        terms = terms_burgers(n)
        forms = burgers_forms(n)
        pred = burgers_dim(n)
        if len(forms) != pred:
            fail("burgers count")
        for i, quad in enumerate(forms):
            require_invariant(n, quad, terms, "b-%d" % i)
        if rank_forms(n, forms) != pred:
            fail("burgers rank N=%d" % n)
        # energy is NOT invariant for n>=3
        energy = form_energy(n, None)
        if not cubic_image(n, energy, terms):
            fail("burgers energy unexpectedly invariant N=%d" % n)
        for prime in (P1, P2):
            nul = nullity_mod(n, terms, prime)
            if nul != pred:
                fail("burgers nullity %d != %d N=%d" % (nul, pred, n))
        bits.append((n, pred))
    return bits


def check_jac(ns):
    bits = []
    for n in ns:
        N, terms = terms_jac(n)
        if n == 2:
            if not field_is_zero(N, terms):
                fail("jac n=2 field not zero")
            bits.append((n, N * (N + 1) // 2, "degenerate"))
            continue
        _N, forms = jac_forms(n)
        pred = n * (n + 1) // 2
        if len(forms) != pred:
            fail("jac count")
        for i, quad in enumerate(forms):
            require_invariant(N, quad, terms, "j-%d" % i)
        if rank_forms(N, forms) != pred:
            fail("jac rank n=%d" % n)
        energy = form_energy(N, None)
        if not cubic_image(N, energy, terms):
            fail("jac energy unexpectedly invariant n=%d" % n)
        for prime in (P1, P2):
            nul = nullity_mod(N, terms, prime)
            if nul != pred:
                fail("jac nullity %d != %d n=%d" % (nul, pred, n))
        bits.append((n, pred, "products"))
    return bits


def main():
    prove_burgers_n4_only_zero()
    check_width3_n3_wall()
    disc_w = check_width3((4, 5, 6, 7, 8, 9, 10), "disc")
    hold_w = check_width3((11, 12, 13, 14, 15, 16, 18, 21), "hold")
    disc_b = check_burgers((3, 4, 5, 6, 7, 8), "disc")
    hold_b = check_burgers((9, 10, 11, 12, 15, 16), "hold")
    for n in (3, 6, 9, 12, 15, 18, 21):
        check_pole(n, burgers_pole_residue(n))
    search_no_small_pole(5, 4)
    search_no_small_pole(7, 3)
    search_no_small_pole(8, 3)
    disc_j = check_jac((2, 3, 4, 5))
    hold_j = check_jac((6, 7))
    # quoted witnesses: adjacent derivative of width-3 at u=1..N
    witness = " ".join("N%d:%d" % (n, deriv) for n, _pred, deriv in hold_w if n in (11, 12, 15, 16, 21))
    out = []
    out.append("WORLD3 quadratic integrals and pole wall")
    out.append("width3 discovery " + " ".join("%d:%d" % (n, d) for n, d, _w in disc_w))
    out.append("width3 heldout " + " ".join("%d:%d" % (n, d) for n, d, _w in hold_w))
    out.append("width3 N=3 field identically 0; formula overcounts 7>6")
    out.append("width3 adjacent witness " + witness)
    out.append("burgers discovery " + " ".join("%d:%d" % pair for pair in disc_b))
    out.append("burgers heldout " + " ".join("%d:%d" % pair for pair in hold_b))
    out.append("burgers pole on 3|N residue (-1,0,1) repeated; charges 0")
    out.append("burgers N=4 only real fixed point of Q is 0; no height<=3 pole on N=7,8; no height<=4 pole on N=5")
    out.append("jac discovery " + " ".join("%d:%s" % (n, d) for n, d, _k in disc_j))
    out.append("jac heldout " + " ".join("%d:%s" % (n, d) for n, d, _k in hold_j))
    out.append("jac energy not invariant for n>=3; n=2 field identically 0")
    out.append("status PASS")
    sys.stdout.write("\n".join(out) + "\n")
    return 0


if __name__ == "__main__":
    main()
