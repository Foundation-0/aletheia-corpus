#!/usr/bin/env python3
"""Exact certificate for the width-3 two-wall exhaustion theorem.

Ground field Q. Standard library only (int and fractions.Fraction).
No float literals, no bare assertions: failures raise AssertionError by hand
so python -O and python without -O take the same path.

The vector field on Q^{Z/NZ} is
    (P u)_k = u_{k+1} u_{k+2} - u_{k-2} u_{k-1}
            = mu_{k+1} - mu_{k-2},   mu_k = u_k u_{k+1}.

Proved layer (all N >= 4): the homogeneous quadratic integrals are exactly
the products of the gcd(3, N) step-3 coset charges, direct-sum the gcd(2, N)
parity energies.

Predicted layer: in every degree the integral space equals the free
polynomial ring on those generators. Certified here on a fixed range;
not claimed as a proof for every degree.
"""

from fractions import Fraction
import itertools
import sys


DISCOVERY_NS = (4, 5, 6, 7, 8, 9, 10)
HELDOUT_NS = (11, 12, 13, 14, 15, 16, 18, 21)
# Wall-condition corank only. These lengths were not used to guess the formula.
WALL_EXTRA_NS = (22, 24, 25, 27, 30)
PRIMES = (1000000007, 1000000009)
# Hilbert prediction. Discovery degrees were read first; the rest are held out.
HILBERT_DISCOVERY = ((4, 3), (5, 3), (6, 3), (7, 3), (4, 4), (5, 4), (6, 4), (7, 4))
HILBERT_HELDOUT = (
    (8, 3), (9, 3), (11, 3), (12, 3), (15, 3),
    (8, 4), (9, 4), (10, 4),
    (8, 5), (9, 5),
    (5, 6), (6, 6), (7, 6),
)

# d/dt of sum_i u_i u_{i+1} at the integer point u_i = i+1.
# Energy derivative at the same point is 0. These literals are frozen
# predictions; the script recomputes them.
WITNESS_DA = {
    5: -20,
    6: -36,
    8: -80,
    11: -176,
    12: -216,
    15: -360,
    16: -416,
    21: -756,
}

# d/dt of sum u_i^2 at u_i = i+1 for non-constant weights.
# alt: w_i = 1 if i even else 3. ramp: w_i = i+1.
WEIGHTED_BREAKS = (
    (5, "alt", 88),
    (5, "ramp", 140),
    (6, "alt", -240),
    (6, "ramp", 360),
)


def fail(msg):
    raise AssertionError(msg)


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def predicted_dim(n):
    g = gcd(3, n)
    p2 = gcd(2, n)
    return g * (g + 1) // 2 + p2


def mod6_dim(n):
    """Closed residue table: N mod 6 -> dimension, for N >= 4."""
    table = (8, 2, 3, 7, 3, 2)
    return table[n % 6]


def coset_indices(n, r):
    g = gcd(3, n)
    out = []
    x = r
    steps = n // g
    for _ in range(steps):
        out.append(x % n)
        x += 3
    return out


def add_coeff(dest, key, val):
    if val == 0:
        return
    dest[key] = dest.get(key, 0) + val
    if dest[key] == 0:
        del dest[key]


def form_charge_product(n, r, s):
    """Polynomial L_r * L_s, with L_t = sum of u on the t-th step-3 coset.

    Coefficients: c_ii for u_i^2, c_ij for u_i u_j (i < j).
    """
    a = coset_indices(n, r)
    b = coset_indices(n, s)
    q = {}
    if r == s:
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
                if x > y:
                    x, y = y, x
                add_coeff(q, (x, y), 1)
    return q


def form_energy(n, parity):
    """parity is 0, 1, or None (all sites). Coefficient 1 on each square."""
    q = {}
    for i in range(n):
        if parity is None or (i % 2) == parity:
            q[(i, i)] = 1
    return q


def basis_forms(n):
    """Explicit quadratic integrals. Returns a list of (name, coeff dict)."""
    g = gcd(3, n)
    forms = []
    for r in range(g):
        for s in range(r, g):
            forms.append(("L%d*L%d" % (r, s), form_charge_product(n, r, s)))
    if n % 2 == 0:
        forms.append(("E_even", form_energy(n, 0)))
        forms.append(("E_odd", form_energy(n, 1)))
    else:
        forms.append(("E", form_energy(n, None)))
    return forms


def cubic_image(n, quad, weight=None):
    """Lie derivative of a quadratic along P, as a cubic coeff dict.

    weight is None for the unweighted field. Otherwise P uses
        w_{k+1} u_{k+1} u_{k+2} - w_{k-2} u_{k-2} u_{k-1}.
    """
    cub = {}
    # Pre-group the gradient contributions by the differentiated index.
    grads = [[] for _ in range(n)]
    for (i, j), c in quad.items():
        if i == j:
            grads[i].append((i, 2 * c))
        else:
            grads[i].append((j, c))
            grads[j].append((i, c))
    for k in range(n):
        terms = (
            ((k + 1) % n, (k + 2) % n, 1, (k + 1) % n),
            ((k - 2) % n, (k - 1) % n, -1, (k - 2) % n),
        )
        for a, b, sign, w_at in terms:
            if weight is None:
                w = 1
            else:
                w = weight[w_at]
            if w == 0:
                continue
            for var, gc in grads[k]:
                mon = tuple(sorted((var, a, b)))
                add_coeff(cub, mon, sign * w * gc)
    return cub


def require_invariant(n, quad, name):
    image = cubic_image(n, quad)
    if image:
        sample = sorted(image.items())[:4]
        fail("%s is not invariant on N=%d, sample %s" % (name, n, sample))


def hessian(n, quad):
    """H_ij = d^2 Q / du_i du_j. Off-diagonal H_ij = c_ij, diagonal H_ii = 2 c_ii."""
    h = [[0 for _ in range(n)] for _ in range(n)]
    for (i, j), c in quad.items():
        if i == j:
            h[i][i] = 2 * c
        else:
            h[i][j] = c
            h[j][i] = c
    return h


def require_wall_relations(n, quad, name):
    """Necessary row relations from the two-site monomials, N >= 4."""
    h = hessian(n, quad)
    for a in range(n):
        left = h[a][(a - 1) % n]
        right = h[a][(a + 2) % n]
        if left != right:
            fail(
                "R1 failed for %s on N=%d at a=%d: H[a,a-1]=%s H[a,a+2]=%s"
                % (name, n, a, left, right)
            )
        left = h[a][(a + 1) % n]
        right = h[a][(a - 2) % n]
        if left != right:
            fail(
                "R2 failed for %s on N=%d at a=%d: H[a,a+1]=%s H[a,a-2]=%s"
                % (name, n, a, left, right)
            )


def pair_index(n):
    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    return pairs, {p: i for i, p in enumerate(pairs)}


def form_vector(n, quad, index):
    v = [Fraction(0) for _ in range(len(index))]
    for key, c in quad.items():
        v[index[key]] = Fraction(c)
    return v


def rank_rows(rows):
    """Exact rank over Q of a list of Fraction-rows."""
    if not rows:
        return 0
    a = [row[:] for row in rows]
    nrows = len(a)
    ncols = len(a[0])
    r = 0
    c = 0
    while r < nrows and c < ncols:
        piv = None
        for i in range(r, nrows):
            if a[i][c] != 0:
                piv = i
                break
        if piv is None:
            c += 1
            continue
        a[r], a[piv] = a[piv], a[r]
        pv = a[r][c]
        for j in range(c, ncols):
            a[r][j] /= pv
        for i in range(nrows):
            if i != r and a[i][c] != 0:
                f = a[i][c]
                for j in range(c, ncols):
                    a[i][j] -= f * a[r][j]
        r += 1
        c += 1
    return r


def require_independent(n, forms):
    _pairs, index = pair_index(n)
    rows = [form_vector(n, quad, index) for _name, quad in forms]
    rk = rank_rows(rows)
    if rk != len(forms):
        fail("basis rank %d != count %d on N=%d" % (rk, len(forms), n))
    if rk != predicted_dim(n):
        fail("basis rank %d != predicted %d on N=%d" % (rk, predicted_dim(n), n))


def decoy_distance(n, dist):
    q = {}
    for i in range(n):
        j = (i + dist) % n
        if i == j:
            continue
        x, y = (i, j) if i < j else (j, i)
        # each unordered pair is seen twice as i runs; store once
        q[(x, y)] = 1
    return q


def require_decoy_not_invariant(n):
    decoy = decoy_distance(n, 2)
    image = cubic_image(n, decoy)
    if not image:
        fail("distance-2 pairing is unexpectedly invariant on N=%d" % n)


def point_derivative_energy(n, u, weight=None):
    total = 0
    for k in range(n):
        w_plus = 1 if weight is None else weight[(k + 1) % n]
        w_minus = 1 if weight is None else weight[(k - 2) % n]
        pk = (
            w_plus * u[(k + 1) % n] * u[(k + 2) % n]
            - w_minus * u[(k - 2) % n] * u[(k - 1) % n]
        )
        total += u[k] * pk
    return 2 * total


def point_derivative_adjacent(n, u):
    total = 0
    for k in range(n):
        pk = u[(k + 1) % n] * u[(k + 2) % n] - u[(k - 2) % n] * u[(k - 1) % n]
        total += pk * (u[(k + 1) % n] + u[(k - 1) % n])
    return total


def charge_values(n, u):
    g = gcd(3, n)
    vals = []
    for r in range(g):
        s = 0
        for i in coset_indices(n, r):
            s += u[i]
        vals.append(s)
    return vals


def eval_energy(n, u, parity):
    s = 0
    for i in range(n):
        if parity is None or i % 2 == parity:
            s += u[i] * u[i]
    return s


def require_separation_witness(n):
    """u_0=1, u_3=-1 lies in every coset-charge kernel and has positive energy.

    Squares-only forms with disjoint even/odd support cannot lie in the
    charge-product span once cosets have size at least 2, which holds for N>=4.
    This witness makes the charge kernel concrete.
    """
    if n < 4:
        fail("separation witness requires N>=4")
    u = [0 for _ in range(n)]
    u[0] = 1
    u[3] = -1
    charges = charge_values(n, u)
    for r, val in enumerate(charges):
        if val != 0:
            fail("charge L%d = %s on separation witness N=%d" % (r, val, n))
    energy = eval_energy(n, u, None)
    if energy != 2:
        fail("separation energy %s != 2 on N=%d" % (energy, n))
    if n % 2 == 0:
        even = eval_energy(n, u, 0)
        odd = eval_energy(n, u, 1)
        if even != 1 or odd != 1:
            fail("parity split even=%s odd=%s on N=%d" % (even, odd, n))


def lie_map_nullity_mod(n, prime):
    """Nullity over F_p of the map from quadratic coeffs to cubic coeffs.

    Matrix entries are the integer structure constants of the Lie derivative.
    rank over F_p is at most the rank over Q, so the modular nullity is an
    upper bound on the rational nullity.
    """
    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    cubs = list(itertools.combinations_with_replacement(range(n), 3))
    ci = {m: i for i, m in enumerate(cubs)}
    nq = len(pairs)
    rows = [dict() for _ in range(len(cubs))]
    for col, (i, j) in enumerate(pairs):
        quad = {(i, j): 1}
        image = cubic_image(n, quad)
        for mon, val in image.items():
            red = val % prime
            if red:
                rows[ci[mon]][col] = red
    live = [row for row in rows if row]
    nrows = len(live)
    r = 0
    for c in range(nq):
        piv = None
        for i in range(r, nrows):
            if live[i].get(c, 0):
                piv = i
                break
        if piv is None:
            continue
        live[r], live[piv] = live[piv], live[r]
        pv = live[r][c]
        inv = pow(pv, prime - 2, prime)
        scaled = {j: (vj * inv) % prime for j, vj in live[r].items()}
        live[r] = scaled
        for i in range(nrows):
            if i == r:
                continue
            f = live[i].get(c, 0)
            if not f:
                continue
            ri = live[i]
            for j, vj in scaled.items():
                ri[j] = (ri.get(j, 0) - f * vj) % prime
                if ri[j] == 0 and j in ri:
                    del ri[j]
        r += 1
    return nq - r


def require_exhaustion(n):
    pred = predicted_dim(n)
    nulls = []
    for prime in PRIMES:
        nul = lie_map_nullity_mod(n, prime)
        nulls.append(nul)
        if nul != pred:
            fail(
                "modular nullity %d != predicted %d on N=%d prime %d"
                % (nul, pred, n, prime)
            )
    if nulls[0] != nulls[1]:
        fail("primes disagree on N=%d: %s" % (n, nulls))


def require_n3_boundary():
    """N=3 is the stated exception: P vanishes, so the formula does not apply."""
    n = 3
    # Every quadratic monomial's image is empty because the two flux terms coincide.
    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    for i, j in pairs:
        image = cubic_image(n, {(i, j): 1})
        if image:
            fail("N=3 vector field is not identically zero on monomial %s,%s" % (i, j))
    naive = predicted_dim(3)
    ambient = n * (n + 1) // 2
    if naive != 7 or ambient != 6:
        fail("N=3 boundary arithmetic naive=%d ambient=%d" % (naive, ambient))
    if naive == ambient:
        fail("N=3 was expected to overcount")


def weight_pattern(n, kind):
    if kind == "alt":
        return [1 if i % 2 == 0 else 3 for i in range(n)]
    if kind == "ramp":
        return [i + 1 for i in range(n)]
    fail("unknown weight kind %s" % kind)


def require_weighted_breaks():
    for n, kind, expected in WEIGHTED_BREAKS:
        u = [i + 1 for i in range(n)]
        w = weight_pattern(n, kind)
        got = point_derivative_energy(n, u, w)
        if got != expected:
            fail(
                "weighted break N=%d %s: got %s expected %s" % (n, kind, got, expected)
            )
        if got == 0:
            fail("weighted break vanished N=%d %s" % (n, kind))
        # Constant weights still conserve energy: the scalar factors out.
        const = point_derivative_energy(n, u, [5 for _ in range(n)])
        if const != 0:
            fail("constant weight broke energy on N=%d: %s" % (n, const))


def require_witnesses():
    for n, expected in sorted(WITNESS_DA.items()):
        u = [i + 1 for i in range(n)]
        de = point_derivative_energy(n, u, None)
        da = point_derivative_adjacent(n, u)
        if de != 0:
            fail("energy witness N=%d gave %s" % (n, de))
        if da != expected:
            fail("adjacent witness N=%d gave %s expected %s" % (n, da, expected))


def check_family(ns, label):
    for n in ns:
        if predicted_dim(n) != mod6_dim(n):
            fail("mod6 table mismatch on N=%d" % n)
        forms = basis_forms(n)
        if len(forms) != predicted_dim(n):
            fail("%s count mismatch on N=%d" % (label, n))
        for name, quad in forms:
            require_invariant(n, quad, name)
            require_wall_relations(n, quad, name)
        require_independent(n, forms)
        require_decoy_not_invariant(n)
        require_separation_witness(n)
        require_exhaustion(n)


def binom(n, k):
    if k < 0 or n < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    if k > n - k:
        k = n - k
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r


def hilbert_dim(n, deg):
    """Dimension of the degree-d piece of Q[L_0..L_{g-1}, E_*]."""
    g = gcd(3, n)
    p2 = gcd(2, n)
    total = 0
    for k in range(deg // 2 + 1):
        rem = deg - 2 * k
        total += binom(rem + g - 1, rem) * binom(k + p2 - 1, k)
    return total


def linear_kernel_nullity(n):
    """Nullity of c |-> (c_{j-1} - c_{j+2})_j, the linear invariance conditions."""
    rows = []
    for j in range(n):
        row = [Fraction(0) for _ in range(n)]
        row[(j - 1) % n] += 1
        row[(j + 2) % n] -= 1
        rows.append(row)
    return n - rank_rows(rows)


def require_linear_exhaustion(n):
    g = gcd(3, n)
    nul = linear_kernel_nullity(n)
    if nul != g:
        fail("linear kernel dim %d != gcd(3,%d)=%d" % (nul, n, g))
    linear_charge_is_invariant(n)


def jacobian_rank(n):
    """Rank of d(L_r, E_*) at u_i = i+1. Full rank iff algebraic independence."""
    g = gcd(3, n)
    rows = []
    for r in range(g):
        row = [Fraction(0) for _ in range(n)]
        for i in coset_indices(n, r):
            row[i] = Fraction(1)
        rows.append(row)
    u = [i + 1 for i in range(n)]
    if n % 2 == 0:
        parities = (0, 1)
    else:
        parities = (None,)
    for parity in parities:
        row = [Fraction(0) for _ in range(n)]
        for i in range(n):
            if parity is None or i % 2 == parity:
                row[i] = Fraction(2 * u[i])
        rows.append(row)
    return rank_rows(rows)


def require_algebraic_independence(n):
    g = gcd(3, n)
    p2 = gcd(2, n)
    rk = jacobian_rank(n)
    if rk != g + p2:
        fail("jacobian rank %d != %d generators on N=%d" % (rk, g + p2, n))


def require_weight_identity(n):
    """d/dt sum u_k^2 = sum_j 2 (w_{j+1}-w_j) u_j u_{j+1} u_{j+2} under leg weights.

    Checked on each Dirac weight, hence on every weight by linearity.
    """
    energy = form_energy(n, None)
    for s in range(n):
        weight = [0 for _ in range(n)]
        weight[s] = 1
        image = cubic_image(n, energy, weight)
        expected = {}
        for j in range(n):
            coeff = 2 * (weight[(j + 1) % n] - weight[j])
            if coeff == 0:
                continue
            mon = tuple(sorted((j, (j + 1) % n, (j + 2) % n)))
            add_coeff(expected, mon, coeff)
        if image != expected:
            fail(
                "weight identity failed N=%d site=%d got %s expected %s"
                % (n, s, sorted(image.items())[:6], sorted(expected.items())[:6])
            )


def wall_condition_corank(n, prime):
    """Corank over F_p of the two-wall conditions (R1), (R2), (S), (B)."""
    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    index = {pair: i for i, pair in enumerate(pairs)}

    def key(i, j):
        if i > j:
            i, j = j, i
        return (i, j)

    rows = []

    def push(terms):
        acc = {}
        for pair, val in terms:
            if val == 0:
                continue
            col = index[pair]
            acc[col] = (acc.get(col, 0) + val) % prime
            if acc[col] == 0:
                del acc[col]
        if acc:
            rows.append(acc)

    for a in range(n):
        push([(key(a, (a - 1) % n), 1), (key(a, (a + 2) % n), -1)])
        push([(key(a, (a + 1) % n), 1), (key(a, (a - 2) % n), -1)])
        push([
            ((a, a), 2),
            (((a + 2) % n, (a + 2) % n), -2),
            (key((a - 1) % n, (a + 2) % n), 1),
            (key(a, (a + 3) % n), -1),
        ])
        blocked = {a, (a + 1) % n, (a + 2) % n, (a + 3) % n}
        for j in range(n):
            if j in blocked:
                continue
            push([(key(a, j), 1), (key((a + 3) % n, j), -1)])
    live = rows
    nrows = len(live)
    ncols = len(pairs)
    rank = 0
    for col in range(ncols):
        piv = None
        for i in range(rank, nrows):
            if live[i].get(col, 0):
                piv = i
                break
        if piv is None:
            continue
        live[rank], live[piv] = live[piv], live[rank]
        pv = live[rank][col]
        inv = pow(pv, prime - 2, prime)
        scaled = {j: (vj * inv) % prime for j, vj in live[rank].items()}
        live[rank] = scaled
        for i in range(nrows):
            if i == rank:
                continue
            factor = live[i].get(col, 0)
            if not factor:
                continue
            ri = live[i]
            for j, vj in scaled.items():
                ri[j] = (ri.get(j, 0) - factor * vj) % prime
                if ri[j] == 0:
                    ri.pop(j, None)
        rank += 1
    return ncols - rank


def require_wall_corank(n):
    pred = predicted_dim(n)
    got = []
    for prime in PRIMES:
        cor = wall_condition_corank(n, prime)
        got.append(cor)
        if cor != pred:
            fail("wall corank %d != %d on N=%d prime %d" % (cor, pred, n, prime))
    if got[0] != got[1]:
        fail("wall primes disagree on N=%d: %s" % (n, got))


def lie_nullity_degree(n, deg, prime):
    """Nullity over F_p of Lie_P on homogeneous polynomials of degree deg."""
    domain = list(itertools.combinations_with_replacement(range(n), deg))
    codomain = list(itertools.combinations_with_replacement(range(n), deg + 1))
    ci = {mon: i for i, mon in enumerate(codomain)}
    rows = [dict() for _ in codomain]
    for col, mon in enumerate(domain):
        counts = {}
        for var in mon:
            counts[var] = counts.get(var, 0) + 1
        image = {}
        for var, mult in counts.items():
            rem = []
            removed = False
            for x in mon:
                if x == var and not removed:
                    removed = True
                    continue
                rem.append(x)
            legs = (
                ((var + 1) % n, (var + 2) % n, 1),
                ((var - 2) % n, (var - 1) % n, -1),
            )
            for b, c, sign in legs:
                key = tuple(sorted(rem + [b, c]))
                val = (sign * mult) % prime
                if val == 0:
                    continue
                image[key] = (image.get(key, 0) + val) % prime
                if image[key] == 0:
                    del image[key]
        for key, val in image.items():
            rows[ci[key]][col] = val
    live = [row for row in rows if row]
    nrows = len(live)
    rank = 0
    for col in range(len(domain)):
        piv = None
        for i in range(rank, nrows):
            if live[i].get(col, 0):
                piv = i
                break
        if piv is None:
            continue
        live[rank], live[piv] = live[piv], live[rank]
        pv = live[rank][col]
        inv = pow(pv, prime - 2, prime)
        scaled = {j: (vj * inv) % prime for j, vj in live[rank].items()}
        live[rank] = scaled
        for i in range(nrows):
            if i == rank:
                continue
            factor = live[i].get(col, 0)
            if not factor:
                continue
            ri = live[i]
            for j, vj in scaled.items():
                ri[j] = (ri.get(j, 0) - factor * vj) % prime
                if ri[j] == 0:
                    ri.pop(j, None)
        rank += 1
    return len(domain) - rank


def require_hilbert(pairs, label):
    bits = []
    for n, deg in pairs:
        pred = hilbert_dim(n, deg)
        nulls = []
        for prime in PRIMES:
            nul = lie_nullity_degree(n, deg, prime)
            nulls.append(nul)
            if nul != pred:
                fail(
                    "hilbert %s d=%d N=%d prime %d nullity %d != %d"
                    % (label, deg, n, prime, nul, pred)
                )
        if nulls[0] != nulls[1]:
            fail("hilbert primes disagree %s N=%d d=%d" % (label, n, deg))
        bits.append("%d:d%d:%d" % (n, deg, pred))
    return bits


def require_rational_quadratic_nullity(n):
    """Exact nullity over Q of Lie_P on quadratics. Independent of the primes."""
    pairs = list(itertools.combinations_with_replacement(range(n), 2))
    cubs = list(itertools.combinations_with_replacement(range(n), 3))
    ci = {mon: i for i, mon in enumerate(cubs)}
    mat = []
    for i, j in pairs:
        row = [Fraction(0) for _ in cubs]
        image = cubic_image(n, {(i, j): 1})
        for mon, val in image.items():
            row[ci[mon]] = Fraction(val)
        mat.append(row)
    # rank_rows ranks its input rows. Each row above is one quadratic monomial's image,
    # so the row-rank is the rank of the transpose, equal to the rank of the map.
    rk = rank_rows(mat)
    nul = len(pairs) - rk
    if nul != predicted_dim(n):
        fail("rational quadratic nullity %d != %d on N=%d" % (nul, predicted_dim(n), n))


def linear_charge_is_invariant(n):
    """d/dt L_r is the zero quadratic polynomial."""
    g = gcd(3, n)
    # d/dt L_r = sum_{i in coset r} P_i, a quadratic form.
    # Coefficient of u_a u_b in P_k is +1 if {a,b}={k+1,k+2}, -1 if {a,b}={k-2,k-1}.
    for r in range(g):
        quad = {}
        for k in coset_indices(n, r):
            a, b = (k + 1) % n, (k + 2) % n
            x, y = (a, b) if a < b else (b, a)
            if x == y:
                add_coeff(quad, (x, x), 1)
            else:
                add_coeff(quad, (x, y), 1)
            a, b = (k - 2) % n, (k - 1) % n
            x, y = (a, b) if a < b else (b, a)
            if x == y:
                add_coeff(quad, (x, x), -1)
            else:
                add_coeff(quad, (x, y), -1)
        if quad:
            fail("linear charge L%d not invariant on N=%d: %s" % (r, n, sorted(quad.items())[:6]))


def main():
    all_ns = DISCOVERY_NS + HELDOUT_NS
    for n in all_ns:
        require_linear_exhaustion(n)
        require_algebraic_independence(n)
        require_weight_identity(n)
        require_wall_corank(n)
    for n in WALL_EXTRA_NS:
        if predicted_dim(n) != mod6_dim(n):
            fail("mod6 table mismatch on extra N=%d" % n)
        require_wall_corank(n)
        require_linear_exhaustion(n)
        require_algebraic_independence(n)
    for n in DISCOVERY_NS:
        require_rational_quadratic_nullity(n)
    check_family(DISCOVERY_NS, "discovery")
    check_family(HELDOUT_NS, "heldout")
    require_witnesses()
    require_weighted_breaks()
    require_n3_boundary()
    hilbert_d = require_hilbert(HILBERT_DISCOVERY, "discovery")
    hilbert_h = require_hilbert(HILBERT_HELDOUT, "heldout")

    disc = " ".join("%d:%d" % (n, predicted_dim(n)) for n in DISCOVERY_NS)
    hold = " ".join("%d:%d" % (n, predicted_dim(n)) for n in HELDOUT_NS)
    extra = " ".join("%d:%d" % (n, predicted_dim(n)) for n in WALL_EXTRA_NS)
    witness = " ".join(
        "N=%d:%d" % (n, WITNESS_DA[n]) for n in (11, 12, 15, 16, 21)
    )
    lines = [
        "FOUNDRY_W6 width3_two_wall",
        "discovery_dims " + disc,
        "heldout_dims " + hold,
        "wall_extra_dims " + extra,
        "modular_primes %d %d" % PRIMES,
        "witness_dE 0",
        "witness_dA " + witness,
        "weighted_break N=5 alt:88 ramp:140 N=6 alt:-240 ramp:360",
        "weight_identity coeff 2(w_{j+1}-w_j) on each consecutive triple",
        "n3_boundary excluded naive:7 ambient:6 field:0",
        "rational_quadratic_nullity discovery_match",
        "hilbert_discovery " + " ".join(hilbert_d),
        "hilbert_heldout " + " ".join(hilbert_h),
        "status PASS",
    ]
    sys.stdout.write("\n".join(lines) + "\n")
    return 0


if __name__ == "__main__":
    main()
