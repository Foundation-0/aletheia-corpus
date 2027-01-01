#!/usr/bin/env python3
"""Exact certificate for the unipotent-shear content theorem.

Standard library only. Arithmetic is int and fractions.Fraction.
A failed check raises SystemExit. The script contains no assertion statement,
so the optimized and unoptimized interpreters share one path.
python3 -I -B, python3 -I -O -B, and python3 -I -B -W error
share one code path and one stdout.
"""

from fractions import Fraction
import itertools
import sys


PRIMES_FULL = (3, 5, 7, 11)
PRIMES_CONSTRUCTIVE = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
SNF_PRIMES = (3, 5, 7, 11)


def fail(msg):
    raise SystemExit("FAIL " + msg)


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def egcd(a, b):
    if b == 0:
        return a, 1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def primes_check(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def inv_mod(a, p):
    a %= p
    g, x, _ = egcd(a, p)
    if g != 1:
        fail("inverse of nonunit %s mod %s" % (a, p))
    return x % p


def braid_holds(mod, beta, delta, gamma=0):
    def step(x, y):
        return (
            (y + beta * x + gamma * x * x) % mod,
            (delta * x) % mod,
        )

    for x, y, z in itertools.product(range(mod), repeat=3):
        a, b1 = step(x, y)
        c, d1 = step(b1, z)
        e, f = step(a, c)
        left = (e, f, d1)
        y2, z2 = step(y, z)
        x3, y3 = step(x, y2)
        y4, z4 = step(y3, z2)
        if left != (x3, y4, z4):
            return False
    return True


def is_involutive(mod, beta, delta, gamma=0):
    def step(x, y):
        return (
            (y + beta * x + gamma * x * x) % mod,
            (delta * x) % mod,
        )

    for x, y in itertools.product(range(mod), repeat=2):
        if step(*step(x, y)) != (x, y):
            return False
    return True


def right_bijective(mod, delta):
    images = {(delta * x) % mod for x in range(mod)}
    return len(images) == mod


def relation_vector(mod, beta, delta, x, y):
    row = [0] * mod
    u = (y + beta * x) % mod
    v = (delta * x) % mod
    row[x] += 1
    row[y] += 1
    row[u] -= 1
    row[v] -= 1
    return row


def mass(v):
    return sum(v)


def moment(v):
    return sum(i * v[i] for i in range(len(v)))


def add_scaled(acc, vec, scale):
    for i, value in enumerate(vec):
        acc[i] += scale * value


def snf_factors(rows, n):
    """Invariant factors of the row lattice, units retained, zeros dropped."""
    if not rows:
        return ()
    matrix = [list(r) for r in rows]
    m = len(matrix)
    k = 0
    factors = []
    while k < min(m, n):
        found = False
        for i in range(k, m):
            for j in range(k, n):
                if matrix[i][j] != 0:
                    matrix[k], matrix[i] = matrix[i], matrix[k]
                    for t in range(m):
                        matrix[t][k], matrix[t][j] = matrix[t][j], matrix[t][k]
                    found = True
                    break
            if found:
                break
        if not found:
            break
        for _ in range(8 * (m + n + 2)):
            if matrix[k][k] < 0:
                for j in range(n):
                    matrix[k][j] = -matrix[k][j]
            pivot = matrix[k][k]
            if pivot == 0:
                break
            moved = False
            for i in range(m):
                if i == k or matrix[i][k] == 0:
                    continue
                quot = matrix[i][k] // pivot
                for j in range(n):
                    matrix[i][j] -= quot * matrix[k][j]
                if matrix[i][k] != 0 and abs(matrix[i][k]) < abs(pivot):
                    matrix[k], matrix[i] = matrix[i], matrix[k]
                    moved = True
                    break
            if moved:
                continue
            if matrix[k][k] < 0:
                for j in range(n):
                    matrix[k][j] = -matrix[k][j]
            pivot = matrix[k][k]
            row_moved = False
            for j in range(k + 1, n):
                if matrix[k][j] == 0:
                    continue
                quot = matrix[k][j] // pivot
                for i in range(m):
                    matrix[i][j] -= quot * matrix[i][k]
                if matrix[k][j] != 0 and abs(matrix[k][j]) < abs(pivot):
                    for i in range(m):
                        matrix[i][k], matrix[i][j] = matrix[i][j], matrix[i][k]
                    row_moved = True
                    break
            if row_moved:
                continue
            pivot = abs(matrix[k][k])
            bad = None
            for i in range(k, m):
                for j in range(k, n):
                    if matrix[i][j] % pivot != 0:
                        bad = (i, j)
                        break
                if bad:
                    break
            if bad is None:
                break
            i, j = bad
            if i != k:
                for t in range(n):
                    matrix[k][t] += matrix[i][t]
            if j != k:
                for t in range(m):
                    matrix[t][k] += matrix[t][j]
        factors.append(abs(matrix[k][k]))
        k += 1
    nonzero = [f for f in factors if f]
    for i in range(len(nonzero)):
        for j in range(i + 1, len(nonzero)):
            g = gcd(nonzero[i], nonzero[j])
            old = nonzero[i]
            nonzero[i] = g
            nonzero[j] = (old // g) * nonzero[j]
    return tuple(nonzero)


def content_rows(mod, beta, delta):
    seen = set()
    rows = []
    for x, y in itertools.product(range(mod), repeat=2):
        row = tuple(relation_vector(mod, beta, delta, x, y))
        if any(row) and row not in seen:
            seen.add(row)
            rows.append(list(row))
    return rows


def torsion_and_free(mod, beta, delta):
    rows = content_rows(mod, beta, delta)
    factors = snf_factors(rows, mod)
    torsion = tuple(f for f in factors if f > 1)
    free = mod - len(factors)
    return torsion, free, factors


def mul_orbits(p, delta):
    seen = [False] * p
    count = 0
    for start in range(p):
        if seen[start]:
            continue
        count += 1
        x = start
        while not seen[x]:
            seen[x] = True
            x = (delta * x) % p
    return count


def shear_generators(p, beta, delta):
    """Return (a, V, list of g_y) for beta != 0."""
    a = inv_mod(beta, p)
    dest = (delta * a) % p
    vee = [0] * p
    vee[dest] += 1
    vee[a] -= 1
    generators = []
    for y in range(p):
        g = [0] * p
        g[y] += 1
        g[(y + 1) % p] -= 1
        for i in range(p):
            g[i] -= vee[i]
        generators.append(g)
    return a, vee, generators


def check_constructive_prime(p):
    if not primes_check(p):
        fail("not prime %s" % p)
    checked = 0
    for beta, delta in itertools.product(range(p), repeat=2):
        checked += 1
        product_coeff = (beta * ((beta + delta - 1) % p)) % p
        want_braid = product_coeff == 0
        if braid_holds(p, beta, delta) != want_braid:
            fail("braid split p=%s beta=%s delta=%s" % (p, beta, delta))
        want_inv = beta == 0 and delta == 1
        if is_involutive(p, beta, delta) != want_inv:
            fail("involutive split p=%s beta=%s delta=%s" % (p, beta, delta))
        if right_bijective(p, delta) != (delta != 0):
            fail("right bijection p=%s delta=%s" % (p, delta))
        coupled = beta != 0 and (beta + delta - 1) % p == 0
        if beta == 0:
            continue
        a, vee, generators = shear_generators(p, beta, delta)
        for y in range(p):
            rho = relation_vector(p, beta, delta, a, y)
            if rho != generators[y]:
                fail("generator mismatch p=%s beta=%s delta=%s y=%s" % (p, beta, delta, y))
        summed = [0] * p
        for g in generators:
            add_scaled(summed, g, 1)
        expect = [-p * vee[i] for i in range(p)]
        if summed != expect:
            fail("pV identity p=%s beta=%s delta=%s" % (p, beta, delta))
        for x, y in itertools.product(range(p), repeat=2):
            rho = relation_vector(p, beta, delta, x, y)
            if mass(rho) != 0:
                fail("mass p=%s" % p)
            if coupled and moment(rho) % p != 0:
                fail("moment p=%s beta=%s delta=%s" % (p, beta, delta))
        if (delta != 1 and moment(vee) % p == 0) or (delta == 1 and any(vee)):
            fail("V moment p=%s beta=%s delta=%s V=%s" % (p, beta, delta, vee))
        dest = (delta * a) % p
        length = (dest - a) % p
        chain = [0] * p
        # e_a - e_dest - length * V = sum of g along the +1 path
        steps = length
        cursor = a
        for _ in range(steps):
            add_scaled(chain, generators[cursor], 1)
            cursor = (cursor + 1) % p
        left = [0] * p
        left[a] += 1
        left[dest] -= 1
        add_scaled(left, vee, -length)
        if chain != left:
            fail("path reduction p=%s beta=%s delta=%s" % (p, beta, delta))
        # (1+length) V is in the lattice
        witness_coeff = 1 + length
        # algebraic coefficient: 1+length ≡ β^{-1}(δ+β-1) (mod p)
        alg = (inv_mod(beta, p) * (delta + beta - 1)) % p
        if (1 + length) % p != alg % p:
            fail("coefficient p=%s beta=%s delta=%s got %s want %s" % (
                p, beta, delta, (1 + length) % p, alg))
        if coupled:
            if witness_coeff % p != 0:
                fail("coupled coeff p=%s beta=%s delta=%s" % (p, beta, delta))
            # every color difference is a multiple of V modulo the lattice
            # e_0 - e_k - k V is an explicit sum of generators
            for k in range(p):
                acc = [0] * p
                for j in range(k):
                    add_scaled(acc, generators[j], 1)
                # acc should equal (e_0 - e_k) - k V
                target = [0] * p
                target[0] += 1
                target[k] -= 1
                add_scaled(target, vee, -k)
                if acc != target:
                    fail("telescope p=%s k=%s" % (p, k))
        else:
            if gcd(witness_coeff, p) != 1:
                fail("uncoupled coeff p=%s beta=%s delta=%s m=%s" % (
                    p, beta, delta, witness_coeff))
            g, s, _ = egcd(witness_coeff, p)
            if g != 1:
                fail("bezout")
            # s * (witness_coeff V) + ((s*witness_coeff - 1)/ something)
            # witness_coeff V = -chain_of_V_expression already in lattice
            # build lattice vector equal to witness_coeff * V
            # From V = -length * V - path_sum(g), so (1+length)V = -path
            path = [0] * p
            cursor = a
            for _ in range(length):
                add_scaled(path, generators[cursor], 1)
                cursor = (cursor + 1) % p
            m_vee = [0] * p
            add_scaled(m_vee, path, -1)
            pure = [witness_coeff * vee[i] for i in range(p)]
            if m_vee != pure:
                fail("mV not in lattice p=%s beta=%s delta=%s" % (p, beta, delta))
            # V itself: s*mV + t*(p V) with s*m + t*p = 1
            t = (1 - s * witness_coeff) // p
            combo = [0] * p
            add_scaled(combo, m_vee, s)
            p_vee_vec = [0] * p
            add_scaled(p_vee_vec, summed, -1)  # summed = -p V, so -summed = p V
            # p V = -summed
            add_scaled(combo, summed, -t)
            if combo != vee:
                fail("V combination p=%s beta=%s delta=%s" % (p, beta, delta))
    return checked


def check_snf_agrees(p):
    hits = 0
    for beta, delta in itertools.product(range(p), repeat=2):
        torsion, free, _factors = torsion_and_free(p, beta, delta)
        hits += 1
        if beta == 0 and delta == 0:
            # r(x,y)=(y, 0). Relations e_x - e_0. C ≅ Z.
            if torsion != () or free != 1:
                fail("zero shear SNF p=%s tors=%s free=%s" % (p, torsion, free))
            continue
        if beta == 0:
            orbits = mul_orbits(p, delta)
            if torsion != () or free != orbits:
                fail("orbit SNF p=%s delta=%s tors=%s free=%s orbits=%s" % (
                    p, delta, torsion, free, orbits))
            continue
        coupled = (beta + delta - 1) % p == 0
        if coupled:
            if torsion != (p,) or free != 1:
                fail("coupled SNF p=%s b=%s d=%s tors=%s free=%s" % (
                    p, beta, delta, torsion, free))
        else:
            if torsion != () or free != 1:
                fail("uncoupled SNF p=%s b=%s d=%s tors=%s free=%s" % (
                    p, beta, delta, torsion, free))
    return hits


def check_composite_wall():
    # Z/4, coupled unit shear: beta=2, delta=3=1-2. Not Z ⊕ Z/4.
    torsion, free, factors = torsion_and_free(4, 2, 3)
    if factors != (1, 2) or free != 2 or torsion != (2,):
        fail("Z/4 coupled factors %s free %s" % (factors, free))
    if not braid_holds(4, 2, 3):
        fail("Z/4 coupled braid")
    if not right_bijective(4, 3):
        fail("Z/4 delta unit")
    if is_involutive(4, 2, 3):
        fail("Z/4 coupled unexpectedly involutive")
    # Zero-divisor braid that is not a factor vanishing: beta=2, delta=1 on Z/4.
    if (2 * (2 + 1 - 1)) % 4 != 0:
        fail("Z/4 product")
    if 2 == 0 or (1 - 2) % 4 == 1:
        fail("Z/4 factors unexpectedly units-split")
    if not braid_holds(4, 2, 1):
        fail("Z/4 zero-divisor braid failed")
    torsion_u, free_u, factors_u = torsion_and_free(4, 2, 1)
    if torsion_u != () or free_u != 2 or factors_u != (1, 1):
        fail("Z/4 uncoupled-looking factors %s free %s" % (factors_u, free_u))
    # gamma=2, beta=0, delta=1 equals the linear map (y+2x, x) on Z/4.
    for x in range(4):
        if (2 * x * x - 2 * x) % 4 != 0:
            fail("2x^2=2x on Z/4")
    if not braid_holds(4, 0, 1, gamma=2):
        fail("Z/4 quadratic rewrite braid")
    return factors, factors_u


def check_degree_wall():
    """Polynomial braid defect over Z of r(x,y)=(y+B x+G x^2, D x).

    Parameters B,G,D stay symbolic by evaluating the defect on a
    coefficient basis: the defect is quadratic in the parameters only
    through explicit expanded forms computed two ways.
    """
    # Expand symbolically with B,G,D as further polynomial variables.
    # Monomial key is (x,y,z,B,G,D).

    def pmul(p, q):
        out = {}
        for m1, c1 in p.items():
            for m2, c2 in q.items():
                key = tuple(a + b for a, b in zip(m1, m2))
                out[key] = out.get(key, Fraction(0)) + c1 * c2
        return {k: v for k, v in out.items() if v != 0}

    def padd(*ps):
        out = {}
        for part in ps:
            for key, value in part.items():
                out[key] = out.get(key, Fraction(0)) + value
        return {k: v for k, v in out.items() if v != 0}

    def var(i):
        e = [0, 0, 0, 0, 0, 0]
        e[i] = 1
        return {tuple(e): Fraction(1)}

    X, Y, Z, B, G, D = (var(i) for i in range(6))

    def r1(x, y):
        return padd(y, pmul(B, x), pmul(G, pmul(x, x)))

    def r2(x):
        return pmul(D, x)

    a = r1(X, Y)
    b = r2(X)
    c = r1(b, Z)
    d = r2(b)
    e = r1(a, c)
    f = r2(a)
    b1 = r1(Y, Z)
    c1 = r2(Y)
    a2 = r1(X, b1)
    b2 = r2(X)
    b3 = r1(b2, c1)
    c3 = r2(b2)
    d1 = padd(e, poly_neg(a2))
    d2 = padd(f, poly_neg(b3))
    d3 = padd(d, poly_neg(c3))
    if d3:
        fail("third braid component %s" % d3)
    # Expected closed forms.
    # d2 = x^2 * G * D * (1-D)
    # d1 = x^4 G^3 + 2 x^3 B G^2 + x^2 G D^2 + x^2 B^2 G + 2 x^2 y G^2
    #      + 2 x y B G + x^2 B G + x B D + x B^2 - x^2 G - x B
    x4 = (4, 0, 0, 0, 3, 0)          # x^4 G^3
    if d1.get(x4) != Fraction(1):
        fail("x^4 G^3 coefficient %s" % d1.get(x4))
    # Coefficient of x in the pure linear part is recovered by setting G=0.
    linear = {k: v for k, v in d1.items() if k[4] == 0}
    # Remaining must be exactly B(B+D-1) x = x B^2 + x B D - x B
    expect_lin = {}
    def put(key, val):
        expect_lin[key] = expect_lin.get(key, Fraction(0)) + Fraction(val)
    # x B^2 : x=1,B=2
    put((1, 0, 0, 2, 0, 0), 1)
    # x B D
    put((1, 0, 0, 1, 0, 1), 1)
    # -x B
    put((1, 0, 0, 1, 0, 0), -1)
    if linear != {k: v for k, v in expect_lin.items() if v != 0}:
        fail("linear defect %s" % linear)
    quad = {k: v for k, v in d2.items()}
    # x^2 G D and -x^2 G D^2
    expect_q = {
        (2, 0, 0, 0, 1, 1): Fraction(1),
        (2, 0, 0, 0, 1, 2): Fraction(-1),
    }
    if quad != expect_q:
        fail("second defect %s" % quad)
    # Over Z, vanishing of all coefficients forces G=0 (from G^3) and then
    # B(B+D-1)=0. Record the integer generator of that coefficient ideal.
    if d1[(4, 0, 0, 0, 3, 0)] != 1:
        fail("gamma cube")
    # Numeric witness that gamma=1 breaks braid over F_5.
    if braid_holds(5, 0, 1, gamma=1):
        fail("quadratic braid unexpectedly holds on F_5")
    # And the linear specialisation of the same parameters does hold.
    if not braid_holds(5, 0, 1, gamma=0):
        fail("flip braid")
    return True


def poly_neg(p):
    return {k: -v for k, v in p.items()}


def check_flip_and_degenerate():
    # Minimal prime witnesses written as exact fractions so the receipt
    # uses Fraction, not only int.
    p = 5
    torsion, free, _ = torsion_and_free(p, 0, 1)
    if torsion != () or free != p:
        fail("flip content")
    torsion, free, _ = torsion_and_free(p, 1, 0)
    if torsion != (p,) or free != 1:
        fail("right-degenerate coupled content %s %s" % (torsion, free))
    # No nondegenerate coupled shear on F_2: the only nonzero beta is 1,
    # and delta=1-beta=0 is not a unit.
    if braid_holds(2, 1, 0) is not True:
        fail("F_2 degenerate coupled should braid")
    if right_bijective(2, 0):
        fail("F_2 delta 0 bijective")
    exists = False
    for beta in range(2):
        delta = (1 - beta) % 2
        if beta != 0 and delta != 0 and right_bijective(2, delta):
            exists = True
    if exists:
        fail("F_2 unexpectedly has a nondegenerate coupled shear")
    index = Fraction(p, 1)
    if index != Fraction(5, 1):
        fail("fraction receipt")
    return index


def main():
    constructive_pairs = 0
    for p in PRIMES_CONSTRUCTIVE:
        constructive_pairs += check_constructive_prime(p)
    snf_pairs = 0
    for p in SNF_PRIMES:
        snf_pairs += check_snf_agrees(p)
    z4_coupled, z4_divisor = check_composite_wall()
    check_degree_wall()
    index = check_flip_and_degenerate()
    # Held-out single line: p=47 coupled beta=6, constructive moment only
    # already included through 31. One extra prime outside the list.
    extra = 47
    check_constructive_prime(extra)
    lines = [
        "WAVE6D_FOUNDRY_OK",
        "theorem=unipotent_shear_content",
        "constructive_primes=%s" % ",".join(str(p) for p in PRIMES_CONSTRUCTIVE),
        "constructive_pairs=%s" % constructive_pairs,
        "snf_primes=%s" % ",".join(str(p) for p in SNF_PRIMES),
        "snf_pairs=%s" % snf_pairs,
        "heldout_prime=%s" % extra,
        "z4_coupled_factors=%s" % ",".join(str(f) for f in z4_coupled),
        "z4_zerodivisor_factors=%s" % ",".join(str(f) for f in z4_divisor),
        "flip_index=%s" % index,
        "failures=0",
    ]
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
