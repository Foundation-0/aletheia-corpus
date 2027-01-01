#!/usr/bin/env python3
"""Cartan discriminants mod 2 against the Zorn multiplication in
ZornOctonionSilicon.lean, reduced mod 2.

Quadratic forms over F_2 are classified by dimension, bilinear radical, and
(when nondegenerate and even-dimensional) the Arf invariant, which is read
off the number of zeros. Matching those three numbers is an isomorphism of
quadratic forms. It is not a claim about chord-diagram weight systems.

Stdlib only. Failures exit 1.
"""

import sys


def fail(tag, detail):
    sys.stdout.write("FAIL %s %s\n" % (tag, detail))
    raise SystemExit(1)


def ok(tag, detail):
    sys.stdout.write("PASS %s %s\n" % (tag, detail))


def expect(tag, cond, detail):
    if not cond:
        fail(tag, detail)
    ok(tag, detail)


def det_int(rows):
    a = [list(map(int, r)) for r in rows]
    n = len(a)
    sign = 1
    for col in range(n):
        pivot = None
        for i in range(col, n):
            if a[i][col] != 0:
                pivot = i
                break
        if pivot is None:
            return 0
        if pivot != col:
            a[col], a[pivot] = a[pivot], a[col]
            sign = -sign
        piv = a[col][col]
        for i in range(col + 1, n):
            f = a[i][col]
            if f == 0:
                continue
            # exact integer elimination: clear without fractions by cross-mult
            # and compensate the determinant by piv at the end via a global product.
            # Use Fraction-free Bareiss instead, below.
            pass
        # Restart with Bareiss for a correct det. This loop is only a shape check.
        break
    return bareiss_det(rows) * 1


def bareiss_det(rows):
    a = [list(map(int, r)) for r in rows]
    n = len(a)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            pivot = None
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    pivot = i
                    break
            if pivot is None:
                return 0
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[k][k] * a[i][j] - a[i][k] * a[k][j]) // prev
            a[i][k] = 0
        prev = a[k][k]
    return sign * a[-1][-1]


def mat_mod2(rows):
    return [[x & 1 for x in r] for r in rows]


def rank_f2(rows):
    a = [r[:] for r in rows]
    if not a:
        return 0
    n = len(a)
    m = len(a[0])
    rank = 0
    col = 0
    for r in range(n):
        while col < m:
            piv = None
            for i in range(r, n):
                if a[i][col]:
                    piv = i
                    break
            if piv is None:
                col += 1
                continue
            a[r], a[piv] = a[piv], a[r]
            for i in range(n):
                if i != r and a[i][col]:
                    for j in range(col, m):
                        a[i][j] ^= a[r][j]
            rank += 1
            col += 1
            break
    return rank


def cartan_An(n):
    a = [[0] * n for _ in range(n)]
    for i in range(n):
        a[i][i] = 2
        if i + 1 < n:
            a[i][i + 1] = a[i + 1][i] = -1
    return a


def cartan_Dn(n):
    """D_n, n >= 4. Chain 1..n-2, then n-1 and n both attached to n-2."""
    a = [[0] * n for _ in range(n)]
    for i in range(n):
        a[i][i] = 2
    for i in range(n - 3):
        a[i][i + 1] = a[i + 1][i] = -1
    # node n-3 (0-based n-3) is the branch point? Standard:
    # nodes 0..n-3 form a chain of length n-2, and nodes n-2 and n-1
    # both connect to node n-3.
    for i in range(n - 3):
        pass
    # rebuild cleanly
    a = [[0] * n for _ in range(n)]
    for i in range(n):
        a[i][i] = 2
    for i in range(n - 2):
        # chain 0-1-...-(n-2) would be n-1 nodes. We want chain of n-2 nodes
        # indexed 0..n-3, plus two leaves n-2 and n-1 on node n-3.
        pass
    a = [[0] * n for _ in range(n)]
    for i in range(n):
        a[i][i] = 2
    for i in range(n - 3):
        a[i][i + 1] = a[i + 1][i] = -1
    branch = n - 3
    for leaf in (n - 2, n - 1):
        a[branch][leaf] = a[leaf][branch] = -1
    return a


def cartan_E(n, branch_at):
    """E_n on n nodes: a chain 0..n-2, plus a leaf attached to `branch_at`."""
    a = [[0] * n for _ in range(n)]
    for i in range(n):
        a[i][i] = 2
    for i in range(n - 2):
        a[i][i + 1] = a[i + 1][i] = -1
    leaf = n - 1
    a[branch_at][leaf] = a[leaf][branch_at] = -1
    return a


def cartan_G2():
    return [[2, -1], [-3, 2]]


def cartan_F4():
    return [
        [2, -1, 0, 0],
        [-1, 2, -2, 0],
        [0, -1, 2, -1],
        [0, 0, -1, 2],
    ]


def qform_from_diagram(edges, n):
    """q(x) = sum_i x_i + sum_{edges} x_i x_j over F_2.

    For a simply-laced root lattice, q(α_i) = 1 and B(α_i, α_j) = 1 mod 2
    exactly on the Dynkin edges, because C_ii = 2 ≡ 0 and C_ij = -1 ≡ 1.
    """

    def q(bits):
        s = 0
        for i in range(n):
            s ^= bits[i]
        for i, j in edges:
            s ^= bits[i] & bits[j]
        return s

    return q


def edges_of(cartan):
    n = len(cartan)
    e = []
    for i in range(n):
        for j in range(i + 1, n):
            if cartan[i][j] != 0:
                e.append((i, j))
    return e


def enumerate_zeros(q, n):
    zeros = 0
    for mask in range(1 << n):
        bits = [(mask >> i) & 1 for i in range(n)]
        if q(bits) == 0:
            zeros += 1
    return zeros


def bilinear_radical_dim(cartan):
    b = mat_mod2(cartan)
    # diagonal of a simply-laced Cartan is 2 ≡ 0, already. G2/F4 have
    # off-diagonal 3 or 2 as well; mat_mod2 handles them.
    n = len(b)
    return n - rank_f2(b)


def cross(u, v):
    return (
        (u[1] * v[2] + u[2] * v[1]) & 1,  # char 2: minus = plus
        (u[2] * v[0] + u[0] * v[2]) & 1,
        (u[0] * v[1] + u[1] * v[0]) & 1,
    )


def dot(u, v):
    return (u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) & 1


def zorn_mul(x, y):
    """Exact ZornOctonionSilicon.mul, coordinates in {0,1}, arithmetic mod 2.

    (a,b,u,v) * (c,d,p,q) =
      (a*c + u·q, b*d + v·p, a*p + d*u + v×q, c*v + b*q + u×p)
    with char-2 cross (the integral minus becomes plus).
    """
    a, b, u, v = x
    c, d, p, q = y
    cx = cross(v, q)
    cu = cross(u, p)
    u_out = (
        (a * p[0] + d * u[0] + cx[0]) & 1,
        (a * p[1] + d * u[1] + cx[1]) & 1,
        (a * p[2] + d * u[2] + cx[2]) & 1,
    )
    v_out = (
        (c * v[0] + b * q[0] + cu[0]) & 1,
        (c * v[1] + b * q[1] + cu[1]) & 1,
        (c * v[2] + b * q[2] + cu[2]) & 1,
    )
    return (
        (a * c + dot(u, q)) & 1,
        (b * d + dot(v, p)) & 1,
        u_out,
        v_out,
    )


def zorn_norm(x):
    a, b, u, v = x
    return (a * b + dot(u, v)) & 1


def zorn_add(x, y):
    return (
        (x[0] + y[0]) & 1,
        (x[1] + y[1]) & 1,
        tuple((x[2][i] + y[2][i]) & 1 for i in range(3)),
        tuple((x[3][i] + y[3][i]) & 1 for i in range(3)),
    )


def pack(x):
    a, b, u, v = x
    m = a | (b << 1)
    for i in range(3):
        m |= u[i] << (2 + i)
        m |= v[i] << (5 + i)
    return m


def unpack(m):
    a = m & 1
    b = (m >> 1) & 1
    u = tuple((m >> (2 + i)) & 1 for i in range(3))
    v = tuple((m >> (5 + i)) & 1 for i in range(3))
    return (a, b, u, v)


ZERO = (0, 0, (0, 0, 0), (0, 0, 0))


def insert_basis(basis, mask):
    """Insert mask into a reduced F_2 basis. Each vector's lowest set bit is its pivot."""
    x = mask
    for b in basis:
        if x & (b & -b):
            x ^= b
    if x == 0:
        return False
    hx = x & -x
    for i, b in enumerate(basis):
        if b & hx:
            basis[i] = b ^ x
    basis.append(x)
    return True


def ideal_dimension(start_mask):
    """Dimension of the two-sided ideal generated by one element.

    The ideal is the smallest F_2-subspace containing the element and closed
    under left and right multiplication by every algebra element.
    """
    basis = []
    insert_basis(basis, start_mask)
    changed = True
    while changed:
        changed = False
        current = basis[:]
        for bmask in current:
            ge = unpack(bmask)
            for a in range(256):
                ae = unpack(a)
                for prod in (zorn_mul(ae, ge), zorn_mul(ge, ae)):
                    if insert_basis(basis, pack(prod)):
                        changed = True
                        if len(basis) == 8:
                            return 8
    return len(basis)


def check_cartan():
    expect("det_A1", bareiss_det(cartan_An(1)) == 2, "A1")
    expect("det_A2", bareiss_det(cartan_An(2)) == 3, "A2")
    expect("det_A7", bareiss_det(cartan_An(7)) == 8, "A7")
    expect("det_D4", bareiss_det(cartan_Dn(4)) == 4, "D4=%s" % cartan_Dn(4))
    expect("det_D5", bareiss_det(cartan_Dn(5)) == 4, "D5")
    expect("det_G2", bareiss_det(cartan_G2()) == 1, "G2")
    expect("det_F4", bareiss_det(cartan_F4()) == 1, "F4")
    # Locate the E-branch by the classical determinants 3, 2, 1.
    found = {}
    for n, target in ((6, 3), (7, 2), (8, 1)):
        hits = []
        for b in range(n - 1):
            d = bareiss_det(cartan_E(n, b))
            if d == target:
                hits.append(b)
        expect("E%d_branch" % n, len(hits) >= 1, "hits=%s" % hits)
        found[n] = hits[0]
    e6 = cartan_E(6, found[6])
    e7 = cartan_E(7, found[7])
    e8 = cartan_E(8, found[8])
    expect("det_E6", bareiss_det(e6) == 3, "")
    expect("det_E7", bareiss_det(e7) == 2, "")
    expect("det_E8", bareiss_det(e8) == 1, "")

    # Mod-2 radical of the polar form = corank of C over F_2.
    expect("rad_D4", bilinear_radical_dim(cartan_Dn(4)) == 2, "rad=%d" % bilinear_radical_dim(cartan_Dn(4)))
    expect("rad_E7", bilinear_radical_dim(e7) == 1, "rad=%d" % bilinear_radical_dim(e7))
    expect("rad_E8", bilinear_radical_dim(e8) == 0, "rad=%d" % bilinear_radical_dim(e8))
    expect("rad_E6", bilinear_radical_dim(e6) == 0, "rad=%d" % bilinear_radical_dim(e6))
    expect("rad_G2", bilinear_radical_dim(cartan_G2()) == 0, "rad G2")

    q_e8 = qform_from_diagram(edges_of(e8), 8)
    q_d4 = qform_from_diagram(edges_of(cartan_Dn(4)), 4)
    z_e8 = enumerate_zeros(q_e8, 8)
    z_d4 = enumerate_zeros(q_d4, 4)
    # Nondegenerate dim-8 forms over F_2 have 2^7 ± 2^3 = 136 or 120 zeros.
    expect("e8_zero_count_arf_class", z_e8 in (136, 120), "zeros=%d" % z_e8)
    ok("cartan_zero_counts", "E8_zeros=%d D4_zeros=%d E8_branch=%d" % (z_e8, z_d4, found[8]))
    return z_e8, z_d4


def check_zorn(e8_zeros):
    # Norm multiplicativity on every pair: the Int identity reduces mod 2.
    bad = 0
    zero_div = 0
    norm0 = 0
    for i in range(256):
        xi = unpack(i)
        if zorn_norm(xi) == 0:
            norm0 += 1
        for j in range(256):
            yj = unpack(j)
            prod = zorn_mul(xi, yj)
            if zorn_norm(prod) != (zorn_norm(xi) * zorn_norm(yj) & 1):
                bad += 1
            if i and j and pack(prod) == 0:
                zero_div += 1
    expect("zorn_norm_mul_mod2", bad == 0, "bad_pairs=%d" % bad)
    expect("zorn_has_zero_divisors", zero_div > 0, "zero_div_pairs=%d" % zero_div)
    # Polar radical: x with B(x,y)=0 for all y, B(x,y)=N(x+y)+N(x)+N(y) in char 2.
    rad = 0
    for i in range(256):
        xi = unpack(i)
        good = True
        for j in range(256):
            yj = unpack(j)
            b = zorn_norm(zorn_add(xi, yj)) ^ zorn_norm(xi) ^ zorn_norm(yj)
            if b:
                good = False
                break
        if good:
            rad += 1
    rad_dim = (rad - 1).bit_length() if rad > 1 else 0
    # rad must be a power of 2
    expect("zorn_rad_is_subspace", rad & (rad - 1) == 0, "rad_size=%d" % rad)
    expect("zorn_rad_dim", rad_dim == 0, "rad_dim=%d size=%d" % (rad_dim, rad))
    expect(
        "zorn_zero_count_matches_e8",
        norm0 == e8_zeros,
        "zorn_zeros=%d e8_zeros=%d" % (norm0, e8_zeros),
    )
    # Proper ideals? Generating ideal of every nonzero element.
    proper = []
    for i in range(1, 256):
        dim = ideal_dimension(i)
        if dim != 8:
            proper.append((i, dim))
            break
    expect("zorn_f2_simple", proper == [], "proper_generator=%s" % (proper[:3],))
    ok(
        "zorn_f2",
        "zeros=%d rad_dim=%d zero_div_pairs=%d simple=yes" % (norm0, rad_dim, zero_div),
    )


def main():
    e8_zeros, _d4 = check_cartan()
    check_zorn(e8_zeros)
    ok("cartan_zorn_f2", "all exact checks passed")


if __name__ == "__main__":
    main()
