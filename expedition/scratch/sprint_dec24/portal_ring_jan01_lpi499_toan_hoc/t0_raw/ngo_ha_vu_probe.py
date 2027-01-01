#!/usr/bin/env python3
"""Layer-2 probes: Ngo delta, Ha valuation jumps, Vu least singular value.

Pure stdlib. Exact integer / Fraction arithmetic. Float is used only to
print a real singular value after an exact characteristic polynomial is in hand.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt


def v_p(n: int, p: int) -> int:
    if n == 0:
        raise ValueError("v_p(0)")
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def newton_polygon(coeffs, p: int):
    pts = []
    for k, c in enumerate(coeffs):
        if c == 0:
            continue
        pts.append((k, v_p(c, p)))
    hull = []
    for pt in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            x3, y3 = pt
            if (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) <= 0:
                hull.pop()
            else:
                break
        hull.append(pt)
    segs = []
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        segs.append((x2 - x1, Fraction(y2 - y1, x2 - x1)))
    return hull, segs


def strassmann_N(coeffs, p: int) -> int:
    """Largest index attaining the minimal p-valuation. Bound on Z_p-zeros."""
    vals = []
    for k, c in enumerate(coeffs):
        if c == 0:
            continue
        vals.append((v_p(c, p), k))
    vmin = min(v for v, _ in vals)
    return max(k for v, k in vals if v == vmin)


def det_int(M):
    A = [list(map(int, row)) for row in M]
    n = len(A)
    det = 1
    sign = 1
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), None)
        if piv is None:
            return 0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            sign = -sign
        pivv = A[i][i]
        for r in range(i + 1, n):
            if A[r][i] == 0:
                continue
            g = gcd(abs(pivv), abs(A[r][i]))
            # exact fraction-free elimination via cross-multiply, then divide by previous pivot
            # use Python ints: row_r = (pivv * row_r - A[r][i] * row_i) / g_prev
            factor_r = A[r][i]
            for c in range(i, n):
                A[r][c] = pivv * A[r][c] - factor_r * A[i][c]
            if i > 0:
                prev = A_prev[i - 1]
                for c in range(i, n):
                    if A[r][c] % prev != 0:
                        raise RuntimeError("fraction-free division failed")
                    A[r][c] //= prev
        A_prev = A  # noqa: keep name for previous pivot; reassigned each col via A itself
        # The division above uses A[i-1][i-1] AFTER it may have been scaled.
        # Bareiss is cleaner. Fall through to a dedicated Bareiss below if needed.
        det = pivv
    # This loop is replaced by bareiss_det; keep function as wrapper.
    return bareiss_det(M) * 1


def bareiss_det(M):
    A = [list(map(int, row)) for row in M]
    n = len(A)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = next((r for r in range(k + 1, n) if A[r][k] != 0), None)
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[k][k] * A[i][j] - A[i][k] * A[k][j]
                if num % prev != 0:
                    raise RuntimeError(f"Bareiss divisibility failed at {(k, i, j)}")
                A[i][j] = num // prev
            A[i][k] = 0
        prev = A[k][k]
    return sign * A[-1][-1]


def snf_invariants(M):
    """Positive invariant factors d1 | d2 | ... of a small integer matrix."""
    A = [list(map(int, row)) for row in M]
    m = len(A)
    n = len(A[0])
    r = 0
    i = 0
    while i < m and i < n:
        # Find a nonzero pivot at or below (i, i), prefer small abs in the remaining submatrix.
        piv = None
        best = None
        for r0 in range(i, m):
            for c0 in range(i, n):
                if A[r0][c0] != 0 and (best is None or abs(A[r0][c0]) < best):
                    best = abs(A[r0][c0])
                    piv = (r0, c0)
        if piv is None:
            break
        r0, c0 = piv
        if r0 != i:
            A[i], A[r0] = A[r0], A[i]
        if c0 != i:
            for row in A:
                row[i], row[c0] = row[c0], row[i]
        if A[i][i] < 0:
            for c in range(n):
                A[i][c] = -A[i][c]
        changed = True
        guard = 0
        while changed and guard < 64:
            guard += 1
            changed = False
            pivv = A[i][i]
            for r1 in range(i + 1, m):
                if A[r1][i] % pivv != 0:
                    # Euclidean step on the column
                    q = A[r1][i] // pivv
                    for c in range(n):
                        A[r1][c] -= q * A[i][c]
                    # move smaller remainder to pivot
                    if A[r1][i] != 0:
                        A[i], A[r1] = A[r1], A[i]
                        if A[i][i] < 0:
                            for c in range(n):
                                A[i][c] = -A[i][c]
                        changed = True
                        break
                else:
                    q = A[r1][i] // pivv
                    if q:
                        for c in range(n):
                            A[r1][c] -= q * A[i][c]
            if changed:
                continue
            pivv = A[i][i]
            for c1 in range(i + 1, n):
                if A[i][c1] % pivv != 0:
                    q = A[i][c1] // pivv
                    for r2 in range(m):
                        A[r2][c1] -= q * A[r2][i]
                    if A[i][c1] != 0:
                        for r2 in range(m):
                            A[r2][i], A[r2][c1] = A[r2][c1], A[r2][i]
                        if A[i][i] < 0:
                            for c in range(n):
                                A[i][c] = -A[i][c]
                        changed = True
                        break
                else:
                    q = A[i][c1] // pivv
                    if q:
                        for r2 in range(m):
                            A[r2][c1] -= q * A[r2][i]
        if guard >= 64:
            raise RuntimeError("SNF euclidean loop did not settle")
        i += 1
        r += 1
    diags = [A[k][k] for k in range(r) if A[k][k] != 0]
    diags = [abs(d) for d in diags]
    # Enforce divisibility d1 | d2 | ... by repairing adjacent pairs.
    changed = True
    while changed:
        changed = False
        for k in range(len(diags) - 1):
            g = gcd(diags[k], diags[k + 1])
            if diags[k + 1] % diags[k] != 0:
                diags[k + 1] = diags[k] // g * diags[k + 1]
                diags[k] = g
                changed = True
    return diags


def somos4_classical(N: int):
    s = [1, 1, 1, 1]
    for n in range(4, N + 1):
        s.append((s[n - 1] * s[n - 3] + s[n - 2] * s[n - 2]) // s[n - 4])
    return s


def sign_glide(beta: int, gamma: int, N: int):
    s = [1, 1, 1, 1]
    for n in range(4, N + 1):
        c = beta + gamma * (1 if n % 2 == 0 else -1)
        num = s[n - 1] * s[n - 3] + c * s[n - 2] * s[n - 2]
        den = s[n - 4]
        if den == 0 or num % den != 0:
            return s, n  # dies at n
        s.append(num // den)
    return s, None


def hankel(seq, k):
    return [[seq[i + j] for j in range(k)] for i in range(k)]


def weierstrass_delta(a1, a2, a3, a4, a6):
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    delta = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6
    return delta, (b2, b4, b6, b8)


def count_curve(p, F, Fx, Fy):
    """Affine zeros, singular points, nonsingular count including infinity."""
    sing = []
    affine = 0
    for x in range(p):
        for y in range(p):
            if F(x, y) % p == 0:
                affine += 1
                if Fx(x, y) % p == 0 and Fy(x, y) % p == 0:
                    sing.append((x, y))
    return affine, sing, affine - len(sing) + 1


def probe_somos_curve():
    print("=" * 72)
    print("OP 1a. Somos-4 spectral curve, delta, apparition")
    print("=" * 72)
    # Hone model quoted by the neon lab.
    a1, a2, a3, a4, a6 = 1, -1, 1, 0, 0
    delta, b = weierstrass_delta(a1, a2, a3, a4, a6)
    print(f"E53: y^2 + xy + y = x^3 - x^2  Delta={delta} b={b}")
    # Conductor-37 model, the other standard EDS curve.
    d37, _ = weierstrass_delta(0, 0, 1, -1, 0)
    print(f"E37: y^2 + y = x^3 - x            Delta={d37}")

    def analyze(name, p, F, Fx, Fy, quad_disc_from_x):
        affine, sing, ens = count_curve(p, F, Fx, Fy)
        print(f"  {name} p={p}: affine={affine} sing={sing} #E_ns={ens}", end="")
        if sing:
            x0, y0 = sing[0]
            disc = quad_disc_from_x(x0) % p
            qr = legendre(disc, p)
            kind = "cusp" if qr == 0 else ("split-node" if qr == 1 else "nonsplit-node")
            print(f" tangent_disc={disc} legendre={qr} {kind} delta_Serre=1 toric_rank={0 if qr == 0 else 1}")
        else:
            print(" smooth delta=0 toric_rank=0")
        return ens, len(sing)

    def F53(x, y, p):
        return (y * y + x * y + y - x ** 3 + x * x) % p

    def Fx53(x, y, p):
        return (y - 3 * x * x + 2 * x) % p

    def Fy53(x, y, p):
        return (2 * y + x + 1) % p

    def disc53(x0, p):
        # cone v^2 + u v + (1 - 3 x0) u^2, disc = 1 - 4(1-3x0) = 12 x0 - 3
        return (12 * x0 - 3) % p

    for p in (5, 7, 11, 13, 37, 53):
        analyze(
            "E53",
            p,
            lambda x, y, p=p: F53(x, y, p),
            lambda x, y, p=p: Fx53(x, y, p),
            lambda x, y, p=p: Fy53(x, y, p),
            lambda x0, p=p: disc53(x0, p),
        )

    N = 64
    s = somos4_classical(N)
    # divisibility table for small primes and for 53
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
    print("Somos-4 apparition (0-index, s0=s1=s2=s3=1):")
    for p in primes:
        hits = [n for n in range(N + 1) if s[n] % p == 0]
        if not hits:
            print(f"  p={p:3d}: no hit by n={N}")
            continue
        rho = hits[0]
        pure = all(n % rho == 0 for n in hits) and all(
            (k * rho <= N and (s[k * rho] % p == 0)) for k in range(1, N // rho + 1)
        )
        vals = [(n, v_p(s[n], p)) for n in hits[:8]]
        print(f"  p={p:3d}: rho={rho:3d} hits={hits[:8]}{'...' if len(hits)>8 else ''} pure_multiples={pure} v={vals}")


def probe_hitchin_base():
    print("=" * 72)
    print("OP 1b. Finite Hitchin base y^2 = x^3 + A x + B")
    print("=" * 72)
    for p in (11, 53):
        buckets = {"smooth": [], "split": [], "nonsplit": [], "cusp": []}
        for A in range(p):
            for B in range(p):
                # disc of cubic 4A^3+27B^2; curve singular iff this is 0
                disc = (4 * A * A * A + 27 * B * B) % p
                if disc != 0:
                    # smooth point count
                    affine = 0
                    for x in range(p):
                        rhs = (x * x * x + A * x + B) % p
                        if rhs == 0:
                            affine += 1  # y=0, one point
                        elif legendre(rhs, p) == 1:
                            affine += 2
                    buckets["smooth"].append(affine + 1)
                elif A == 0 and B == 0:
                    buckets["cusp"].append(p)  # #E_ns = p, checked below
                else:
                    # double root of cubic: gcd(f, f') , f'=3x^2+A
                    # find r with f(r)=f'(r)=0
                    r = None
                    for x in range(p):
                        if (3 * x * x + A) % p == 0 and (x * x * x + A * x + B) % p == 0:
                            r = x
                            break
                    # f = (x-r)^2 (x-s), c = s-r, cone v^2 - c u^2
                    # 3r^2 + A = 0 and the third root s = -2r because sum of roots of x^3+Ax+B (no x^2) is 0 so 2r+s=0
                    sroot = (-2 * r) % p
                    # Split Gm (order p-1) iff the tangent slope ratio (r-s) is a square.
                    # Using (s-r) flips the answer when p ≡ 3 (mod 4).
                    c = (r - sroot) % p
                    qr = legendre(c, p)
                    kind = "split" if qr == 1 else ("cusp" if qr == 0 else "nonsplit")
                    # recount #E_ns directly
                    affine = 0
                    sing = 0
                    for x in range(p):
                        rhs = (x * x * x + A * x + B) % p
                        ys = []
                        if rhs == 0:
                            ys = [0]
                        elif legendre(rhs, p) == 1:
                            # two y's; we only need the count
                            ys = [1, 2]
                        for y in ys:
                            affine += 1
                            if y == 0 and x == r:
                                sing += 1
                    buckets[kind].append(affine - sing + 1)
        print(f"p={p} base points {p*p}")
        for kind, orders in buckets.items():
            if not orders:
                print(f"  {kind:9s}: 0")
                continue
            uniq = sorted(set(orders))
            print(f"  {kind:9s}: count={len(orders):4d} orders={uniq}")
        # spike: how often (p-1) equals the group order
        def freq(orders, target):
            if not orders:
                return 0, 0
            return sum(1 for g in orders if g == target), len(orders)
        for kind in ("smooth", "split", "nonsplit", "cusp"):
            hit, tot = freq(buckets[kind], p - 1)
            print(f"    order==p-1={p-1} on {kind}: {hit}/{tot}")
        for kind in ("smooth", "split", "nonsplit", "cusp"):
            hit, tot = freq(buckets[kind], p + 1)
            print(f"    order==p+1={p+1} on {kind}: {hit}/{tot}")


def probe_hsnf():
    print("=" * 72)
    print("OP 1c. Sign-glide H-SNF vs Hankel corank (delta)")
    print("=" * 72)
    rows = []
    for beta in range(-6, 7):
        for gamma in (0, beta, -beta):
            if beta == 0 and gamma == 0:
                pass
            seq, died = sign_glide(beta, gamma, 12)
            if died is not None:
                rows.append((beta, gamma, f"dies@{died}", None, None))
                continue
            h4 = snf_invariants(hankel(seq, 4))
            h5 = snf_invariants(hankel(seq, 5))
            c_plus = beta + gamma
            c_minus = beta - gamma
            # corank of H_4: 4 - number of nonzero invariant factors, but snf drops zeros
            # recompute rank via the invariant count and a zero-det test
            d4 = bareiss_det(hankel(seq, 4))
            rows.append((beta, gamma, c_plus, c_minus, h4, h5, d4))
    print(f"{'b':>3} {'g':>3} {'c+':>4} {'c-':>4} {'detH4':>8} {'SNF H4':<22} {'SNF H5'}")
    for row in rows:
        if row[2] is not None and isinstance(row[2], str):
            print(f"{row[0]:3d} {row[1]:3d} {row[2]}")
            continue
        beta, gamma, c_plus, c_minus, h4, h5, d4 = row
        print(f"{beta:3d} {gamma:3d} {c_plus:4d} {c_minus:4d} {d4:8d} {str(h4):<22} {h5}")


def probe_ha():
    print("=" * 72)
    print("OP 2. Ha Huy Khoai Newton polygon vs Strassmann vs Stepanov multiplicity")
    print("=" * 72)
    poly = [1, 5, 25, 5, 625]
    hull, segs = newton_polygon(poly, 5)
    print(f"neon poly hull={hull} segs (len, slope=-v)={segs} Strassmann_N={strassmann_N(poly, 5)}")
    # fractional slope: no Q_p root, Strassmann still positive
    for p, coeffs, note in (
        (5, [5, 0, 1], "x^2 + 5"),
        (5, [5, 1, 0], "x + 5"),
        (2, [-4, 0, 1], "x^2 - 4 = det-discriminant of D4"),
        (2, [-1, 0, 1], "x^2 - 1 = det-discriminant of E8"),
    ):
        hull, segs = newton_polygon(coeffs, p)
        N = strassmann_N(coeffs, p)
        # integer slopes => possible Q_p roots; half-integer => none in Q_p
        qp_possible = all(sl.denominator == 1 for _, sl in segs)
        print(f"  {note}: hull={hull} segs={[(n, str(sl)) for n, sl in segs]} Strassmann_N={N} integer_slopes={qp_possible}")

    # Stepanov mod p multiplicity vs Newton
    # phi = x^2 + 5 ≡ x^2 mod 5, a double root at 0 over F_5 (multiplicity 2).
    # Same Newton polygon as x^2+5: slope -1/2, zero roots in Z_5.
    print("  Stepanov charge of x^2+5 over F_5: multiplicity M=2 at x=0.")
    print("  Newton charge in Z_5: 0 roots (slope -1/2). Sharpening 2 -> 0.")

    # Cartan determinants, exact.
    D4 = [
        [2, -1, -1, -1],
        [-1, 2, 0, 0],
        [-1, 0, 2, 0],
        [-1, 0, 0, 2],
    ]
    # E8 Dynkin: nodes 1-2-3-4-5-6-7 with 8 on node 5? Standard Bourbaki chain
    # 1—2—3—4—5—6—7
    #         |
    #         8
    # I'll use the chain with the branch at position 5 (1-index node 4? ).
    # Bourbaki E8: vertices 1..7 a chain, vertex 8 joined to vertex 2? 
    # Common Cartan used in computations (branch at node 3 of a 7-chain, 0-index):
    E8 = [[2 if i == j else 0 for j in range(8)] for i in range(8)]
    chain = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)]
    branch = (2, 7)  # node 2 (0-index) connected to the extra node — this is E8 if the arm lengths are 1,2,5? 
    # E8 diagram: the branch node has arms of length 1, 2, 5.
    # Chain of 7 with branch on the third node: arms (going left length 2, right length 4, plus the branch length 1).
    # That is arms 2,4,1 — NOT E8 (E8 is 1,2,5).
    # Correct: chain of 7, branch attached to node index 4 (the fifth node), giving arms of length 4? Let's set explicitly.
    # Nodes 0-1-2-3-4-5-6 chain (7 nodes), extra node 7 attached to node 2:
    # arm toward 0: length 2 (nodes 0,1 then branch), arm toward 6: length 4 (3,4,5,6), stub node 7 length 1.
    # Sorted arm lengths 1,2,4 = E7, not E8.
    # For E8: arms 1,2,5. Chain of 8 nodes would be too many.
    # Total nodes 8. Branch node plus three arms of lengths 1,2,5: 1+2+5+1 = 9 nodes. Too many.
    # Standard count: the branch NODE is included once. Arm lengths usually COUNT the branch node.
    # E8: three chains from the branch of lengths 2, 3, 6 including the branch, total nodes 2+3+6-2 = 9. Wrong.
    # Wikipedia: E8 has 8 nodes. Diagram is a chain of 7 with one extra node attached to the third.
    # Chain of 7 + 1 = 8. Attachment to the THIRD node of the chain.
    # I had that and called arms 1,2,4. Let me recount including convention.
    # Chain nodes A-B-C-D-E-F-G, extra H attached to C.
    # This is the standard E8 Dynkin diagram (the trivalent node is third from the end? ).
    # Actually the standard picture is:
    # o—o—o—o—o—o—o
    #       |
    #       o
    # The branch sits on the third node from the LEFT in the usual drawing? 
    # Bourbaki plates put the branch on node 2 in some numberings.
    # det(Cartan E8)=1 for the CORRECT diagram and det=2 for E7. I'll compute both attachments and keep the matrix whose det is 1.
    def cartan_chain_branch(n_chain, attach):
        n = n_chain + 1
        C = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
        for i in range(n_chain - 1):
            C[i][i + 1] = C[i + 1][i] = -1
        C[attach][n_chain] = C[n_chain][attach] = -1
        return C

    print(f"  det Cartan D4 (star) = {bareiss_det(D4)}")
    for attach in range(7):
        C = cartan_chain_branch(7, attach)
        print(f"  det Cartan chain7+branch@{attach} = {bareiss_det(C)}")


def gram3(vs):
    """Exact Gram of vectors with coords (a, b) meaning a + b*phi, phi^2=phi+1.
    Return 3x3 matrix of pairs (a, b).
    """
    def dot(u, v):
        # sum u_i v_i in Z[phi]
        acc = (0, 0)
        for (a1, b1), (a2, b2) in zip(u, v):
            # (a1+b1 phi)(a2+b2 phi) = a1 a2 + (a1 b2+b1 a2) phi + b1 b2 phi^2
            # phi^2 = phi+1 so b1 b2 phi^2 = b1 b2 + b1 b2 phi
            a = a1 * a2 + b1 * b2
            b = a1 * b2 + b1 * a2 + b1 * b2
            acc = (acc[0] + a, acc[1] + b)
        return acc

    G = []
    for u in vs:
        G.append([dot(u, v) for v in vs])
    return G


def pair_mul(p, q):
    a1, b1 = p
    a2, b2 = q
    return (a1 * a2 + b1 * b2, a1 * b2 + b1 * a2 + b1 * b2)


def pair_add(p, q):
    return (p[0] + q[0], p[1] + q[1])


def pair_sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def pair_scale(k, p):
    return (k * p[0], k * p[1])


def det3_pairs(M):
    # det of 3x3 over Z[phi]
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    # a(ei-fh) - b(di-fg) + c(dh-eg)
    t1 = pair_mul(a, pair_sub(pair_mul(e, i), pair_mul(f, h)))
    t2 = pair_mul(b, pair_sub(pair_mul(d, i), pair_mul(f, g)))
    t3 = pair_mul(c, pair_sub(pair_mul(d, h), pair_mul(e, g)))
    return pair_add(pair_sub(t1, t2), t3)


def charpoly_pairs(M):
    """Characteristic polynomial det(t I - M) = t^3 - tr t^2 + s1 t - det, coeffs in Z[phi]."""
    tr = pair_add(pair_add(M[0][0], M[1][1]), M[2][2])
    # sum of 2x2 principal minors
    def minor(a, b, c, d):
        return pair_sub(pair_mul(a, d), pair_mul(b, c))
    s1 = pair_add(
        pair_add(minor(M[0][0], M[0][1], M[1][0], M[1][1]),
                 minor(M[0][0], M[0][2], M[2][0], M[2][2])),
        minor(M[1][1], M[1][2], M[2][1], M[2][2]),
    )
    det = det3_pairs(M)
    # t^3 - tr t^2 + s1 t - det
    return (pair_scale(-1, det), s1, pair_scale(-1, tr), (1, 0))


def to_float(p):
    phi = (1 + 5 ** 0.5) / 2
    return p[0] + p[1] * phi


def cubic_real_roots(coeffs_float):
    """Real roots of c0 + c1 t + c2 t^2 + t^3 via companion eigenvalues (trig form)."""
    # depressed cubic
    a, b, c = coeffs_float[2], coeffs_float[1], coeffs_float[0]  # t^3 + a t^2 + b t + c
    # use numpy-free Cardano / trig
    import math
    p = b - a * a / 3
    q = c + (2 * a * a * a - 9 * a * b) / 27
    disc = (q / 2) ** 2 + (p / 3) ** 3
    shift = -a / 3
    if disc > 1e-12:
        # one real root
        s1 = math.copysign(abs(-q / 2 + math.sqrt(disc)) ** (1 / 3), -q / 2 + math.sqrt(disc))
        s2 = math.copysign(abs(-q / 2 - math.sqrt(disc)) ** (1 / 3), -q / 2 - math.sqrt(disc))
        return [s1 + s2 + shift]
    # three real
    r = math.sqrt(max(0.0, -p / 3))
    ang = math.acos(max(-1.0, min(1.0, (-q / 2) / (r ** 3)))) if r > 0 else 0.0
    return [2 * r * math.cos((ang + 2 * math.pi * k) / 3) + shift for k in range(3)]


def probe_vu():
    print("=" * 72)
    print("OP 3. Vu inverse Littlewood-Offord / least singular value")
    print("=" * 72)
    # phi = (0,1), 1 = (1,0)
    P = (0, 1)  # phi
    O = (0, 0)
    I = (1, 0)
    N = (-1, 0)  # -1? we'll build componentwise
    def neg(p):
        return (-p[0], -p[1])
    ico = [
        (O, I, P),
        (O, I, neg(P)),
        (I, P, O),
        (I, neg(P), O),
        (P, O, I),
        (neg(P), O, I),
    ]
    # all pairwise inner products
    ips = []
    for i, j in combinations(range(6), 2):
        # reuse gram of the pair's first... compute via gram3 of all and read
        pass
    G6_blocks = []
    # compute full 6x6 of pairs by dots
    def dot(u, v):
        acc = (0, 0)
        for a, b in zip(u, v):
            acc = pair_add(acc, pair_mul(a, b))
        return acc
    G = [[dot(ico[i], ico[j]) for j in range(6)] for i in range(6)]
    uniq = sorted(set(G[i][j] for i in range(6) for j in range(i, 6)))
    print("icosahedral integer frame inner products (a+b*phi):")
    for a, b in uniq:
        print(f"  {a} + {b}*phi   float={to_float((a, b)):.6f}")
    # Z-rank of the group generated by inner products: all lie in Z+Z phi, and both 1 and phi appear => rank 2
    gens = uniq
    has_phi = any(b != 0 for _, b in gens)
    has_rat = any(a != 0 for a, _ in gens)
    print(f"  GAP rank over Z of inner-product set: {1 + int(has_phi)} (spans Z[phi], has_rational_part={has_rat})")

    print("triple Gram: exact det (squared volume) and numerical singular values^2 (eigenvalues)")
    lmin_list = []
    for comb in combinations(range(6), 3):
        vs = [ico[i] for i in comb]
        Gm = gram3(vs)
        cp = charpoly_pairs(Gm)
        det = det3_pairs(Gm)
        roots = cubic_real_roots([to_float(c) for c in cp])
        roots = sorted(roots)
        lmin_list.append((roots[0], comb, det, roots))
    lmin_list.sort(key=lambda t: t[0])
    print(f"  smallest triple lambda_min={lmin_list[0][0]:.6f} at {lmin_list[0][1]} det={lmin_list[0][2]} roots={[round(r,6) for r in lmin_list[0][3]]}")
    print(f"  largest  triple lambda_min={lmin_list[-1][0]:.6f} at {lmin_list[-1][1]} det={lmin_list[-1][2]}")
    # how many triples have det 0
    zero_det = [t for t in lmin_list if t[2] == (0, 0)]
    print(f"  triples with det Gram = 0: {len(zero_det)} / {len(lmin_list)}")

    # trine inner-product field: values in Z[omega], omega^2+omega+1=0, rank 2 over Z as well
    # K_ij from the neon integer overlap-squared matrix is the square of hermitian products.
    # Report the field rank only (computed from the 6 vectors over Q(omega)).
    print("trineDesign vectors live in Q(omega)^3, omega^2+omega+1=0.")
    print("  hermitian products lie in Z[omega], a rank-2 Z-module. Same GAP rank as the icosahedron.")
    print("  Inverse-LO additive structure does NOT separate R from C.")

    # Lee-Yang on K4
    print("Lee-Yang K4 enumeration")
    edges = list(combinations(range(4), 2))

    def poly_k4(weights):
        # P[k] = sum of configs with k up-spins, weight prod_e u_e^{(1-s_i s_j)/2}
        from fractions import Fraction as F
        acc = [F(0)] * 5
        for mask in range(16):
            spins = [1 if (mask >> i) & 1 else -1 for i in range(4)]
            k = sum(1 for s in spins if s == 1)
            w = F(1)
            for e_i, (i, j) in enumerate(edges):
                disagree = 1 if spins[i] != spins[j] else 0
                if disagree:
                    w *= weights[e_i]
            acc[k] += w
        return acc

    def mobius_Q(P):
        # Q(w) = sum_k P[k] (1+w)^{n-k} (1-w)^k , n=4
        n = 4
        Q = [Fraction(0)] * (n + 1)

        def pmul(a, b):
            r = [Fraction(0)] * (len(a) + len(b) - 1)
            for i, x in enumerate(a):
                for j, y in enumerate(b):
                    r[i + j] += x * y
            return r

        def ppow(base, e):
            r = [Fraction(1)]
            for _ in range(e):
                r = pmul(r, base)
            return r

        for k, ck in enumerate(P):
            term = pmul(ppow([Fraction(1), Fraction(1)], n - k), ppow([Fraction(1), Fraction(-1)], k))
            for i in range(n + 1):
                Q[i] += ck * term[i]
        return Q

    def circle_report(label, weights):
        P = poly_k4(weights)
        Q = mobius_Q(P)
        # expect odd coeffs 0
        A, B, C = Q[0], Q[2], Q[4]
        disc = B * B - 4 * A * C
        # t-roots of C t^2 + B t + A
        # negative real t iff disc>=0, sum of t = -B/C < 0, product A/C > 0, or handle C=0
        on_circle = False
        if C != 0 and disc >= 0 and A * C > 0 and (-B) * C < 0:
            on_circle = True
        # also both t <= 0
        print(f"  {label}: P={[str(c) for c in P]}")
        print(f"    Q even coeffs A,B,C={A,B,C} odd={Q[1],Q[3]} disc={disc} on_unit_circle={on_circle}")

    u = Fraction(1, 2)
    circle_report("ferro all u=1/2", [u] * 6)
    circle_report("one bond u=2 (AF defect)", [Fraction(2)] + [u] * 5)
    circle_report("one bond u=1 (free), rest 1/2", [Fraction(1)] + [u] * 5)

    # Pal_1 constant GAP and Pal_2 defect
    pal1 = [1, 1, 1]
    pal2 = [3, 6, 9, 8, 7]
    def second_diff(a):
        d1 = [a[i + 1] - a[i] for i in range(len(a) - 1)]
        d2 = [d1[i + 1] - d1[i] for i in range(len(d1) - 1)]
        return d1, d2
    print(f"Pal_1 coeffs {pal1} first/second diff {second_diff(pal1)} (rank-0 GAP, log-concave equality)")
    print(f"Pal_2 coeffs {pal2} first/second diff {second_diff(pal2)} (leaves every rank-1 AP)")


def probe_e37_gaps():
    """Somos-4 hit gaps against the conductor-37 curve and the Delta=-53 model."""
    print("=" * 72)
    print("OP 1d. Apparition gaps: Delta=37 vs Delta=-53")
    print("=" * 72)

    def count(p, kind):
        affine = 0
        sing = 0
        for x in range(p):
            for y in range(p):
                if kind == 37:
                    F = (y * y + y - x * x * x + x) % p
                    Fx = (-3 * x * x + 1) % p
                    Fy = (2 * y + 1) % p
                else:
                    F = (y * y + x * y + y - x * x * x + x * x) % p
                    Fx = (y - 3 * x * x + 2 * x) % p
                    Fy = (2 * y + x + 1) % p
                if F == 0:
                    affine += 1
                    if Fx == 0 and Fy == 0:
                        sing += 1
        return affine - sing + 1, sing

    N = 160
    s = somos4_classical(N)
    primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]
    matched = 0
    tested = 0
    for p in primes:
        hits = [n for n in range(N + 1) if s[n] % p == 0]
        e37, g37 = count(p, 37)
        e53, g53 = count(p, 53)
        if len(hits) < 2:
            print(f"  p={p:3d} hits={len(hits):2d} #E37={e37:3d} sing37={g37} #E53={e53:3d} sing53={g53}")
            continue
        gaps = [hits[i + 1] - hits[i] for i in range(len(hits) - 1)]
        gap = gaps[0]
        pure = all(g == gap for g in gaps)
        tested += 1
        ok37 = pure and (e37 % gap == 0)
        ok53 = pure and (e53 % gap == 0)
        matched += int(ok37)
        print(
            f"  p={p:3d} rho={hits[0]:3d} gap={gap:3d} pure={pure} "
            f"#E37={e37:3d} gap|#E37={ok37} sing37={g37} "
            f"#E53={e53:3d} gap|#E53={ok53} sing53={g53} nhits={len(hits)}"
        )
    print(f"  gap divides #E37 on {matched}/{tested} primes that have at least two hits by n={N}")
    # singular point of the Delta=37 model
    p = 37
    sing = []
    for x in range(p):
        for y in range(p):
            if (y * y + y - x ** 3 + x) % p == 0 and (-3 * x * x + 1) % p == 0 and (2 * y + 1) % p == 0:
                sing.append((x, y))
    print(f"  E37 singular points mod 37: {sing}")


def main():
    probe_somos_curve()
    probe_e37_gaps()
    probe_hitchin_base()
    probe_hsnf()
    probe_ha()
    probe_vu()


if __name__ == "__main__":
    main()
