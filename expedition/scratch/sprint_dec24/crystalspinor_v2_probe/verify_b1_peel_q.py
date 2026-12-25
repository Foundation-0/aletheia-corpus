"""SOP-25 x SOP-27 exact-Q peel of the CrystalSpinor v2 B1 kill (LPI-345/LPI-347).

Zero shared code with the benchmark: this re-derives the one-sided (delta) vs
two-sided (balanced) fast-weight algebra over fractions.Fraction only, no floats,
no asserts, no project imports. Byte-identical stdout under `-I -B`, `-I -O -B`,
`-I -B -W error`.
"""

from fractions import Fraction

Q = Fraction
CHECKS = 0
FAILURES = []


def check(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        FAILURES.append(label)
        raise RuntimeError(f"FAILED: {label}")


def vec(*xs):
    return tuple(Q(x) for x in xs)


def mat(*rows):
    return tuple(tuple(Q(x) for x in r) for r in rows)


def eye(n):
    return tuple(tuple(Q(1) if i == j else Q(0) for j in range(n)) for i in range(n))


def zero(n):
    return tuple(tuple(Q(0) for _ in range(n)) for _ in range(n))


def add(A, B):
    return tuple(tuple(A[i][j] + B[i][j] for j in range(len(A[0]))) for i in range(len(A)))


def sub(A, B):
    return tuple(tuple(A[i][j] - B[i][j] for j in range(len(A[0]))) for i in range(len(A)))


def scale(c, A):
    return tuple(tuple(c * A[i][j] for j in range(len(A[0]))) for i in range(len(A)))


def mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(len(B)))
                       for j in range(len(B[0]))) for i in range(len(A)))


def mv(A, v):
    return tuple(sum(A[i][k] * v[k] for k in range(len(v))) for i in range(len(A)))


def outer(u, v):
    return tuple(tuple(u[i] * v[j] for j in range(len(v))) for i in range(len(u)))


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def vadd(a, b):
    return tuple(a[i] + b[i] for i in range(len(a)))


def vsub(a, b):
    return tuple(a[i] - b[i] for i in range(len(a)))


def vscale(c, v):
    return tuple(c * v[i] for i in range(len(v)))


def transpose(A):
    return tuple(tuple(A[j][i] for j in range(len(A))) for i in range(len(A[0])))


def det2(S):
    return S[0][0] * S[1][1] - S[0][1] * S[1][0]


def is_psd2(S):
    return S[0][0] >= 0 and det2(S) >= 0


def H_w(s, w):
    """H_w(s) = I - (1-s) w w* for a unit column w."""
    n = len(w)
    return sub(eye(n), scale(1 - s, outer(w, w)))


def balanced_write(M, u, v, s, g):
    """H_v(s) M H_u(s) + g v u* (unit columns, real carrier=1)."""
    return add(mul(mul(H_w(s, v), M), H_w(s, u)), scale(g, outer(v, u)))


def delta_write(M, u, v, g):
    """One-sided write: M + g (v - M u) u*."""
    return add(M, scale(g, outer(vsub(v, mv(M, u)), u)))


E1 = vec(1, 0)
E2 = vec(0, 1)
U_RHO = (Q(3, 5), Q(4, 5))
SWAP = mat((0, 1), (1, 0))
SS = (Q(0), Q(1, 2), Q(3, 5), Q(3, 4), Q(1))


def unit(n, j):
    return tuple(Q(1) if i == j else Q(0) for i in range(n))


# ---------------------------------------------------------------------------
# T2 basis: the projection factor and its fixed/shrunk directions
# ---------------------------------------------------------------------------
check(H_w(Q(0), E1) == sub(eye(2), outer(E1, E1)), "T2: H_w(0) is the orthogonal projector P_w")
check(H_w(Q(1), E1) == eye(2), "T2: H_w(1) is the identity")
check(mv(H_w(Q(3, 5), E1), E1) == (Q(3, 5), Q(0)), "T2: H_w(s) shrinks the w direction to s")
check(mv(H_w(Q(3, 5), E1), E2) == (Q(0), Q(1)), "T2: H_w(s) fixes the orthogonal direction")
check(H_w(Q(3, 5), E1) == transpose(H_w(Q(3, 5), E1)), "T2: H_w(s) is symmetric")

# ---------------------------------------------------------------------------
# T2 hard overwrite: balanced is the nearest contraction, delta leaves a row
# ---------------------------------------------------------------------------
NSTAR = balanced_write(eye(2), E1, E2, Q(0), Q(1))
check(NSTAR == mat((0, 0), (1, 0)), "T2: balanced hard overwrite corner")
check(mv(NSTAR, E1) == E2, "T2: hard overwrite installs N u = v")
check(mv(transpose(NSTAR), E2) == E1, "T2: hard overwrite adjoint N* v = u")
check(is_psd2(sub(eye(2), mul(transpose(NSTAR), NSTAR))), "T2: balanced hard overwrite stays in the operator ball")
DELTA_HARD = delta_write(eye(2), E1, E2, Q(1))
check(DELTA_HARD == mat((0, 0), (1, 1)), "T2: one-sided hard overwrite keeps the row alive")
check(not is_psd2(sub(eye(2), mul(transpose(DELTA_HARD), DELTA_HARD))), "T2: one-sided hard overwrite leaves the ball (norm sqrt2)")

# ---------------------------------------------------------------------------
# T2 soft gate composition and the sharp unit-ball law
# ---------------------------------------------------------------------------
for s in (Q(1, 2), Q(3, 5), Q(3, 4)):
    g = 1 - s * s
    m1 = balanced_write(SWAP, E1, E2, s, g)
    check(is_psd2(sub(eye(2), mul(transpose(m1), m1))), f"T2: balanced ball preserved at s={s}")
    for t in (Q(1, 2), Q(3, 5), Q(3, 4)):
        gt = 1 - t * t
        comp = balanced_write(balanced_write(SWAP, E1, E2, s, g), E1, E2, t, gt)
        once = balanced_write(SWAP, E1, E2, s * t, g + gt - g * gt)
        check(comp == once, f"T2: gate composition g+h-gh at s={s},t={t}")
MUTANT = balanced_write(eye(2), E1, E1, Q(3, 4), Q(1, 2))
check(dot(E1, mv(MUTANT, E1)) == Q(17, 16), "T2: independent rounded over-injection reaches 17/16")
check(not is_psd2(sub(eye(2), mul(transpose(MUTANT), MUTANT))), "T2: over-injection escapes the ball")
S0 = Q(3, 4)
GBAL = 1 - S0 * S0
NBAL = balanced_write(SWAP, E1, E2, S0, GBAL)
DNBAL = det2(sub(eye(2), mul(transpose(NBAL), NBAL)))
check(DNBAL == (1 - S0 * S0) * (1 - S0 * S0) - GBAL * GBAL, "T2: sharp-law leading determinant identity")
check(DNBAL == Q(0), "T2: balanced c=1-s^2 sits exactly on the ball boundary")
check((1 - S0 * S0) * (1 - S0 * S0) - Q(1, 2) * Q(1, 2) == Q(-15, 256), "T2: over-injection c=1/2 violates the sharp law (det -15/256)")

# ---------------------------------------------------------------------------
# T2 regime i: repeated identical address-value pair (u1=u2, v1=v2)
# ---------------------------------------------------------------------------
for s in SS:
    g = 1 - s * s
    d2 = delta_write(delta_write(zero(2), E1, E1, g), E1, E1, g)
    b2 = balanced_write(balanced_write(zero(2), E1, E1, s, g), E1, E1, s, g)
    check(d2 == scale(g * (2 - g), outer(E1, E1)), f"T2: same-pair delta amplification g(2-g) at s={s}")
    check(b2 == scale(g * (1 + s * s), outer(E1, E1)), f"T2: same-pair balanced amplification g(1+s^2) at s={s}")
    check(d2 == b2, f"T2: same-pair delta == balanced at s={s}")

# ---------------------------------------------------------------------------
# T2 regime ii: distinct orthogonal addresses, distinct values
# ---------------------------------------------------------------------------
for s in SS:
    g = 1 - s * s
    d2 = delta_write(delta_write(zero(2), E1, E1, g), E2, E2, g)
    b2 = balanced_write(balanced_write(zero(2), E1, E1, s, g), E2, E2, s, g)
    target = add(scale(g, outer(E1, E1)), scale(g, outer(E2, E2)))
    check(d2 == target and b2 == target, f"T2: orthogonal distinct values coincide at s={s}")
    check(mv(d2, E1) == vscale(g, E1) and mv(b2, E1) == vscale(g, E1), f"T2: read u1 = g v1 at s={s}")
    check(mv(d2, E2) == vscale(g, E2) and mv(b2, E2) == vscale(g, E2), f"T2: read u2 = g v2 at s={s}")

# ---------------------------------------------------------------------------
# T2 regime ii': distinct orthogonal addresses, SAME value (multiplicity 2)
# ---------------------------------------------------------------------------
for s in SS:
    g = 1 - s * s
    d2 = delta_write(delta_write(zero(2), E1, E1, g), E2, E1, g)
    b2 = balanced_write(balanced_write(zero(2), E1, E1, s, g), E2, E1, s, g)
    check(mv(d2, E1) == vscale(g, E1), f"T2: delta keeps first occurrence at s={s}")
    check(mv(b2, E1) == vscale(g * s, E1), f"T2: balanced attenuates first occurrence by s at s={s}")
    check(vsub(mv(d2, E1), mv(b2, E1)) == vscale(g * (1 - s), E1), f"T2: same-value deficit g(1-s) at s={s}")

# ---------------------------------------------------------------------------
# T3 correlated addresses (rho = 3/5): distinct vs repeated value boundary
# ---------------------------------------------------------------------------
RHO = dot(E1, U_RHO)
check(RHO == Q(3, 5), "T3: unit address with Gram overlap 3/5")
for s in (Q(1, 2), Q(3, 5), Q(3, 4)):
    g = 1 - s * s
    # distinct values: u1=E1,v1=E1 then u2=U_RHO,v2=E2
    dd = delta_write(delta_write(zero(2), E1, E1, g), U_RHO, E2, g)
    bb = balanced_write(balanced_write(zero(2), E1, E1, s, g), U_RHO, E2, s, g)
    d1 = mv(dd, E1)[0]
    b1 = mv(bb, E1)[0]
    check(d1 == g * (1 - g * RHO * RHO), f"T3: distinct-value delta v1 component at s={s}")
    check(b1 == g * (1 - (1 - s) * RHO * RHO), f"T3: distinct-value balanced v1 component at s={s}")
    check(mv(dd, E1)[1] == mv(bb, E1)[1] == g * RHO, f"T3: distinct-value crosstalk equal at s={s}")
    check(b1 - d1 == g * s * (1 - s) * RHO * RHO, f"T3: balanced dominates distinct-value writes at s={s}")
    check(b1 - d1 >= 0, f"T3: distinct-value balanced-delta nonnegative at s={s}")
    # repeated value: u1=E1,v=E1 then u2=U_RHO,v=E1
    dr = delta_write(delta_write(zero(2), E1, E1, g), U_RHO, E1, g)
    br = balanced_write(balanced_write(zero(2), E1, E1, s, g), U_RHO, E1, s, g)
    dr1 = mv(dr, E1)[0]
    br1 = mv(br, E1)[0]
    check(dr1 == g * (1 + RHO * (1 - g * RHO)), f"T3: repeated-value delta signal at s={s}")
    check(br1 == g * (s + RHO * (1 - s * (1 - s) * RHO)), f"T3: repeated-value balanced signal at s={s}")
    check(dr1 - br1 == g * (1 - s) * (1 - RHO * RHO), f"T3: repeated-value delta-balanced deficit at s={s}")
    check(dr1 - br1 >= 0, f"T3: delta dominates repeated-value writes at s={s}")

# collinear limit: u1 = u2 = E1, same value -> both g(2-g)
for s in (Q(1, 2), Q(3, 4)):
    g = 1 - s * s
    dc = delta_write(delta_write(zero(2), E1, E1, g), E1, E1, g)
    bc = balanced_write(balanced_write(zero(2), E1, E1, s, g), E1, E1, s, g)
    check(dc == bc == scale(g * (2 - g), outer(E1, E1)), f"T3: collinear repeated-value coincidence at s={s}")

# ---------------------------------------------------------------------------
# T3 multiplicity m: orthonormal addresses, same value, sum and first queries
# ---------------------------------------------------------------------------
for m in (2, 3, 4):
    basis = [unit(m, j) for j in range(m)]
    for s in (Q(1, 2), Q(3, 5)):
        g = 1 - s * s
        dm = zero(m)
        bm = zero(m)
        for uj in basis:
            dm = delta_write(dm, uj, basis[0], g)
            bm = balanced_write(bm, uj, basis[0], s, g)
        sum_q = tuple(sum(basis[j][i] for j in range(m)) for i in range(m))
        check(mv(dm, sum_q) == vscale(g * m, basis[0]), f"T3: delta sum-query g*m at m={m},s={s}")
        geom = sum(s ** (m - 1 - j) for j in range(m))
        check(geom == (1 - s ** m) / (1 - s), f"T3: geometric attenuation sum at m={m},s={s}")
        check(mv(bm, sum_q) == vscale(g * geom, basis[0]), f"T3: balanced sum-query g*(1-s^m)/(1-s) at m={m},s={s}")
        check(mv(dm, basis[0]) == vscale(g, basis[0]), f"T3: delta first-address read g at m={m},s={s}")
        check(mv(bm, basis[0]) == vscale(g * (s ** (m - 1)), basis[0]), f"T3: balanced first-address read g*s^(m-1) at m={m},s={s}")

# ---------------------------------------------------------------------------
# T1 synthetic oracle identity and the measured floor-noise split
# ---------------------------------------------------------------------------
R8 = Q(1732076671, 2147483648)
check(Q(2) * (Q(1) - Q(15, 16) ** 8) == R8, "T1: R8 survival expectation identity")
check(Q(2) * (16 ** 8 - 15 ** 8) == R8 * (16 ** 8), "T1: R8 numerator identity")


def survive_fraction(K, L):
    """Exact expected fraction of last-occurrence survivors over all L^K labels."""
    total = 0
    for code in range(L ** K):
        labels = []
        n = code
        for _ in range(K):
            labels.append(n % L)
            n //= L
        seen_later = set()
        survivors = 0
        for i in range(K - 1, -1, -1):
            if labels[i] not in seen_later:
                survivors += 1
            seen_later.add(labels[i])
        total += survivors
    return Q(total, L ** K * K)


def closed_survive(K, L):
    return Q(L, K) * (1 - Q(L - 1, L) ** K)


for K, L in ((2, 2), (3, 2), (2, 3), (3, 3), (4, 2)):
    check(survive_fraction(K, L) == closed_survive(K, L), f"T1: closed-form survival K={K},L={L}")

# B1-vs-delta kill gap: 78 vs 80 of 768, pooled rate 79/768, z^2 = 1536/54431 < 1.
POOLED = Q(78 + 80, 2 * 768)
VAR_DIFF = 2 * 768 * POOLED * (1 - POOLED)
Z2 = (80 - 78) ** 2 / VAR_DIFF
check(Z2 == Q(1536, 54431), "T1: B1-vs-delta gap z^2 exact value")
check(Z2 < 1, "T1: the 2-query kill gap is under one sigma (coin flip)")

print("verify_b1_peel_q: groups=10 checks=%d failures=%d" % (CHECKS, len(FAILURES)))
print("VERDICT: FALSE_BEDROCK_SUSPECT(distinct-address) / TRUE_OBSTRUCTION(repeated-collinear)")
print("T1: kill gap z^2=%s (<1, noise)" % Z2)
print("T2: delta==balanced on orthogonal-distinct; balanced dominates distinct-correlated by g*s*(1-s)*rho^2")
print("T3: delta dominates repeated-correlated by g*(1-s)*(1-rho^2); balanced dominates distinct-correlated")
print("T4: R8=%s, ball sharp law c^2<=(1-a^2)(1-b^2) with c=1-s^2 exact-boundary" % Q(1732076671, 2147483648))
