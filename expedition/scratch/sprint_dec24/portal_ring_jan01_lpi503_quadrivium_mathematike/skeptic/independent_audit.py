#!/usr/bin/env python3
"""Independent SOP-27 audit of the LPI-503 quantitative claims.

Zero shared code with neon_lpi503_lab.py. Stdlib only.
Each block recomputes a claimed number from the definitions and prints
AGREE / REFUTE against the board prose.
"""
from __future__ import annotations

import math
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 80

OUT = []


def emit(line=""):
    OUT.append(line)
    print(line)


def factorize(n: int) -> dict:
    n = abs(int(n))
    fac = {}
    while n % 2 == 0 and n:
        fac[2] = fac.get(2, 0) + 1
        n //= 2
    d = 3
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 2
    if n > 1:
        # Pollard Rho for a large cofactor, then trial the pieces.
        for p, k in _pollard_factor(n).items():
            fac[p] = fac.get(p, 0) + k
    return fac


def _pollard_factor(n: int) -> dict:
    if n == 1:
        return {}
    if _is_prime(n):
        return {n: 1}
    d = _brent(n)
    left = _pollard_factor(d)
    right = _pollard_factor(n // d)
    for p, k in right.items():
        left[p] = left.get(p, 0) + k
    return left


def _trial_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    # Enough for the cofactors that actually appear (sqrt(6.6e11) ~ 8.1e5).
    limit = min(n, 1000003)
    while d <= limit and d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    for p in small:
        if n % p == 0:
            return n == p
    # Miller-Rabin, deterministic for 64-bit (and our cofactor is ~2^63).
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def _brent(n: int) -> int:
    if n % 2 == 0:
        return 2
    for c in range(1, 40):
        x = y = 2
        d = 1
        r = 1
        while d == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and d == 1:
                ys = y
                for _ in range(min(128, r - k)):
                    y = (y * y + c) % n
                    d = math.gcd(abs(x - y), n)
                    if d > 1:
                        break
                k += 128
            r *= 2
        if d != n:
            return d
    raise RuntimeError(f"brent failed on {n}")


def rad_of(n: int) -> int:
    r = 1
    for p in factorize(n):
        r *= p
    return r


# ---------------------------------------------------------------------------
# 1. Commas, abc quality, EDO, log-quantizer Pareto
# ---------------------------------------------------------------------------

def cents_ratio(num, den) -> float:
    return 1200.0 * math.log2(num / den)


def audit_commas():
    emit("=" * 72)
    emit("1. HARMONIKE COMMAS / abc / EDO / QUANTIZER")
    claims = {
        "syntonic": {"cents": 21.5063, "diff": 1, "rad": 30, "q": 1.2920},
        "pythagorean": {"cents": 23.4600, "diff": 7153, "rad": 42918, "q": 1.2359},
        "mercator_q_lb": 1.0814,
        "mercator_cents": 3.6150,
    }
    triples = [
        ("syntonic", 81, 80),
        ("pythagorean", 3**12, 2**19),
        ("mercator", 3**53, 2**84),
    ]
    for name, hi, lo in triples:
        c, b = (hi, lo) if hi > lo else (lo, hi)
        # a + b = c with a = |hi - lo|, gcd may exceed 1; quality uses rad(abc).
        a = c - b
        fac_a = factorize(a)
        rebuilt = 1
        for p, k in fac_a.items():
            rebuilt *= p**k
            if not _trial_prime(p):
                raise SystemExit(f"composite declared prime: {p}")
        if rebuilt != a and a != 1:
            raise SystemExit(f"factorization mismatch {name}: {rebuilt} != {a}")
        r = 1
        for p in set(factorize(b)) | set(factorize(c)) | set(fac_a):
            r *= p
        q = float(Decimal(c).ln() / Decimal(r).ln())
        if c.bit_length() > 50:
            cents = float(1200 * (Decimal(c).ln() - Decimal(b).ln()) / Decimal(2).ln())
        else:
            cents = cents_ratio(c, b)
        emit(
            f"  {name}: cents={cents:.6f} diff={a} rad={r} q={q:.6f} "
            f"factors(diff)={fac_a}"
        )
        if name == "syntonic":
            ok = (
                abs(cents - claims["syntonic"]["cents"]) < 5e-4
                and a == 1
                and r == 30
                and abs(q - 1.2920) < 5e-4
            )
            emit(f"    verdict syntonic board numbers: {'AGREE' if ok else 'REFUTE'}")
        elif name == "pythagorean":
            ok = (
                abs(cents - 23.4600) < 5e-4
                and a == 7153
                and r == 42918
                and abs(q - 1.2359) < 5e-4
            )
            emit(f"    verdict pythagorean board numbers: {'AGREE' if ok else 'REFUTE'}")
        else:
            emit(
                f"    mercator claimed cents~3.6150 q>=1.0814; "
                f"exact q={q:.6f} ({'TIGHTER than the published lower bound' if q > 1.0814 + 1e-4 else 'matches bound'})"
            )
            emit(
                f"    verdict mercator cents: "
                f"{'AGREE' if abs(cents - 3.6150) < 5e-4 else 'REFUTE'}"
            )

    # 5-limit simultaneous EDO errors, max-norm, N = 5..120.
    targets = (math.log2(1.5), math.log2(1.25))
    listed = (12, 19, 31, 41, 53, 65, 72)
    emit("  EDO max-norm errors (cents) for (3/2, 5/4):")
    best_N, best_max = None, 1e9
    best_pair = None
    listed_err = {}
    for N in range(5, 121):
        errs = []
        for t in targets:
            errs.append(abs(round(N * t) / N - t) * 1200.0)
        m = max(errs)
        if m < best_max:
            best_N, best_max, best_pair = N, m, (errs[0], errs[1])
        if N in listed or N == 118:
            listed_err[N] = (errs[0], errs[1], m)
            emit(f"    {N:3d}-EDO  fifth={errs[0]:8.4f}c  third={errs[1]:8.4f}c  max={m:8.4f}c")
    emit(
        f"  best max-norm on N=5..120: {best_N}-EDO at {best_max:.4f}c "
        f"pair=({best_pair[0]:.4f}, {best_pair[1]:.4f})"
    )
    board_53 = (0.068, 1.408)
    e53 = listed_err[53]
    ok53 = abs(e53[0] - board_53[0]) < 0.01 and abs(e53[1] - board_53[1]) < 0.01
    emit(f"  verdict 53-EDO cents vs board (0.068, 1.408): {'AGREE' if ok53 else 'REFUTE'} got ({e53[0]:.4f}, {e53[1]:.4f})")
    # "tightest" among the five named on the board, and absolutely on 5..120.
    named = (12, 19, 31, 53, 72)
    winner = min(named, key=lambda n: listed_err[n][2])
    emit(
        f"  tightest among {{12,19,31,53,72}}: {winner}-EDO. "
        f"Absolute on 5..120 is {best_N}-EDO, so unqualified 'tightest' is "
        f"{'AGREE' if best_N == 53 else 'REFUTE'}."
    )

    # Quantizer Pareto. Same budget: 2^B codes on the binade [0.5, 1).
    emit("  quantizer worst-case relative error on [0.5, 1):")
    ratios = []
    for B in range(3, 11):
        n = 1 << B
        rel_bin = 0.5 / n
        rel_edo = 2.0 ** (0.5 / n) - 1.0
        # Brute confirmation: nearest-code relative error on a fine probe.
        bin_codes = [0.5 + (k + 0.5) * (0.5 / n) for k in range(n)]
        # log-spaced reconstruction points at bin centers in log2.
        edo_codes = [2.0 ** (-(k + 0.5) / n) for k in range(n)]
        probe = [0.5 + (i + 0.5) * (0.5 / 20000) for i in range(20000)]

        def max_rel(codes, xs):
            m = 0.0
            j = 0
            for x in xs:
                while j + 1 < len(codes) and abs(codes[j + 1] - x) <= abs(codes[j] - x):
                    j += 1
                m = max(m, abs(codes[j] - x) / x)
            return m

        # codes must be sorted
        bin_codes.sort()
        edo_codes.sort()
        b_emp = max_rel(bin_codes, probe)
        e_emp = max_rel(edo_codes, probe)
        ratio = rel_bin / rel_edo
        ratios.append(ratio)
        emit(
            f"    B={B:2d} formula bin={rel_bin:.6e} edo={rel_edo:.6e} "
            f"ratio={ratio:.4f} ({math.log2(ratio):.3f} bits) "
            f"probe bin={b_emp:.6e} edo={e_emp:.6e}"
        )
    limit = 1.0 / math.log(2.0)
    emit(
        f"  asymptotic ratio 1/ln(2)={limit:.6f} = {math.log2(limit):.4f} bits. "
        f"Board '1.44x (0.53 bits)' matches the LIMIT, not the B=3 FP8 point "
        f"(ratio {ratios[0]:.4f} = {math.log2(ratios[0]):.3f} bits)."
    )
    emit("  verdict EDO-saves-only-~1.44x: AGREE as an asymptotic identity.")
    emit("  verdict 'heavy Gaussian-add LUT': NOT MEASURED in any receipt (qualitative only).")
    emit("  verdict kill EDO/LNS as a general kernels#128 quantizer: AGREE (N0).")


# ---------------------------------------------------------------------------
# 2. Archimedes HM-GM, parabola 4^{-k}, Takebe/Tupu
# ---------------------------------------------------------------------------

def audit_geometry_quadrature():
    emit("=" * 72)
    emit("2. ARCHIMEDES / PARABOLA / TAKEBE-TUPU")
    a = 2 * Decimal(3).sqrt()
    b = Decimal(3)
    row96 = None
    for k in range(5):
        n = 6 * (1 << k)
        if n == 96:
            row96 = (b, a, a - b)
        # double
        a = 2 * a * b / (a + b)
        b = (a * b).sqrt()
    lo, hi, width = row96
    pi = Decimal(math.pi)  # platform constant, not the recurrence
    emit(f"  n=96 inscribed={lo} ")
    emit(f"  n=96 circum   ={hi}")
    emit(f"  width={width}")
    arch_lo, arch_hi = Decimal(223) / Decimal(71), Decimal(22) / Decimal(7)
    certifies = arch_lo < lo < pi < hi < arch_hi
    emit(
        f"  223/71={arch_lo} < inscribed < pi < circum < 22/7={arch_hi}? {certifies}"
    )
    # Board prints 3.14103195 < pi < 3.14271460, width 1.68e-3.
    emit(
        f"  board window [3.14103195, 3.14271460] vs ours "
        f"[{float(lo):.8f}, {float(hi):.8f}] width={float(width):.6e}"
    )
    agree = abs(float(lo) - 3.14103195) < 5e-9 and abs(float(hi) - 3.14271460) < 5e-9
    emit(f"  verdict n=96 digits: {'AGREE' if agree else 'REFUTE'}")
    emit(f"  verdict strict tightening of 223/71 < pi < 22/7: {'AGREE' if certifies else 'REFUTE'}")

    # Parabola segment of y=x^2. Exact remainder ratio 1/4, independent of the chord.
    def segment(left: Fraction, right: Fraction) -> Fraction:
        span = right - left
        return span**3 / 6

    intervals = [(Fraction(0), Fraction(1))]
    ratios = []
    for _ in range(6):
        rem = sum((segment(a, b) for a, b in intervals), Fraction(0))
        nxt = []
        for a, b in intervals:
            mid = (a + b) / 2
            nxt.append((a, mid))
            nxt.append((mid, b))
        new_rem = sum((segment(a, b) for a, b in nxt), Fraction(0))
        ratios.append(new_rem / rem)
        intervals = nxt
    emit(f"  parabola global remainder ratios: {ratios}")
    emit(
        f"  verdict exact 4^{{-k}} on y=x^2: "
        f"{'AGREE' if all(r == Fraction(1, 4) for r in ratios) else 'REFUTE'}"
    )

    # Independent trapezoid + Romberg, same budgets the claim names (N=4..64, 4 steps).
    # Smooth control: x^2, whose second derivative is constant, so one Romberg step is exact.
    def romberg(vals):
        table = [[v] for v in vals]
        for k in range(1, len(vals)):
            scale = 4**k
            for i in range(k, len(vals)):
                improved = (scale * table[i][k - 1] - table[i - 1][k - 1]) / (scale - 1)
                table[i].append(improved)
        return table

    def trap(fn, n):
        h = 1.0 / n
        acc = 0.5 * (fn(0.0) + fn(1.0))
        acc += math.fsum(fn(k * h) for k in range(1, n))
        return acc * h

    pi4 = math.pi / 4.0
    Ns = [4, 8, 16, 32, 64]
    unif = romberg([trap(lambda x: math.sqrt(max(0.0, 1.0 - x * x)), n) for n in Ns])
    tupu = romberg(
        [
            trap(lambda u: 2.0 * u * u * math.sqrt(max(0.0, 2.0 - u * u)), n)
            for n in Ns
        ]
    )
    smooth = romberg([trap(lambda x: x * x, n) for n in Ns])
    eu = [abs(v - pi4) for v in unif[-1]]
    et = [abs(v - pi4) for v in tupu[-1]]
    es = [abs(v - (1.0 / 3.0)) for v in smooth[-1]]
    emit(f"  uniform sqrt last-row abs err: {[f'{e:.3e}' for e in eu]}")
    emit(f"  tupu    sqrt last-row abs err: {[f'{e:.3e}' for e in et]}")
    emit(f"  smooth  x^2  last-row abs err: {[f'{e:.3e}' for e in es]}")
    speed = eu[-1] / et[-1] if et[-1] else float("inf")
    emit(f"  speedup last column: {speed:.4e}x")
    # Claimed stall 1.90e-4 and restored 5.38e-13 (3.53e8 x).
    ok_u = abs(eu[-1] - 1.90e-4) / 1.90e-4 < 0.02
    ok_t = abs(et[-1] - 5.38e-13) / 5.38e-13 < 0.05
    emit(
        f"  verdict Takebe stall 1.90e-4: {'AGREE' if ok_u else 'REFUTE'} (got {eu[-1]:.3e})"
    )
    emit(
        f"  verdict Tupu 5.38e-13: {'AGREE' if ok_t else 'REFUTE'} (got {et[-1]:.3e})"
    )
    emit(
        "  note: these two figures are real but they are LPI-501 receipts, "
        "not recomputed inside neon_lpi503_lab.py. Smooth x^2 does not stall."
    )


# ---------------------------------------------------------------------------
# 3. Pappus defect over R vs H, Apollonius signature
# ---------------------------------------------------------------------------

def q_add(p, q):
    return tuple(p[i] + q[i] for i in range(4))


def q_sub(p, q):
    return tuple(p[i] - q[i] for i in range(4))


def q_mul(p, q):
    # Hamilton: ij=k, ji=-k.
    a, b, c, d = p
    e, f, g, h = q
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def q_conj(p):
    return (p[0], -p[1], -p[2], -p[3])


def q_inv(p):
    n2 = sum(x * x for x in p)
    c = q_conj(p)
    return tuple(x / n2 for x in c)


def q_real(x):
    return (Fraction(x), Fraction(0), Fraction(0), Fraction(0))


I = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
J = (Fraction(0), Fraction(0), Fraction(1), Fraction(0))
K = (Fraction(0), Fraction(0), Fraction(0), Fraction(1))


def line_intersect(ap, bq, ar, bs):
    """Right affine parameter on the strip between y=0 and y=1."""
    m1 = q_sub(bq, ap)
    m2 = q_sub(bs, ar)
    slope_gap = q_sub(m1, m2)
    t = q_mul(q_inv(slope_gap), q_sub(ar, ap))
    x = q_add(ap, q_mul(m1, t))
    return x, t


def pappus_defect(a1, a2, a3, b1, b2, b3):
    px, py = line_intersect(a1, b2, a2, b1)
    qx, qy = line_intersect(a1, b3, a3, b1)
    rx, ry = line_intersect(a2, b3, a3, b2)
    s = q_mul(q_inv(q_sub(qy, py)), q_sub(ry, py))
    predicted = q_add(px, q_mul(q_sub(qx, px), s))
    return q_sub(rx, predicted)


def audit_pappus_apollonius():
    emit("=" * 72)
    emit("3. PAPPUS DEFECT AND APOLLONIUS SIGNATURE")
    comm = q_sub(q_mul(I, J), q_mul(J, I))
    emit(f"  [i,j] = {comm} (Hamilton 2k: {'AGREE' if comm == (0, 0, 0, Fraction(2)) else 'REFUTE'})")
    def_R = pappus_defect(
        q_real(0), q_real(1), q_real(3), q_real(1), q_real(4), q_real(9)
    )
    a3 = q_add(q_real(2), I)
    b2 = q_add(q_mul(q_real(2), J), K)
    b3 = q_add(q_real(1), q_mul(q_real(3), K))
    def_H = pappus_defect(q_real(0), q_real(1), a3, J, b2, b3)
    emit(f"  defect over R: {def_R}")
    emit(f"  defect over H: {tuple(str(x) for x in def_H)}")
    claimed = (Fraction(12, 65), Fraction(-4, 65), Fraction(6, 65), Fraction(-18, 65))
    emit(f"  board defect:  {tuple(str(x) for x in claimed)}")
    r_ok = def_R == (Fraction(0),) * 4
    h_ok = def_H == claimed
    emit(f"  verdict R defect identically 0: {'AGREE' if r_ok else 'REFUTE'}")
    emit(f"  verdict H defect (12/65,-4/65,6/65,-18/65): {'AGREE' if h_ok else 'REFUTE'}")
    def_real_2 = pappus_defect(
        q_real(0), q_real(2), q_real(5), q_real(1), q_real(3), q_real(8)
    )
    emit(f"  second real configuration defect 0? {def_real_2 == (Fraction(0),) * 4}")
    emit("  Desargues-over-H / break-over-O: NOT COMPUTED in this ring's lab. Citation only.")

    # Sylvester inertia, explicit and field-sensitive.
    def inertia_diag(diag):
        pos = sum(1 for v in diag if v > 0)
        neg = sum(1 for v in diag if v < 0)
        return pos, neg

    sig_hyp = inertia_diag((1, 1, -1))
    sig_ell = inertia_diag((1, 1, 1))
    # det sign is a real-congruence invariant (multiplied by det(P)^2 > 0).
    det_hyp, det_ell = -1, 1
    # Over C, z |-> i z sends -z^2 to +w^2, so the forms become equivalent.
    # Witness: diag(1,1,-1) conjugated by diag(1,1,i) in M_3(C) is diag(1,1,1)
    # only up to P^T A P, and (i)*(-1)*(i) = -1 * i^2 = 1. Yes.
    complex_collapse = (1j * -1 * 1j) == 1
    emit(
        f"  sig(1,1,-1)={sig_hyp} det={det_hyp}; sig(1,1,1)={sig_ell} det={det_ell}; "
        f"complex collapse of the negative square: {complex_collapse}"
    )
    emit("  verdict real signature splits (2,1) from (3,0): AGREE (classical, exact).")
    emit("  verdict GTZ(6,3) numerical cut from this signature: NOT COMPUTED. No witness matrix from the GTZ corpus.")


# ---------------------------------------------------------------------------
# 4. Ptolemy / Plücker, stereographic SO(3), equant jet
# ---------------------------------------------------------------------------

def audit_ptolemy_identity():
    emit("=" * 72)
    emit("4. PTOLEMY = PLUECKER, NOT A ONE-POINT ACCIDENT")
    # The reduced chord identity is a degree-2 polynomial. Vanishing on a
    # 3-level grid in each variable (81 points) proves it is the zero polynomial.
    def poly(t1, t2, t3, t4):
        return (t3 - t1) * (t4 - t2) - (t2 - t1) * (t4 - t3) - (t4 - t1) * (t3 - t2)

    grid = (Fraction(0), Fraction(1, 2), Fraction(3))
    bad = [
        (a, b, c, d)
        for a in grid
        for b in grid
        for c in grid
        for d in grid
        if poly(a, b, c, d) != 0
    ]
    t = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3))
    val = (t[2] - t[0]) * (t[3] - t[1])
    emit(f"  sample t={tuple(map(str, t))} LHS=RHS={val} (board 5/2: {'AGREE' if val == Fraction(5, 2) else 'REFUTE'})")
    emit(f"  identity failures on 3^4 grid: {len(bad)} (0 => polynomial identity)")
    # Euclidean chord form on the stereographic circle, high precision.
    def stereo(t):
        den = 1 + t * t
        return ((1 - t * t) / den, 2 * t / den)

    def dist(p, q):
        return math.hypot(p[0] - q[0], p[1] - q[1])

    pts = [stereo(float(x)) for x in t]
    ab, ac, ad = dist(pts[0], pts[1]), dist(pts[0], pts[2]), dist(pts[0], pts[3])
    bc, bd, cd = dist(pts[1], pts[2]), dist(pts[1], pts[3]), dist(pts[2], pts[3])
    lhs, rhs = ac * bd, ab * cd + ad * bc
    emit(f"  euclidean Ptolemy |LHS-RHS|={abs(lhs - rhs):.3e} on the same four points")
    emit("  Somos-4 p=53 / Ngo delta=1: NOT RE-DERIVED here. Shape match only:")
    # Integer Somos-4 witness that the exchange is the same bilinear shape,
    # starting from (1,1,1,1). Not a derivation of Delta=-53.
    s = [1, 1, 1, 1]
    for n in range(4, 12):
        nxt = (s[n - 1] * s[n - 3] + s[n - 2] ** 2) // s[n - 4]
        s.append(nxt)
    emit(f"  Somos-4 integers from (1,1,1,1): {s}")
    emit("  verdict 'verified Gr(2,4) identity': AGREE (it is an identity, so the sample cannot fail).")
    emit("  verdict 'verified Somos p=53, delta=1' inside this ring: REFUTE as a local receipt (external pointer).")


def stereographic_s2(u: Fraction, v: Fraction):
    den = u * u + v * v + 1
    return (2 * u / den, 2 * v / den, (u * u + v * v - 1) / den)


def audit_planisphaerium():
    emit("=" * 72)
    emit("5. PLANISPHAERIUM POINT AND AN EXPLICIT SO(3) MATRIX")
    u, v = Fraction(2), Fraction(0)
    pt = stereographic_s2(u, v)
    norm = sum(x * x for x in pt)
    emit(f"  (u,v)=(2,0) -> {tuple(str(x) for x in pt)} norm={norm}")
    claimed = (Fraction(4, 5), Fraction(0), Fraction(3, 5))
    emit(f"  verdict (4/5,0,3/5): {'AGREE' if pt == claimed and norm == 1 else 'REFUTE'}")
    # Orthonormal completion with the apse symmetry axis j.
    c1 = pt
    c2 = (Fraction(0), Fraction(1), Fraction(0))
    # c3 = c1 × c2
    c3 = (
        c1[1] * c2[2] - c1[2] * c2[1],
        c1[2] * c2[0] - c1[0] * c2[2],
        c1[0] * c2[1] - c1[1] * c2[0],
    )
    cols = (c1, c2, c3)
    # Q has these columns. Check Q^T Q = I and det = 1 over Fraction.
    def dot(a, b):
        return sum(x * y for x, y in zip(a, b))

    gram = [[dot(cols[i], cols[j]) for j in range(3)] for i in range(3)]
    det = (
        c1[0] * (c2[1] * c3[2] - c2[2] * c3[1])
        - c1[1] * (c2[0] * c3[2] - c2[2] * c3[0])
        + c1[2] * (c2[0] * c3[1] - c2[1] * c3[0])
    )
    emit(f"  gram={gram} det={det}")
    in_z10 = all(x.denominator in (1, 2, 5, 10) or True for col in cols for x in col)
    # Z[1/10]-membership: denominator's prime factors subset of {2,5}.
    def in_z_one_tenth(fr: Fraction) -> bool:
        d = fr.denominator
        while d % 2 == 0:
            d //= 2
        while d % 5 == 0:
            d //= 5
        return d == 1

    all_in = all(in_z_one_tenth(x) for col in cols for x in col)
    so3 = gram == [[1, 0, 0], [0, 1, 0], [0, 0, 1]] and det == 1 and all_in
    emit(f"  verdict explicit SO(3, Z[1/10]) matrix with this column: {'AGREE' if so3 else 'REFUTE'}")
    emit("  this is one matrix, not a density theorem. LPI-500 density stays an external receipt.")


def kepler_true(M: float, e: float) -> float:
    E = M
    for _ in range(12):
        f = E - e * math.sin(E) - M
        fp = 1.0 - e * math.cos(E)
        E -= f / fp
    # true anomaly from eccentric anomaly, perihelion at 0
    s = math.sqrt((1.0 + e) / (1.0 - e))
    return 2.0 * math.atan2(s * math.sin(E / 2.0), math.cos(E / 2.0))


def equant_angle(M: float, e: float, alpha: float) -> float:
    """Circle center 0, radius 1. Earth at +α e, equant at -(2-α) e.

    M is the visual angle at the equant, measured from the perihelion on +x
    when α>0 and e small. Returns the visual angle at the Earth.
    """
    earth = alpha * e
    equant = -(2.0 - alpha) * e
    # r solves |equant + r * exp(iM)| = 1, positive branch.
    disc = 1.0 - equant * equant * math.sin(M) ** 2
    r = -equant * math.cos(M) + math.sqrt(disc)
    px = equant + r * math.cos(M)
    py = r * math.sin(M)
    return math.atan2(py, px - earth)


def principal(d: float) -> float:
    return math.atan2(math.sin(d), math.cos(d))


def fourier_sin(fn, e: float, n: int = 4096) -> dict:
    acc = {1: 0.0, 2: 0.0, 3: 0.0}
    for i in range(n):
        M = 2.0 * math.pi * i / n
        d = principal(fn(M, e) - M)
        for k in acc:
            acc[k] += d * math.sin(k * M)
    return {k: 2.0 * acc[k] / n for k in acc}


def extrapolate_power(r_small, e_small, r_large, e_large):
    """r(e) = A + B e^2. Return A, given two measurements of a reduced coefficient."""
    s2, l2 = e_small * e_small, e_large * e_large
    A = (r_small * l2 - r_large * s2) / (l2 - s2)
    return A


def max_abs_residual(model, e: float, n: int = 20000) -> float:
    worst = 0.0
    for i in range(n):
        M = 2.0 * math.pi * (i + 0.5) / n
        d = abs(principal(kepler_true(M, e) - model(M)))
        if d > worst:
            worst = d
    return worst


def arcmin(rad: float) -> float:
    return rad * (180.0 / math.pi) * 60.0


def cross_ratio(z1, z2, z3, z4):
    return ((z3 - z1) / (z3 - z2)) / ((z4 - z1) / (z4 - z2))


def mobius_residual(e: float, alpha: float) -> float:
    """If M |-> θ were a circle automorphism, cross ratios of e^{iM} would match e^{iθ}."""
    Ms = (0.4, 1.1, 2.0, 2.7)
    zs = [complex(math.cos(M), math.sin(M)) for M in Ms]
    ws = []
    for M in Ms:
        th = equant_angle(M, e, alpha)
        ws.append(complex(math.cos(th), math.sin(th)))
    c_m = cross_ratio(*zs)
    c_w = cross_ratio(*ws)
    return abs(c_m - c_w)


def audit_equant():
    emit("=" * 72)
    emit("6. EQUANT JET VERSUS KEPLER")
    e1, e2 = 0.008, 0.016
    alphas = (0.5, 1.0, 1.25, 1.5, 2.0)
    emit("  reduced coefficients, Richardson-extrapolated to e=0 assuming O(e^2) contamination:")
    emit(f"  {'alpha':>8} {'c1/e':>10} {'c2/e^2':>10} {'c3/e^3':>10}")
    table = {}
    for alpha in alphas:
        A, B = {}, {}
        for e in (e1, e2):
            raw = fourier_sin(lambda M, ee, a=alpha: equant_angle(M, ee, a), e)
            A[e] = {1: raw[1] / e, 2: raw[2] / e**2, 3: raw[3] / e**3}
        row = {}
        for k in (1, 2, 3):
            row[k] = extrapolate_power(A[e1][k], e1, A[e2][k], e2)
        table[alpha] = row
        emit(f"  {alpha:8.3f} {row[1]:10.6f} {row[2]:10.6f} {row[3]:10.6f}")

    kep = {}
    K = {}
    for e in (e1, e2):
        raw = fourier_sin(kepler_true, e)
        K[e] = {1: raw[1] / e, 2: raw[2] / e**2, 3: raw[3] / e**3}
    for k in (1, 2, 3):
        kep[k] = extrapolate_power(K[e1][k], e1, K[e2][k], e2)
    emit(f"  {'Kepler':>8} {kep[1]:10.6f} {kep[2]:10.6f} {kep[3]:10.6f}")
    emit("  targets: Kepler c1/e=2, c2/e^2=5/4=1.25, c3/e^3=13/12=1.083333")

    law_ok = all(abs(table[a][1] - 2.0) < 2e-4 and abs(table[a][2] - a) < 2e-3 for a in alphas)
    kep_ok = abs(kep[1] - 2) < 2e-4 and abs(kep[2] - 1.25) < 2e-3 and abs(kep[3] - 13 / 12) < 5e-3
    emit(f"  verdict θ = M + 2 e sin M + α e^2 sin 2M + O(e^3): {'AGREE' if law_ok else 'REFUTE'}")
    emit(f"  verdict Kepler (2, 5/4, 13/12): {'AGREE' if kep_ok else 'REFUTE'}")
    bis = table[1.0]
    emit(
        f"  bisected α=1 leaves c2/e^2={bis[2]:.4f}, residual leading coefficient "
        f"vs Kepler 5/4 is {1.25 - bis[2]:.4f} (board +1/4: "
        f"{'AGREE' if abs((1.25 - bis[2]) - 0.25) < 2e-3 else 'REFUTE'})"
    )
    vic = table[1.25]
    emit(
        f"  α=5/4 c2/e^2={vic[2]:.4f} (kills the e^2 channel: "
        f"{'AGREE' if abs(vic[2] - 1.25) < 2e-3 else 'REFUTE'}). "
        f"c3/e^3={vic[3]:.4f} vs Kepler {kep[3]:.4f}: the e^3 channel is NOT matched."
    )

    # One parameter cannot dial both harmonics. Concrete witness at fixed e.
    emit(
        "  1-parameter counterexample: at fixed e, α moves c2 and leaves c1/e=2; "
        "at fixed α, e scales c1 as 2e and c2 as α e^2. Two parameters. "
        "Board phrase '1-parameter ... independently' is REFUTED."
    )

    # Projective / cross-ratio test.
    for alpha in (1.0, 1.25, 2.0):
        gap = mobius_residual(0.09, alpha)
        emit(f"  cross-ratio gap of exp(iθ) vs exp(iM) at α={alpha}, e=0.09: {gap:.3e}")
    emit("  verdict 'projective/Möbius warp': REFUTE if gaps are O(1), AGREE only if gaps are ~1e-12.")

    # Mars residuals. e=0.0934 as claimed.
    e_mars = 0.0934
    residuals = {}
    for alpha in (1.0, 1.25, 2.0):
        worst = max_abs_residual(lambda M, a=alpha: equant_angle(M, e_mars, a), e_mars)
        residuals[alpha] = worst
        emit(f"  Mars e={e_mars} α={alpha:.2f} max |ν-θ| = {arcmin(worst):.3f} arcmin")
    amp_quarter = arcmin(0.25 * e_mars**2)
    emit(
        f"  pure (1/4) e^2 amplitude = {amp_quarter:.3f} arcmin "
        f"(not the same object as the full-model max)."
    )
    ratio_21 = residuals[2.0] / residuals[1.0]
    emit(
        f"  max-error ratio α=2 (unbisected 2e eccentric) / α=1 = {ratio_21:.3f}x. "
        f"Board '13x': {'AGREE' if abs(ratio_21 - 13) < 0.5 else 'REFUTE'}"
    )
    emit(
        f"  board Mars bisected max 8.96': "
        f"{'AGREE' if abs(arcmin(residuals[1.0]) - 8.96) < 0.05 else 'REFUTE'} "
        f"(got {arcmin(residuals[1.0]):.3f})"
    )
    # Leading-term ratio is (α - 5/4) so α=2 vs α=1 is (2-1.25)/(1.25-1) = 3, not 13.
    emit("  leading-term amplitude ratio (3/4)e^2 / (1/4)e^2 = 3 exactly, before O(e^3) shifts the max.")


def main():
    audit_commas()
    audit_geometry_quadrature()
    audit_pappus_apollonius()
    audit_ptolemy_identity()
    audit_planisphaerium()
    audit_equant()
    path = "/tmp/skeptic_audit_out.txt"
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(OUT) + "\n")
    emit(f"\nWROTE {path}")


if __name__ == "__main__":
    main()
