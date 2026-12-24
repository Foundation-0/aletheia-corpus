#!/usr/bin/env python3
"""Exact-Q R4 Verification Suite for Frontier Strike 8 (Grand-Braid Object):
Semiring Gauge-Mixing Obstruction Functor G_S across (Q_{>0}, +, *) and (Q, max, +),
Universal k-Cycle Subspace Arrangement, Symplectic Area & Multi-Chirality Flips,
Universal 2-Kernel Representation & 2-Fiber Quotient-LP Unification, Sharp m=1->2
Condorcet Universality Phase Transition, and Honest Law-5 Separation Walls.

CPU-only, pure Python standard library only (fractions.Fraction + int).
Zero floating-point literals or operations. Zero bare assert statements.
"""

from fractions import Fraction
import itertools


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# Exact rational linear algebra & certified Farkas solver over Q
# ---------------------------------------------------------------------------

def rref_q(rows: list[list[Fraction]], ncols: int) -> tuple[list[list[Fraction]], list[int]]:
    A = [[Fraction(x) for x in r] for r in rows]
    m = len(A)
    piv_cols: list[int] = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1, 1) / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(ncols)]
        piv_cols.append(c)
        r += 1
    return A[:r], piv_cols


def row_in_span(row: list[Fraction], basis: list[list[Fraction]], pivs: list[int]) -> bool:
    v = list(row)
    for br, pc in zip(basis, pivs):
        if v[pc] != 0:
            f = v[pc]
            v = [v[j] - f * br[j] for j in range(len(v))]
    return all(x == 0 for x in v)


def dual_farkas_infeasible(rows: list[list[Fraction]]) -> tuple[bool, list[Fraction] | None]:
    """Exact certified Farkas solver over Q for strict homogeneous system A x > 0.
    Returns (True, y) with verified y >= 0, sum y = 1, y^T A = 0 iff A x > 0 is INFEASIBLE;
    otherwise returns (False, None)."""
    m = len(rows)
    n = len(rows[0])
    eqs = [[Fraction(rows[i][j]) for i in range(m)] + [Fraction(0)] for j in range(n)]
    eqs.append([Fraction(1)] * m + [Fraction(1)])
    A = [r[:] for r in eqs]
    r = 0
    for c in range(m):
        piv = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1) / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(m + 1)]
        r += 1
    for row in A[r:]:
        if row[-1] != 0:
            return False, None
    A = A[:r]
    for i in range(len(A)):
        if A[i][-1] < 0:
            A[i] = [-x for x in A[i]]
    num_eq = len(A)
    tot_v = m + num_eq
    tab = [
        A[i][:m] + [Fraction(1 if j == i else 0) for j in range(num_eq)] + [A[i][-1]]
        for i in range(num_eq)
    ]
    basis = [m + i for i in range(num_eq)]
    obj = [Fraction(0)] * (tot_v + 1)
    for i in range(num_eq):
        for j in range(m):
            obj[j] -= tab[i][j]
        obj[-1] += tab[i][-1]
    for _ in range(500):
        enter = next((j for j in range(tot_v) if obj[j] < 0), None)
        if enter is None:
            break
        leave = None
        best = None
        for i in range(num_eq):
            if tab[i][enter] > 0:
                rat = tab[i][-1] / tab[i][enter]
                if best is None or rat < best or (rat == best and basis[i] < basis[leave]):
                    best = rat
                    leave = i
        if leave is None:
            break
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for i in range(num_eq):
            if i != leave and tab[i][enter] != 0:
                f = tab[i][enter]
                tab[i] = [tab[i][j] - f * tab[leave][j] for j in range(tot_v + 1)]
        f = obj[enter]
        if f != 0:
            for j in range(tot_v):
                obj[j] -= f * tab[leave][j]
            obj[-1] += f * tab[leave][-1]
        basis[leave] = enter
    if obj[-1] == 0:
        y = [Fraction(0)] * m
        for i, b in enumerate(basis):
            if b < m:
                y[b] = tab[i][-1]
        require(all(v >= 0 for v in y) and sum(y) == 1, "Farkas certificate nonneg/sum1 failed")
        for j in range(n):
            require(sum(y[i] * rows[i][j] for i in range(m)) == 0, "Farkas y^T A = 0 failed")
        return True, y
    return False, None


def exact_snf_diag(mat: list[list[int]]) -> list[int]:
    m, n = len(mat), len(mat[0])
    A = [row[:] for row in mat]
    limit = min(m, n)
    for k in range(limit):
        while True:
            best = None
            for i in range(k, m):
                for j in range(k, n):
                    v = abs(A[i][j])
                    if v > 0 and (best is None or v < best[0]):
                        best = (v, i, j)
            if best is None:
                break
            _, pi, pj = best
            A[k], A[pi] = A[pi], A[k]
            for row in A:
                row[k], row[pj] = row[pj], row[k]
            if A[k][k] < 0:
                A[k] = [-x for x in A[k]]
            piv = A[k][k]
            changed = False
            for i in range(k + 1, m):
                if A[i][k] != 0:
                    qv = A[i][k] // piv
                    for j in range(k, n):
                        A[i][j] -= qv * A[k][j]
                    if A[i][k] != 0:
                        changed = True
            if changed:
                continue
            for j in range(k + 1, n):
                if A[k][j] != 0:
                    qv = A[k][j] // piv
                    for i in range(k, m):
                        A[i][j] -= qv * A[i][k]
                    if A[k][j] != 0:
                        changed = True
            if changed:
                continue
            bad = None
            for i in range(k + 1, m):
                for j in range(k + 1, n):
                    if A[i][j] % piv != 0:
                        bad = i
                        break
                if bad is not None:
                    break
            if bad is not None:
                for j in range(k, n):
                    A[k][j] += A[bad][j]
                continue
            break
    nz = [abs(A[k][k]) for k in range(limit) if A[k][k] != 0]
    for i in range(len(nz) - 1):
        require(nz[i + 1] % nz[i] == 0, "SNF divisibility broken")
    return nz + [0] * (limit - len(nz))


def pow_q_int(q: int, e: int) -> Fraction:
    require(q > 1, "q must exceed 1")
    return Fraction(q ** e, 1) if e >= 0 else Fraction(1, q ** (-e))


def delta_trop_cycle(x: list[Fraction], y: list[Fraction], lam: Fraction) -> Fraction:
    return sum(max(Fraction(0), lam + xa) for xa in x) - sum(max(Fraction(0), lam + ya) for ya in y)


def ratio_mult_cycle(x: list[int], y: list[int], q: int, lam: int) -> Fraction:
    num = Fraction(1)
    den = Fraction(1)
    for xa in x:
        num *= (Fraction(1) + pow_q_int(q, lam + xa))
    for ya in y:
        den *= (Fraction(1) + pow_q_int(q, lam + ya))
    return num / den


def elem_sym(vals: list[int], deg: int) -> int:
    tot = 0
    for comb in itertools.combinations(vals, deg):
        prod = 1
        for v in comb:
            prod *= v
        tot += prod
    return tot


def row_normalize(B: list[list[Fraction]]) -> list[list[Fraction]]:
    N = len(B)
    return [[B[i][j] / sum(B[i]) for j in range(N)] for i in range(N)]


def kolm_ratio_tri(A: list[list[Fraction]], i: int, j: int, k: int) -> Fraction:
    return (A[i][j] * A[j][k] * A[k][i]) / (A[i][k] * A[k][j] * A[j][i])


def has_pref_cycle_tri(A: list[list[Fraction]], i: int, j: int, k: int) -> tuple[bool, bool]:
    cw = A[i][j] > A[i][k] and A[j][k] > A[j][i] and A[k][i] > A[k][j]
    ccw = A[i][k] > A[i][j] and A[k][j] > A[k][i] and A[j][i] > A[j][k]
    return cw, ccw


# ---------------------------------------------------------------------------
# Suite 1: Exact Tropicalization Functor & Finite-q Rational Sandwich
# ---------------------------------------------------------------------------

def suite1_tropicalization_functor() -> int:
    checks = 0
    # 1a. Finite-q exact sandwich 2^{-k} q^{Delta} < R_C(q) < 2^k q^{Delta} on k = 3, 4, 5
    test_cycles = [
        ([0, 1, -1], [0, 2, 4]),                 # k=3 zero-area chirality flip
        ([0, 2, -1], [1, 0, 3]),                 # k=3 positive-area witness
        ([0, 1, -1, 2], [0, 2, 4, 6]),           # k=4 double chirality flip
        ([0, 1, 3, -2, 0], [2, 0, -1, 4, 1]),    # k=5 general cycle
    ]
    for alpha_i, sigma_i in test_cycles:
        k = len(alpha_i)
        x_i = [sigma_i[a] + alpha_i[a] for a in range(k)]
        y_i = [sigma_i[a] + alpha_i[(a + 1) % k] for a in range(k)]
        require(sum(x_i) == sum(y_i), "cycle sum conservation failed")
        for lam in (-6, -3, -2, -1, 0, 2):
            dt = int(delta_trop_cycle([Fraction(v) for v in x_i], [Fraction(v) for v in y_i], Fraction(lam)))
            for q in (2, 4, 16):
                rc = ratio_mult_cycle(x_i, y_i, q, lam)
                q_dt = pow_q_int(q, dt)
                lo = Fraction(1, 2 ** k) * q_dt
                hi = Fraction(2 ** k, 1) * q_dt
                require(lo < rc < hi, f"sandwich fail k={k}, lam={lam}, q={q}")
                if dt > 0 and q >= 2 ** k:
                    require(rc > 1, "positive Delta_trop failed to force R_C(q) > 1")
                if dt < 0 and q >= 2 ** k:
                    require(rc < 1, "negative Delta_trop failed to force R_C(q) < 1")
                checks += 1

    # 1b. SimplexCurl kernelR/kernelS Case-3 exact tropicalization via log_2
    # r = (1/2, 1, 2) -> alpha = (-1, 0, 1); s = (2, 1/2, 1) -> sigma = (1, -1, 0)
    a_rs = [Fraction(-1), Fraction(0), Fraction(1)]
    s_rs = [Fraction(1), Fraction(-1), Fraction(0)]
    x_rs = [s_rs[a] + a_rs[a] for a in range(3)]
    y_rs = [s_rs[a] + a_rs[(a + 1) % 3] for a in range(3)]
    require(sorted(x_rs) == sorted(y_rs), "kernelR/S tropical multiset mismatch")
    for lam in range(-5, 6):
        require(delta_trop_cycle(x_rs, y_rs, Fraction(lam)) == 0, "kernelR/S nonzero tropical gap")
    checks += 1

    # 1c. SimplexCurl kernelP/kernelQ exact verification + Condorcet preference cycle
    kP = [[Fraction(4), Fraction(1), Fraction(2)],
          [Fraction(1), Fraction(1), Fraction(3)],
          [Fraction(2), Fraction(3), Fraction(1)]]
    kQ = [[Fraction(1), Fraction(3), Fraction(2)],
          [Fraction(3), Fraction(4), Fraction(1)],
          [Fraction(2), Fraction(1), Fraction(1)]]
    nP, nQ = row_normalize(kP), row_normalize(kQ)
    mixPQ = [[(nP[i][j] + nQ[i][j]) / 2 for j in range(3)] for i in range(3)]
    require(kolm_ratio_tri(mixPQ, 0, 1, 2) == Fraction(435, 299), "kernelP/Q ratio != 435/299")
    cw, _ = has_pref_cycle_tri(mixPQ, 0, 1, 2)
    require(cw, "kernelP/Q failed preference cycle")
    require(mixPQ[0][1] - mixPQ[0][2] == Fraction(1, 84), "nextPref[0] != 1/84")
    require(mixPQ[1][2] - mixPQ[1][0] == Fraction(3, 40), "nextPref[1] != 3/40")
    require(mixPQ[2][0] - mixPQ[2][1] == Fraction(1, 24), "nextPref[2] != 1/24")
    checks += 1

    # 1d. Integer tropical preference cycle lifts to multiplicative PreferenceCycle for ALL q >= 2
    # Take integer tropical kernels a1, a2 on K_3 whose max m(i,j) has margin >= 1 around (0,1,2):
    # M = [[0,-1,-2],[-2,0,-1],[-1,-2,0]] decomposed into S1, S2!
    M3 = [[0, -1, -2], [-2, 0, -1], [-1, -2, 0]]
    S1, S2, phi1, phi2 = tropical_two_kernel_decompose_int(M3)
    for q in (2, 3, 5, 16):
        # M_q(i, j) = q^{S1[i][j] - phi1[i]} + q^{S2[i][j] - phi2[i]}
        Mq = [
            [pow_q_int(q, S1[i][j] - phi1[i]) + pow_q_int(q, S2[i][j] - phi2[i]) for j in range(3)]
            for i in range(3)
        ]
        cw_q, _ = has_pref_cycle_tri(Mq, 0, 1, 2)
        require(cw_q, f"tropical pref cycle lift failed at q={q}")
        require(kolm_ratio_tri(Mq, 0, 1, 2) > 1, f"lifted Kolmogorov ratio <= 1 at q={q}")
        checks += 1

    print(f"SUITE1_TROPICALIZATION_FUNCTOR: PASS ({checks} checks; sandwich, kernelR/S, kernelP/Q 435/299, q>=2 pref lift)")
    return checks


# ---------------------------------------------------------------------------
# Suite 2: Universal k-Cycle Subspace Arrangement Theorem (k = 3, 4, 5)
# ---------------------------------------------------------------------------

def suite2_k_cycle_subspace_arrangement() -> int:
    checks = 0
    expected_strata = {3: (6, 4, 4, [1, 1, 1, 3]), 4: (24, 5, 10, [1, 1, 1, 1, 2, 2, 4, 4, 4, 4]), 5: (120, 6, 28, None)}
    for k, (exp_n, exp_dim, exp_orbits, exp_sizes) in expected_strata.items():
        subspaces: dict[tuple[tuple[Fraction, ...], ...], list[tuple[int, ...]]] = {}
        for pi in itertools.permutations(range(k)):
            rows = []
            for a in range(k):
                b = pi[a]
                row = [Fraction(0)] * (2 * k)
                row[a] += 1
                row[k + a] += 1
                row[(b + 1) % k] -= 1
                row[k + b] -= 1
                rows.append(row)
            basis, pivs = rref_q(rows, 2 * k)
            require(len(basis) == k - 1, f"k={k}, pi={pi}: codim != k - 1")
            require(2 * k - len(basis) == exp_dim, f"k={k}, pi={pi}: dim != k + 1")
            key = tuple(tuple(r) for r in basis)
            subspaces.setdefault(key, []).append(pi)
        require(len(subspaces) == exp_n, f"k={k}: distinct subspaces {len(subspaces)} != {exp_n}")

        # Verify pairwise incomparability (every single permutation stratum is maximal)
        if k <= 4:
            items = [(list(map(list, key)), [next(j for j, x in enumerate(r) if x != 0) for r in key]) for key in subspaces]
            for i in range(len(items)):
                for j in range(len(items)):
                    if i != j:
                        require(
                            not all(row_in_span(r, items[i][0], items[i][1]) for r in items[j][0]),
                            f"k={k}: stratum {j} unexpectedly contained in {i}",
                        )

        # Verify exact Z/kZ cyclic conjugation orbits
        def conj_cycle(pi: tuple[int, ...], shift: int) -> tuple[int, ...]:
            return tuple((pi[(a - shift) % k] + shift) % k for a in range(k))

        seen: set[tuple[int, ...]] = set()
        orbit_sizes: list[int] = []
        for pi in itertools.permutations(range(k)):
            if pi in seen:
                continue
            orb = {conj_cycle(pi, s) for s in range(k)}
            seen |= orb
            orbit_sizes.append(len(orb))
        orbit_sizes.sort()
        require(len(orbit_sizes) == exp_orbits, f"k={k}: cyclic orbits {len(orbit_sizes)} != {exp_orbits}")
        if exp_sizes is not None:
            require(orbit_sizes == exp_sizes, f"k={k}: orbit sizes {orbit_sizes} != {exp_sizes}")
        checks += 1

    print("SUITE2_K_CYCLE_ARRANGEMENT: PASS (k=3: 6 codim-2/4 orbits; k=4: 24 codim-3/10 orbits; k=5: 120 codim-4/28 orbits)")
    return checks


# ---------------------------------------------------------------------------
# Suite 3: Symplectic Area Integral, Compact Support, & Multi-Chirality Flips
# ---------------------------------------------------------------------------

def exact_pl_integral(x: list[Fraction], y: list[Fraction]) -> Fraction:
    lo = min(min(-xa for xa in x), min(-ya for ya in y)) - 1
    hi = max(max(-xa for xa in x), max(-ya for ya in y)) + 1
    knots = sorted(set([lo, hi] + [-xa for xa in x] + [-ya for ya in y]))
    total = Fraction(0)
    for i in range(len(knots) - 1):
        a, b = knots[i], knots[i + 1]
        total += (b - a) * (delta_trop_cycle(x, y, a) + delta_trop_cycle(x, y, b)) / 2
    return total


def suite3_symplectic_area_and_chirality_flips() -> int:
    checks = 0
    # 3a. Exact identity int Delta_trop(lam) d_lam == (1/2) sum(x^2 - y^2) == sum sigma_a (alpha_a - alpha_{a+1})
    samples = [
        ([Fraction(0), Fraction(1), Fraction(-1)], [Fraction(0), Fraction(2), Fraction(4)]),
        ([Fraction(1, 2), Fraction(-3, 2), Fraction(2)], [Fraction(1, 3), Fraction(5, 3), Fraction(-2)]),
        ([Fraction(0), Fraction(1), Fraction(-1), Fraction(2)], [Fraction(0), Fraction(2), Fraction(4), Fraction(6)]),
        ([Fraction(1), Fraction(4), Fraction(-2), Fraction(3), Fraction(0)],
         [Fraction(-1), Fraction(2), Fraction(5), Fraction(0), Fraction(3)]),
    ]
    for alpha, sigma in samples:
        k = len(alpha)
        x = [sigma[a] + alpha[a] for a in range(k)]
        y = [sigma[a] + alpha[(a + 1) % k] for a in range(k)]
        area_int = exact_pl_integral(x, y)
        area_sq = sum(x[a] * x[a] - y[a] * y[a] for a in range(k)) / 2
        area_symp = sum(sigma[a] * (alpha[a] - alpha[(a + 1) % k]) for a in range(k))
        require(area_int == area_sq == area_symp, f"symplectic area mismatch: {area_int}, {area_sq}, {area_symp}")
        checks += 1

    # 3b. k = 3 Zero-Area Chirality Flip & Compact-Support vs Zariski-Dense Separation
    a3 = [0, 1, -1]
    s3 = [0, 2, 4]
    x3 = [s3[a] + a3[a] for a in range(3)]            # [0, 3, 3]
    y3 = [s3[a] + a3[(a + 1) % 3] for a in range(3)]  # [1, 1, 4]
    x3f = [Fraction(v) for v in x3]
    y3f = [Fraction(v) for v in y3]
    require(exact_pl_integral(x3f, y3f) == 0, "k=3 witness must have zero symplectic area")
    expected_k3 = {
        -5: (0, Fraction(275, 289)),
        -4: (0, Fraction(17, 18)),
        -3: (-1, Fraction(24, 25)),
        -2: (0, Fraction(1, 1)),
        -1: (1, Fraction(25, 24)),
        0: (0, Fraction(18, 17)),
        1: (0, Fraction(289, 275)),
    }
    for lam, (exp_dt, exp_r2) in expected_k3.items():
        require(delta_trop_cycle(x3f, y3f, Fraction(lam)) == exp_dt, f"k=3 lam={lam} Delta_trop mismatch")
        require(ratio_mult_cycle(x3, y3, 2, lam) == exp_r2, f"k=3 lam={lam} R_C(2) mismatch")
        checks += 1

    # 3c. k = 4 Double Chirality Flip (+ -> - -> +), refuting 2-ratio sufficiency on 4-cycles!
    a4 = [0, 1, -1, 2]
    s4 = [0, 2, 4, 6]
    x4 = [s4[a] + a4[a] for a in range(4)]            # [0, 3, 3, 8]
    y4 = [s4[a] + a4[(a + 1) % 4] for a in range(4)]  # [1, 1, 6, 6]
    x4f = [Fraction(v) for v in x4]
    y4f = [Fraction(v) for v in y4]
    expected_k4_dt = {-8: 0, -7: 1, -6: 2, -5: 1, -4: 0, -3: -1, -2: 0, -1: 1, 0: 0}
    for lam, exp_dt in expected_k4_dt.items():
        require(delta_trop_cycle(x4f, y4f, Fraction(lam)) == exp_dt, f"k=4 lam={lam} Delta_trop mismatch")
    # Classical lift at q = 4 flips + -> - -> + (discriminant > 0)
    X4 = [4 ** v for v in x4]
    Y4 = [4 ** v for v in y4]
    c1 = elem_sym(X4, 1) - elem_sym(Y4, 1)
    c2 = elem_sym(X4, 2) - elem_sym(Y4, 2)
    c3 = elem_sym(X4, 3) - elem_sym(Y4, 3)
    require((c1, c2, c3) == (57465, -8384400, 142479360), "k=4 poly coeffs mismatch")
    require(c2 * c2 - 4 * c1 * c3 == 37547857670400 > 0, "k=4 disc mismatch")
    require(ratio_mult_cycle(x4, y4, 4, -7) > 1, "k=4 q=4 lam=-7 must be > 1")
    require(ratio_mult_cycle(x4, y4, 4, -3) < 1, "k=4 q=4 lam=-3 must be < 1")
    require(ratio_mult_cycle(x4, y4, 4, -1) > 1, "k=4 q=4 lam=-1 must be > 1")
    checks += 3

    print(f"SUITE3_SYMPLECTIC_AND_CHIRALITY: PASS ({checks} checks; area=oint sigma d_alpha; k=3 flip 24/25->1->25/24; k=4 double flip +->-->+)")
    return checks


# ---------------------------------------------------------------------------
# Suite 4: Universal Tropical 2-Kernel Representation & 2-Fiber Quotient-LP Unification
# ---------------------------------------------------------------------------

def tropical_two_kernel_decompose_int(M: list[list[int]]) -> tuple[list[list[int]], list[list[int]], list[int], list[int]]:
    N = len(M)
    for i in range(N):
        require(M[i][i] == 0, "diagonal must be 0")
        for j in range(N):
            require(M[i][j] <= 0, "entries must be <= 0")
    max_abs = max(abs(M[i][j]) for i in range(N) for j in range(N) if i != j)
    half_L = max_abs + 1  # so L = 2 * half_L > 2 * max_abs
    S1 = [[0] * N for _ in range(N)]
    S2 = [[0] * N for _ in range(N)]
    for i in range(N):
        S1[i][i] = i * half_L
        S2[i][i] = -i * half_L
        for j in range(i + 1, N):
            S1[i][j] = S1[j][i] = M[i][j] + i * half_L
            S2[i][j] = S2[j][i] = M[j][i] - j * half_L
    phi1 = [max(S1[i]) for i in range(N)]
    phi2 = [max(S2[i]) for i in range(N)]
    return S1, S2, phi1, phi2


def suite4_universal_tropical_and_quotient_unification() -> int:
    checks = 0
    # Test on K_3 Condorcet, K_4 4-triangle Condorcet, and K_5 regular tournament
    M3 = [[0, -1, -2], [-2, 0, -1], [-1, -2, 0]]
    M4 = [
        [0, -1, -2, -3],
        [-3, 0, -1, -2],
        [-2, -3, 0, -1],
        [-1, -2, -3, 0],
    ]
    M5 = [
        [0, -1, -2, -3, -4],
        [-4, 0, -1, -2, -3],
        [-3, -4, 0, -1, -2],
        [-2, -3, -4, 0, -1],
        [-1, -2, -3, -4, 0],
    ]
    for M in (M3, M4, M5):
        N = len(M)
        S1, S2, phi1, phi2 = tropical_two_kernel_decompose_int(M)
        for i in range(N):
            for j in range(N):
                require(S1[i][j] == S1[j][i] and S2[i][j] == S2[j][i], "S1/S2 not symmetric")
                val = max(S1[i][j] - phi1[i], S2[i][j] - phi2[i])
                require(val == M[i][j], f"tropical 2-kernel exact entry mismatch at ({i},{j})")
        checks += 1

    # Explicit 2-fiber Quotient-LP obstruction on 8 upstairs states -> K_4 downstairs:
    # Upstairs states: (i, r) for i in 0..3, r in {0, 1}, symmetric s_up, potential phi_up(i, r) = phi_r[i].
    S1, S2, phi1, phi2 = tropical_two_kernel_decompose_int(M4)
    neg_inf = -1000
    s_up = [[neg_inf] * 8 for _ in range(8)]
    phi_up = [0] * 8
    for i in range(4):
        phi_up[2 * i] = phi1[i]
        phi_up[2 * i + 1] = phi2[i]
        for j in range(4):
            s_up[2 * i][2 * j] = S1[i][j]
            s_up[2 * i + 1][2 * j + 1] = S2[i][j]
    a_up = [[s_up[u][v] - phi_up[u] for v in range(8)] for u in range(8)]
    # 1. Verify upstairs is 100% tropically reversible: a_up(u,v) - a_up(v,u) == phi_up(v) - phi_up(u) (exact coboundary!)
    for u in range(8):
        for v in range(8):
            require(s_up[u][v] == s_up[v][u], "upstairs s_up not symmetric")
            require(a_up[u][v] - a_up[v][u] == phi_up[v] - phi_up[u], "upstairs antisymmetric curl not exact coboundary")
    # 2. Naive fiber-max quotient reproduces M4 identically -> ALL 4 triangles have strict positive cycle +4!
    m_naive = [
        [max(a_up[2 * i + r1][2 * j + r2] for r1 in (0, 1) for r2 in (0, 1)) for j in range(4)]
        for i in range(4)
    ]
    require(m_naive == M4, "naive 2-fiber max quotient != M4")
    for i, j, k in itertools.combinations(range(4), 3):
        cyc = (m_naive[i][j] - m_naive[j][i]) + (m_naive[j][k] - m_naive[k][j]) + (m_naive[k][i] - m_naive[i][k])
        require(cyc == 4, f"naive quotient triangle ({i},{j},{k}) cycle != +4")
    # 3. Gauge-adjusted fiber-max quotient (adding phi_up(u) - phi_up(v) upstairs!) yields exact symmetric s_bar -> 0 cycles!
    m_gauge = [
        [max(a_up[2 * i + r1][2 * j + r2] + phi_up[2 * i + r1] for r1 in (0, 1) for r2 in (0, 1)) for j in range(4)]
        for i in range(4)
    ]
    for i in range(4):
        for j in range(4):
            require(m_gauge[i][j] == m_gauge[j][i], "gauge-adjusted fiber-max not symmetric")
    checks += 3

    print(f"SUITE4_TROPICAL_UNIVERSALITY_AND_QUOTIENT: PASS ({checks} checks; exact K3/K4/K5 decomp + 8->4 2-fiber quotient LP unification)")
    return checks


# ---------------------------------------------------------------------------
# Suite 5: Sharp m = 1 -> 2 Condorcet Universality Phase Transition
# ---------------------------------------------------------------------------

def suite5_condorcet_m1_to_m2_transition() -> int:
    checks = 0
    edges = list(itertools.combinations(range(4), 2))
    eidx = {e: idx for idx, e in enumerate(edges)}

    def eid(u: int, v: int) -> int:
        return eidx[(u, v) if u < v else (v, u)]

    other = [[v for v in range(4) if v != i] for i in range(4)]
    all_orders = [list(itertools.permutations(other[i])) for i in range(4)]

    def count_tri_cycles(prof: tuple[tuple[int, ...], ...]) -> int:
        def pref(v: int, a: int, b: int) -> bool:
            return prof[v].index(a) < prof[v].index(b)
        cnt = 0
        for i, j, k in itertools.combinations(range(4), 3):
            if (pref(i, j, k) and pref(j, k, i) and pref(k, i, j)) or (pref(i, k, j) and pref(k, j, i) and pref(j, i, k)):
                cnt += 1
        return cnt

    def prof_rows(prof: tuple[tuple[int, ...], ...], coords: list[list[int]]) -> list[list[Fraction]]:
        m = len(coords)
        rows = []
        for v in range(4):
            best, mid, worst = prof[v]
            for hi, lo in ((best, mid), (mid, worst)):
                row = [Fraction(0)] * (6 * m)
                eh, el = eid(v, hi), eid(v, lo)
                for r in range(m):
                    row[6 * r + eh] += coords[r][v]
                    row[6 * r + el] -= coords[r][v]
                rows.append(row)
        return rows

    # Exhaustive check of ALL 1,296 K_4 strict preference profiles for m = 1 vs m = 2!
    hist_m1: dict[int, int] = {}
    hist_m2: dict[int, int] = {}
    for prof in itertools.product(*all_orders):
        c = count_tri_cycles(prof)
        inf1, _ = dual_farkas_infeasible(prof_rows(prof, [[1, 1, 1, 1]]))
        if not inf1:
            hist_m1[c] = hist_m1.get(c, 0) + 1
        inf2, _ = dual_farkas_infeasible(prof_rows(prof, [[1, 1, 1, 1], [1, 2, 3, 4]]))
        if not inf2:
            hist_m2[c] = hist_m2.get(c, 0) + 1

    require(hist_m1 == {0: 426}, f"m=1 K4 hist mismatch: {hist_m1}")
    require(hist_m2 == {0: 450, 1: 480, 2: 288, 3: 72, 4: 6}, f"m=2 K4 hist mismatch: {hist_m2}")
    require(sum(hist_m2.values()) == 1296, "m=2 must realize all 1,296 K4 profiles")
    checks += 2

    # Explicit constructive small-integer Vandermonde 2-kernel realization of 4/4 K_4 Condorcet triangles
    M4 = [
        [0, -1, -2, -3],
        [-3, 0, -1, -2],
        [-2, -3, 0, -1],
        [-1, -2, -3, 0],
    ]
    t = [Fraction(1), Fraction(2), Fraction(3), Fraction(4)]
    B = [[Fraction(0)] * 4 for _ in range(4)]
    C = [[Fraction(0)] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(i + 1, 4):
            C[i][j] = C[j][i] = (M4[j][i] - M4[i][j]) / (t[j] - t[i]) + Fraction(10)
            B[i][j] = B[j][i] = (t[j] * M4[i][j] - t[i] * M4[j][i]) / (t[j] - t[i]) + Fraction(10)
    R_row = Fraction(60)
    for i in range(4):
        B[i][i] = t[i] * R_row - sum(B[i][j] for j in range(4) if j != i)
        C[i][i] = R_row - sum(C[i][j] for j in range(4) if j != i)
        require(all(B[i][j] > 0 and C[i][j] > 0 for j in range(4)), "B/C positivity failed")
    for i in range(4):
        for j in range(4):
            require(B[i][j] == B[j][i] and C[i][j] == C[j][i], "B/C symmetry failed")
    A1, A2 = row_normalize(B), row_normalize(C)
    Mix4 = [[(A1[i][j] + A2[i][j]) / 2 for j in range(4)] for i in range(4)]
    for i, j, k in itertools.combinations(range(4), 3):
        cw, _ = has_pref_cycle_tri(Mix4, i, j, k)
        require(cw, f"Vandermonde 2-kernel failed K4 triangle ({i},{j},{k})")
    checks += 1

    # Also verify finite-q = 16 tropicalization lift gives 4/4 simultaneous K_4 PreferenceCycles
    S1, S2, _, _ = tropical_two_kernel_decompose_int(M4)
    m1 = min(S1[i][j] for i in range(4) for j in range(4))
    m2 = min(S2[i][j] for i in range(4) for j in range(4))
    B1q = [[Fraction(16 ** (S1[i][j] - m1), 1) for j in range(4)] for i in range(4)]
    B2q = [[Fraction(16 ** (S2[i][j] - m2), 1) for j in range(4)] for i in range(4)]
    A1q, A2q = row_normalize(B1q), row_normalize(B2q)
    Mix4q = [[(A1q[i][j] + A2q[i][j]) / 2 for j in range(4)] for i in range(4)]
    for i, j, k in itertools.combinations(range(4), 3):
        cw, _ = has_pref_cycle_tri(Mix4q, i, j, k)
        require(cw, f"q=16 tropical lift failed K4 triangle ({i},{j},{k})")
    checks += 1

    # Constructive 5-cycle preference cycle from m = 2 positive symmetric row-normalized kernels
    M5 = [[0, -1, -2, -3, -4], [-4, 0, -1, -2, -3], [-3, -4, 0, -1, -2], [-2, -3, -4, 0, -1], [-1, -2, -3, -4, 0]]
    t5 = [Fraction(i + 1) for i in range(5)]
    B5 = [[Fraction(0)] * 5 for _ in range(5)]
    C5 = [[Fraction(0)] * 5 for _ in range(5)]
    for i in range(5):
        for j in range(i + 1, 5):
            C5[i][j] = C5[j][i] = (M5[j][i] - M5[i][j]) / (t5[j] - t5[i]) + Fraction(20)
            B5[i][j] = B5[j][i] = (t5[j] * M5[i][j] - t5[i] * M5[j][i]) / (t5[j] - t5[i]) + Fraction(20)
    R5 = Fraction(200)
    for i in range(5):
        B5[i][i] = t5[i] * R5 - sum(B5[i][j] for j in range(5) if j != i)
        C5[i][i] = R5 - sum(C5[i][j] for j in range(5) if j != i)
        require(B5[i][i] > 0 and C5[i][i] > 0, "K5 diag nonpositive")
    M5_mix = [[(row_normalize(B5)[i][j] + row_normalize(C5)[i][j]) / 2 for j in range(5)] for i in range(5)]
    for i in range(5):
        require(M5_mix[i][(i + 1) % 5] > M5_mix[i][(i - 1) % 5], f"K5 5-cycle pref failed at {i}")
    checks += 1

    print(f"SUITE5_CONDORCET_UNIVERSALITY: PASS ({checks} checks; K4 m=1: 426/1296 [0 cyc] -> m=2: 1296/1296 [100%, 4/4 tri]; K5 5-cycle exact)")
    return checks


# ---------------------------------------------------------------------------
# Suite 6: Exact Bridges (HSA, definition Layer 4 listEnvelope, Bayt Planar Al-Tusi)
# ---------------------------------------------------------------------------

def suite6_exact_bridges() -> int:
    checks = 0
    # 6a. HSA pre-norm fusion (Case 1 shared gauge -> ratio = 1) vs post-norm mixing (435/299)
    kP = [[Fraction(4), Fraction(1), Fraction(2)],
          [Fraction(1), Fraction(1), Fraction(3)],
          [Fraction(2), Fraction(3), Fraction(1)]]
    kQ = [[Fraction(1), Fraction(3), Fraction(2)],
          [Fraction(3), Fraction(4), Fraction(1)],
          [Fraction(2), Fraction(1), Fraction(1)]]
    pre_fused = row_normalize([[(kP[i][j] + kQ[i][j]) / 2 for j in range(3)] for i in range(3)])
    require(kolm_ratio_tri(pre_fused, 0, 1, 2) == Fraction(1, 1), "HSA pre-norm fusion not reversible")
    checks += 1

    # 6b. definition Layer 4 AdelicSlope.listEnvelope on M3 (exact (Q, min, +) Bellman envelope!)
    # M3 points: bot, l0, l1, l2, top; val = (0, 1/2, 1/2, 1/2, 1); dist(x, y) = val(x v y) - val(x ^ y)
    pts = ("bot", "l0", "l1", "l2", "top")
    val = {"bot": Fraction(0), "l0": Fraction(1, 2), "l1": Fraction(1, 2), "l2": Fraction(1, 2), "top": Fraction(1)}

    def join_m3(x: str, y: str) -> str:
        if x == y: return x
        if x == "bot": return y
        if y == "bot": return x
        return "top"

    def meet_m3(x: str, y: str) -> str:
        if x == y: return x
        if x == "top": return y
        if y == "top": return x
        return "bot"

    def dist_m3(x: str, y: str) -> Fraction:
        return val[join_m3(x, y)] - val[meet_m3(x, y)]

    # Exact M3 witnesses & non-modular 1-Lipschitz T from definition/Witnesses.lean:
    w_list = [("bot", Fraction(1)), ("l0", Fraction(5, 4)), ("l1", Fraction(5, 4)), ("top", Fraction(1))]
    T_m3 = {"bot": Fraction(0), "l0": Fraction(1, 2), "l1": Fraction(1, 2), "l2": Fraction(0), "top": Fraction(1, 2)}
    H_env = {x: min(c + dist_m3(x, y) for y, c in w_list) for x in pts}
    H_high = {x: min(c + 5 * dist_m3(x, y) for y, c in w_list) for x in pts}
    require(H_env == {"bot": Fraction(1), "l0": Fraction(5, 4), "l1": Fraction(5, 4), "l2": Fraction(3, 2), "top": Fraction(1)},
            f"M3 listEnvelope mismatch: {H_env}")
    require(H_high["l2"] == Fraction(7, 2) and H_env["l2"] < H_high["l2"], "M3 strict separation on l2 failed")
    # 1-Lipschitz (exact (Q, min, +) zero-cycle potential!) + tight submodularity 5/2 == 5/2 on (l0, l1):
    for x in pts:
        for y in pts:
            require(H_env[x] - H_env[y] <= dist_m3(x, y), "listEnvelope violated 1-Lipschitz")
    submod_gap = T_m3["l0"] + T_m3["l1"] - T_m3["top"] - T_m3["bot"]
    require(submod_gap == Fraction(1, 2), "M3 submodularGap != 1/2")
    require(H_env["bot"] + H_env["top"] + submod_gap == H_high["l0"] + H_high["l1"] == Fraction(5, 2),
            "M3 tight submodularity 5/2 == 5/2 failed")
    checks += 1

    # 6c. Bayt al-Hikma Planar Al-Tusi counter-rotating curl annihilation == SimplexCurl symmetrization
    a, b = Fraction(3, 5), Fraction(4, 5)
    M_rot = [[a, -b], [b, a]]
    M_opp = [[a, b], [-b, a]]
    M_avg = [[(M_rot[i][j] + M_opp[i][j]) / 2 for j in range(2)] for i in range(2)]
    require(M_avg == [[a, Fraction(0)], [Fraction(0), a]], "planar Al-Tusi curl annihilation failed")
    checks += 1

    print(f"SUITE6_EXACT_BRIDGES: PASS ({checks} checks; HSA pre-norm=1, definition M3 listEnvelope 1-Lip, Bayt planar Al-Tusi)")
    return checks


# ---------------------------------------------------------------------------
# Suite 7: Honest Law-5 Separation Wall Witnesses (Zero Smuggling!)
# ---------------------------------------------------------------------------

def suite7_law5_separation_walls() -> int:
    checks = 0
    # Wall 1: ramanujan#8 LOP3 F_2 linear duality (ZERO mixing obstruction under F_2 XOR!) vs Boolean OR
    # 3-input Boolean table = 8-bit int in 0..255; cubic ANF coeff == popcount(t) % 2
    even_tables = [t for t in range(256) if bin(t).count("1") % 2 == 0]
    require(len(even_tables) == 128, "expected 128 even 3-input Boolean tables")
    for t1 in even_tables:
        for t2 in even_tables:
            require(bin(t1 ^ t2).count("1") % 2 == 0, "F_2 XOR broke evenness!")
    # Contrast: Boolean OR (B = ({0,1}, max, min)) of even quadratic (x0 & x1) and even affine (x2) is ODD (weight 5)!
    t_quad = sum((1 << x) for x in range(8) if ((x & 1) and ((x >> 1) & 1)))
    t_aff = sum((1 << x) for x in range(8) if ((x >> 2) & 1))
    require(bin(t_quad).count("1") == 2 and bin(t_aff).count("1") == 4, "even weights failed")
    t_or = t_quad | t_aff
    require(bin(t_or).count("1") == 5 and bin(t_or).count("1") % 2 == 1, "Boolean OR cubic emergence failed")
    checks += 2

    # Wall 2: definition Layer 3 signed-ring cancellation (v_2 carry jump & Z[C_8] Rim-Milnor SNF top factor 8)
    def v2(n: int) -> int:
        e = 0
        while n % 2 == 0:
            n //= 2
            e += 1
        return e
    require(v2(1 + 7) == 3 and min(v2(1), v2(7)) == 0 and v2(1 + 7) > min(v2(1), v2(7)), "v2 ultrametric jump failed")
    T8 = [[1 if i == (j + 1) % 8 else 0 for j in range(8)] for i in range(8)]
    D8 = [[T8[i][j] - (1 if i == j else 0) for j in range(8)] for i in range(8)]
    D8_sq = [[sum(D8[i][k] * D8[k][j] for k in range(8)) for j in range(8)] for i in range(8)]
    snf8 = exact_snf_diag(D8_sq)
    require(snf8 == [1, 1, 1, 1, 1, 1, 8, 0], f"Z[C_8] (T-I)^2 SNF mismatch: {snf8}")
    checks += 2

    # Wall 3: Bayt al-Hikma Spherical S^2 Al-Tusi Hippopede (SO(3) non-abelian commutator 288/3125 > 0)
    ca, sa = Fraction(4, 5), Fraction(3, 5)
    ct, st = Fraction(3, 5), Fraction(4, 5)
    c2t, s2t = ct * ct - st * st, 2 * st * ct

    def mm3(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
        return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

    def mv3(A: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
        return [sum(A[i][k] * v[k] for k in range(3)) for i in range(3)]

    def rz(c: Fraction, s: Fraction) -> list[list[Fraction]]:
        return [[c, -s, Fraction(0)], [s, c, Fraction(0)], [Fraction(0), Fraction(0), Fraction(1)]]

    def ry(c: Fraction, s: Fraction) -> list[list[Fraction]]:
        return [[c, Fraction(0), s], [Fraction(0), Fraction(1), Fraction(0)], [-s, Fraction(0), c]]

    p = mv3(mm3(mm3(rz(ct, st), ry(ca, -sa)), mm3(rz(c2t, -s2t), ry(ca, sa))), [Fraction(0), Fraction(0), Fraction(1)])
    require(p == [Fraction(288, 3125), Fraction(-2616, 3125), Fraction(337, 625)], f"Spherical Tusi mismatch: {p}")
    require(p[0] * p[0] + p[1] * p[1] + p[2] * p[2] == 1, "Spherical Tusi norm != 1")
    require(p[0] == 2 * sa * (1 - ca) * st * st * ct > 0, "Spherical Tusi closed form mismatch")
    checks += 1

    # Wall 4: SOCA Woodbury-Schur PSD resolvent AM-GM drift ceiling <= alpha / 4 (tight at sigma = alpha)
    alpha = Fraction(3, 7)
    for sigma in (Fraction(1, 10), Fraction(3, 7), Fraction(2, 1), Fraction(100, 1)):
        drift = sigma * (alpha / (sigma + alpha)) ** 2
        require(drift <= alpha / 4, "SOCA AM-GM ceiling violated")
        if sigma == alpha:
            require(drift == alpha / 4, "SOCA AM-GM tightness failed")
    checks += 1

    print(f"SUITE7_LAW5_SEPARATION_WALLS: PASS ({checks} checks; LOP3 F2 16384/16384 vs OR; def v2/C8 SNF=8; Bayt S2 288/3125; SOCA AM-GM)")
    return checks


# ---------------------------------------------------------------------------
# Suite 8: Planted-Fault Negative Controls (5/5 Must Be Caught!)
# ---------------------------------------------------------------------------

def suite8_planted_faults() -> int:
    caught = 0
    # Fault 1: False compatibility claim on k=3 non-compatible witness
    try:
        x3 = [Fraction(0), Fraction(3), Fraction(3)]
        y3 = [Fraction(1), Fraction(1), Fraction(4)]
        require(delta_trop_cycle(x3, y3, Fraction(-1)) == 0, "planted fault 1")
    except RuntimeError:
        caught += 1

    # Fault 2: Broken tropical decomposition threshold L = 2 (too small for M4 max_abs = 3)
    try:
        M4 = [[0, -1, -2, -3], [-3, 0, -1, -2], [-2, -3, 0, -1], [-1, -2, -3, 0]]
        half_L = 1  # TOO SMALL!
        S1 = [[(i * half_L if i == j else (M4[i][j] + i * half_L if i < j else M4[j][i] + j * half_L)) for j in range(4)] for i in range(4)]
        S2 = [[(-i * half_L if i == j else (M4[j][i] - j * half_L if i < j else M4[i][j] - i * half_L)) for j in range(4)] for i in range(4)]
        phi1 = [max(S1[i]) for i in range(4)]
        phi2 = [max(S2[i]) for i in range(4)]
        ok = all(max(S1[i][j] - phi1[i], S2[i][j] - phi2[i]) == M4[i][j] for i in range(4) for j in range(4))
        require(ok, "planted fault 2")
    except RuntimeError:
        caught += 1

    # Fault 3: False m = 1 realizability of a K_3 Condorcet preference cycle
    try:
        # 0:(1>2), 1:(2>0), 2:(0>1) -> edges (0,1)=0, (0,2)=1, (1,2)=2
        rows = [
            [Fraction(1), Fraction(-1), Fraction(0)],
            [Fraction(-1), Fraction(0), Fraction(1)],
            [Fraction(0), Fraction(1), Fraction(-1)],
        ]
        infeas, _ = dual_farkas_infeasible(rows)
        require(not infeas, "planted fault 3")
    except RuntimeError:
        caught += 1

    # Fault 4: Wrong sandwich exponent (dropping factor 2^k)
    try:
        rc = ratio_mult_cycle([0, 3, 3], [1, 1, 4], 2, -1)  # 25/24 < 2^1 = 2!
        require(rc >= Fraction(2, 1), "planted fault 4")
    except RuntimeError:
        caught += 1

    # Fault 5: False even-lift claim on 3-input AND gate (table 0x80, weight 1)
    try:
        require(bin(0x80).count("1") % 2 == 0, "planted fault 5")
    except RuntimeError:
        caught += 1

    require(caught == 5, f"expected 5/5 planted faults caught, got {caught}")
    print("SUITE8_PLANTED_FAULTS: PASS (5/5 planted faults caught)")
    return caught


def main() -> None:
    total = 0
    total += suite1_tropicalization_functor()
    total += suite2_k_cycle_subspace_arrangement()
    total += suite3_symplectic_area_and_chirality_flips()
    total += suite4_universal_tropical_and_quotient_unification()
    total += suite5_condorcet_m1_to_m2_transition()
    total += suite6_exact_bridges()
    total += suite7_law5_separation_walls()
    total += suite8_planted_faults()
    print(f"GRAND_BRAID_ALL_CHECKS_PASSED: TOTAL_CHECKS={total} PLANTED_FAULTS_CAUGHT=5/5")


if __name__ == "__main__":
    main()
