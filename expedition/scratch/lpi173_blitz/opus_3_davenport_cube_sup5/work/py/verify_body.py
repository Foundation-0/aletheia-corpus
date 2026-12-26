

# ---------------------------------------------------------------- 1. chiral tetrahedra
def section_chiral():
    boxes = [(a, b, c) for a in range(2, 7) for b in range(a, 7) for c in range(b, 8)]
    n_att = 0
    for (m1, m2, m3) in boxes:
        C = ceiling3(m1, m2, m3)
        dp = chiral_d(m1, m2, m3)
        dmn = chiral_d(m1, m3, m2)
        check(sum(dp) == C and sum(dmn) == C, "chiral weights do not sum to the ceiling")
        A, B = 4 * m2 * m3 - 2 * m3 + 1, 4 * m3 * m1 - 2 * m1 + 1
        A2, B2 = 4 * m2 * m3 - 2 * m2 + 1, 4 * m1 * m2 - 2 * m1 + 1
        check((gcd_list(dp) == 1) == (gcd(A, B) == 1), "plus primitivity criterion fails")
        check((gcd_list(dmn) == 1) == (gcd(A2, B2) == 1), "minus primitivity criterion fails")
        if attains(m1, m2, m3):
            n_att += 1
        for (lab, _s, t) in chiral_tuples(m1, m2, m3):
            check(all(in_box(v, (m1, m2, m3)) for v in t), "chiral vector outside box")
            check(len(set(t)) == 4, "chiral vectors not distinct")
            cof = cofactors(t)
            for k in range(3):
                check(sum(cof[i] * t[i][k] for i in range(4)) == 0, "Cramer relation fails")
            sg = 1 if cof[0] > 0 else -1
            pos = tuple(sg * c for c in cof)
            check(all(c > 0 for c in pos), "chiral cofactors not of one sign")
            want = dp if lab == '+' else (dmn[0], dmn[1], dmn[3], dmn[2])
            check(pos == want, "chiral cofactors differ from closed form")
    print("[1] chiral tetrahedra: %d boxes x 16 tuples, cofactors = closed forms, "
          "sum = C3, primitivity <-> gcd criterion; attaining boxes: %d" % (len(boxes), n_att))


# ---------------------------------------------------------------- 2. Diophantine exclusion
def dio_solutions(m1, m2, m3, R):
    sols = 0
    for al in range(-R, R + 1):
        for be in range(-R, R + 1):
            x = 2 * (m1 * (al + be - 1)) - al
            if not (-m1 <= x <= m1):
                continue
            for ga in range(-R, R + 1):
                y = 2 * (m2 * (be + ga - 1)) - be
                z = 2 * (m3 * (ga + al - 1)) - ga
                if -m2 <= y <= m2 and -m3 <= z <= m3:
                    sols += 1
    return sols


def section_dio():
    cnt = 0
    for m1 in range(2, 6):
        for m2 in range(2, 6):
            for m3 in range(2, 6):
                check(dio_solutions(m1, m2, m3, 12) == 0, "Diophantine exclusion fails")
                cnt += 1
    for m in range(2, 40):
        for P in range(-30, 31):
            X = m * P
            ok = ((P == 0 and X == 0) or (P >= 1 and m + 2 * P - 2 <= X)
                  or (P <= -1 and X <= -m + 2 * P + 2))
            check(ok, "coordinate bound lemma fails")
    print("[2] Diophantine exclusion: no solution in %d boxes (|alpha|,|beta|,|gamma| <= 12); "
          "coordinate lemma on 38 x 61 grid" % cnt)


# ---------------------------------------------------------------- 3. support-five gap
def gap_config(t, w):
    """Full-support minimal zero-sums on the five vectors t + (w,), grouped by w-level.

    Returns the list of (sum, multiplicity vector) of all full-support atoms with positive
    w-multiplicity.  The kernel is Z y + Z r with r the circuit on t (w-coordinate 0)."""
    vs = list(t) + [w]
    basis = kernel_basis(vs)
    check(len(basis) == 2, "kernel rank is not two")
    b1, b2 = basis
    p1, p2 = b1[4], b2[4]
    g, u, v = egcd(p1, p2)
    check(g > 0, "w-level ideal is zero")
    y = [u * b1[i] + v * b2[i] for i in range(5)]
    r = [(p2 // g) * b1[i] - (p1 // g) * b2[i] for i in range(5)]
    check(y[4] == g and r[4] == 0, "kernel normalisation fails")
    if r[0] < 0:
        r = [-x for x in r]
    check(all(r[i] > 0 for i in range(4)), "tetrahedron circuit not positive")
    # extreme ray: kappa = max_i (-y_i / r_i) = p/q in lowest terms
    best_num, best_den = -y[0], r[0]
    for i in range(1, 4):
        if (-y[i]) * best_den > best_num * r[i]:
            best_num, best_den = -y[i], r[i]
    gg = gcd(best_num, best_den)
    q = best_den // gg
    cands = []
    for lev in range(1, q + 1):
        k = max(ceil_div(-lev * y[i], r[i]) for i in range(4))
        a = [lev * y[i] + k * r[i] for i in range(5)]
        cands.append(a)
    atoms = []
    for idx, a in enumerate(cands):
        if not all(x > 0 for x in a):
            continue
        if any(leq(cands[s], a) for s in range(idx)):
            continue
        atoms.append((sum(a), a))
    return atoms


def section_gap():
    boxes = [(2, 2, 3), (2, 3, 3), (2, 2, 5)]
    total_cfg = 0
    for (m1, m2, m3) in boxes:
        check(attains(m1, m2, m3), "test box does not attain the ceiling")
        C = ceiling3(m1, m2, m3)
        pts = [(x, y, z) for x in range(-m1, m1 + 1) for y in range(-m2, m2 + 1)
               for z in range(-m3, m3 + 1)]
        best = 0
        best_w = None
        for (lab, _s, t) in chiral_tuples(m1, m2, m3):
            prim = gcd_list(cofactors(t)) == 1
            for w in pts:
                if w in t:
                    continue
                total_cfg += 1
                for (sm, a) in gap_config(t, w):
                    check(sm <= C - 2, "support-five atom exceeds C3 - 2")
                    if sm > best:
                        best, best_w = sm, (lab, t, w)
            if prim and lab == '+':
                vC, vX, vY, vZ = t
                w3 = tuple(vX[k] + vY[k] + vZ[k] for k in range(3))
                check(in_box(w3, (m1, m2, m3)), "triple sum not in box")
                sums = [sm for (sm, _a) in gap_config(t, w3)]
                check(max(sums) == C - 2, "triple-sum witness does not reach C3 - 2")
        check(best == C - 2, "maximum support-five length on tetrahedron+w is not C3 - 2")
        print("[3] box %s: C3 = %d, max full-support atom on (chiral tetrahedron + w) = %d = C3 - 2"
              % ((m1, m2, m3), C, best))
    print("[3] support-five gap: %d (tetrahedron, w) configurations, no atom of length >= C3 - 1"
          % total_cfg)


# ---------------------------------------------------------------- 5. cube law
def family_all(m):
    vs = ((-m, m - 1, -(m - 1)), (-(m - 1), -m, m), (m, -(m - 1), -m), (m, m, m))
    co = (m * (4 * m * m - 2 * m + 1), m * (2 * m - 1) ** 2,
          2 * m * (2 * m * m - 2 * m + 1), (2 * m - 1) * (2 * m * m - 2 * m + 1))
    bez = (12 * m * m - 14 * m + 6, 0, 0, -12 * m * m + 2 * m - 1)
    return vs, co, bez


def family_odd(m):
    k = (m - 1) // 2
    q = 4 * m * m - 8 * m + 5
    vs = ((-m, -(m - 2), -m), (-(m - 1), m, m), (m, -m, m - 1), (m, m, -m))
    co = (m * (4 * m * m - 2 * m + 1), 2 * m * (2 * m * m - 2 * m + 1),
          2 * m * (2 * m * m - m + 1), 4 * m ** 3 - 8 * m * m + 5 * m - 2)
    bez = (k * q - 1, 0, 1 - k * q, k)
    return vs, co, bez


def certify_circuit(vs, co, bez, box):
    check(all(in_box(v, box) for v in vs), "family vector outside box")
    check(len(set(vs)) == 4, "family vectors not distinct")
    check(all(c > 0 for c in co), "family coefficient not positive")
    check(cofactors(vs) == co, "family cofactors differ from coefficients")
    for k in range(3):
        check(sum(co[i] * vs[i][k] for i in range(4)) == 0, "family not zero-sum")
    check(sum(b * c for b, c in zip(bez, co)) == 1, "Bezout identity fails")


CUBE_TABLE = [(2, 79), (3, 316), (4, 799), (5, 1648), (6, 2927), (7, 4772), (8, 7231),
              (9, 10456), (10, 14479), (11, 19468), (12, 25439)]


def cube_formula(m):
    C = ceiling3(m, m, m)
    return C - (2 * m - 1) ** 2 if m % 2 == 1 else C - 2 * m * (2 * m - 1)


def exhaustive_cube_2():
    m = 2
    pts = [(x, y, z) for x in range(-m, m + 1) for y in range(-m, m + 1)
           for z in range(-m, m + 1) if (x, y, z) != (0, 0, 0)]
    reps = [(0, 0, 1), (0, 0, 2), (0, 1, 1), (0, 1, 2), (0, 2, 2),
            (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]
    best = 0
    for v1 in reps:
        rest = [p for p in pts if p != v1]
        n = len(rest)
        for i in range(n):
            v2 = rest[i]
            c12 = (v1[1] * v2[2] - v1[2] * v2[1], v1[2] * v2[0] - v1[0] * v2[2],
                   v1[0] * v2[1] - v1[1] * v2[0])
            for j in range(i + 1, n):
                v3 = rest[j]
                d123 = c12[0] * v3[0] + c12[1] * v3[1] + c12[2] * v3[2]
                if d123 == 0:
                    continue
                c4 = -d123
                c23 = (v2[1] * v3[2] - v2[2] * v3[1], v2[2] * v3[0] - v2[0] * v3[2],
                       v2[0] * v3[1] - v2[1] * v3[0])
                c13 = (v1[1] * v3[2] - v1[2] * v3[1], v1[2] * v3[0] - v1[0] * v3[2],
                       v1[0] * v3[1] - v1[1] * v3[0])
                for kk in range(j + 1, n):
                    v4 = rest[kk]
                    c1 = c23[0] * v4[0] + c23[1] * v4[1] + c23[2] * v4[2]
                    c2 = -(c13[0] * v4[0] + c13[1] * v4[1] + c13[2] * v4[2])
                    c3 = c12[0] * v4[0] + c12[1] * v4[1] + c12[2] * v4[2]
                    if c4 > 0:
                        if c1 <= 0 or c2 <= 0 or c3 <= 0:
                            continue
                    elif c1 >= 0 or c2 >= 0 or c3 >= 0:
                        continue
                    s = abs(c1) + abs(c2) + abs(c3) + abs(c4)
                    if s <= best:
                        continue
                    L = s // gcd(gcd(c1, c2), gcd(c3, c4))
                    if L > best:
                        best = L
    return best


def section_cube():
    for m in range(2, 41):
        C = ceiling3(m, m, m)
        check(C == 16 * m ** 3 - 12 * m * m + 6 * m - 1, "cube ceiling closed form")
        check(not attains(m, m, m), "cube unexpectedly attains the ceiling")
        vs, co, bez = family_all(m)
        certify_circuit(vs, co, bez, (m, m, m))
        check(sum(co) == C - 2 * m * (2 * m - 1), "universal family length")
        check(sum(co) == 16 * m ** 3 - 16 * m * m + 8 * m - 1, "universal family closed form")
        if m % 2 == 1:
            vs, co, bez = family_odd(m)
            certify_circuit(vs, co, bez, (m, m, m))
            check(sum(co) == C - (2 * m - 1) ** 2, "odd family length")
            check(sum(co) == 16 * m ** 3 - 16 * m * m + 10 * m - 2, "odd family closed form")
    print("[5] cube families certified for m = 2..40 (cofactors = coefficients, Bezout = 1)")
    for (m, D) in CUBE_TABLE:
        check(D == cube_formula(m), "recorded cube maximum differs from formula")
        check(D <= ceiling3(m, m, m) - 2, "recorded maximum above proved upper bound")
    print("[5] recorded cube maxima m = 2..12 agree with C3 - (2m-1)^2 (odd) / C3 - 2m(2m-1) (even)")
    b2 = exhaustive_cube_2()
    check(b2 == 79, "exhaustive [-2,2]^3 rank-3 support-four maximum is not 79")
    print("[5] exhaustive rank-3 four-point search on [-2,2]^3: maximum = %d" % b2)
