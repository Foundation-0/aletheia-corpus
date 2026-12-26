

# ---------------------------------------------------------------- 6. two-dimensional support five
def delta2(m, n):
    best = None
    for i in range(1, 2 * m):
        for j in range(1, 2 * n):
            if gcd(i, m) == 1 and gcd(j, n) == 1 and gcd(2 * m - i, 2 * n - j) == 1:
                if best is None or i * j < best:
                    best = i * j
    return best


def d3_formula(m, n):
    return 4 * m * n - delta2(m, n)


def d3_brute(m, n):
    pts = [(x, y) for x in range(-m, m + 1) for y in range(-n, n + 1) if (x, y) != (0, 0)]
    best = 0
    N = len(pts)
    for i in range(N):
        p = pts[i]
        for j in range(i + 1, N):
            q = pts[j]
            c3 = p[0] * q[1] - p[1] * q[0]
            if c3 == 0:
                continue
            for k in range(j + 1, N):
                r = pts[k]
                c1 = q[0] * r[1] - q[1] * r[0]
                c2 = r[0] * p[1] - r[1] * p[0]
                if (c1 > 0 and c2 > 0 and c3 > 0) or (c1 < 0 and c2 < 0 and c3 < 0):
                    L = (abs(c1) + abs(c2) + abs(c3)) // gcd(gcd(c1, c2), c3)
                    if L > best:
                        best = L
    return best


def det2(p, q):
    return p[0] * q[1] - p[1] * q[0]


def is_minimal_2d(vs, co):
    """True iff no b with 0 <= b <= co, b != 0, b != co, sum b_i v_i = 0."""
    n = len(vs)
    order = sorted(range(n), key=lambda i: co[i])
    free = order[:n - 2]
    i4, i5 = order[n - 2], order[n - 1]
    D = det2(vs[i4], vs[i5])
    if D == 0:
        raise ValueError("solved pair is collinear")

    def rec(pos, b, sx, sy):
        if pos == len(free):
            # solve b4 v4 + b5 v5 = -(sx, sy)
            tx, ty = -sx, -sy
            n4 = tx * vs[i5][1] - ty * vs[i5][0]
            n5 = vs[i4][0] * ty - vs[i4][1] * tx
            if n4 % D or n5 % D:
                return True
            b4, b5 = n4 // D, n5 // D
            if not (0 <= b4 <= co[i4] and 0 <= b5 <= co[i5]):
                return True
            bb = dict(b)
            bb[i4], bb[i5] = b4, b5
            tot = sum(bb.values())
            if tot == 0 or all(bb[i] == co[i] for i in range(n)):
                return True
            return False
        i = free[pos]
        for c in range(co[i] + 1):
            b[i] = c
            if not rec(pos + 1, b, sx + c * vs[i][0], sy + c * vs[i][1]):
                return False
        del b[i]
        return True

    return rec(0, {}, 0, 0)


WALLC_TABLE = __WALLC__


def section_wallc():
    brute_boxes = [(2, 2), (2, 3), (2, 4), (3, 3)]
    for (m, n) in brute_boxes:
        check(d3_brute(m, n) == d3_formula(m, n), "D3 brute force differs from delta formula")
    for (m, n, D5, vs, co) in WALLC_TABLE:
        check(len(set(vs)) == 5, "witness vectors not distinct")
        check(all(-m <= v[0] <= m and -n <= v[1] <= n for v in vs), "witness outside box")
        check(all(c > 0 for c in co), "witness multiplicity not positive")
        check(sum(co) == D5, "witness length differs from recorded value")
        check(sum(c * v[0] for c, v in zip(co, vs)) == 0
              and sum(c * v[1] for c, v in zip(co, vs)) == 0, "witness not zero-sum")
        check(is_minimal_2d(vs, co), "witness not minimal")
        check(D5 == d3_formula(m, n) - 3, "D5 != D3 - 3")
    print("[6] 2D support five: D3 delta formula = brute force on %d boxes; %d recorded "
          "maximisers certified (box, distinct, zero-sum, minimal), all with D5 = D3 - 3"
          % (len(brute_boxes), len(WALLC_TABLE)))


# ---------------------------------------------------------------- 7. negative controls
def section_negative():
    for m in range(2, 41, 2):
        vs, co, _bez = family_odd(m)
        check(gcd_list(co) != 1, "odd family unexpectedly primitive at even m")
    check(dio_solutions(1, 1, 1, 4) > 0, "Diophantine exclusion should fail for m = 1")
    m, n, D5, vs, co = WALLC_TABLE[0]
    bad = (co[0] + 1,) + tuple(co[1:])
    check(sum(c * v[0] for c, v in zip(bad, vs)) != 0
          or sum(c * v[1] for c, v in zip(bad, vs)) != 0, "perturbed witness still zero-sum")
    check(not is_minimal_2d(vs, tuple(2 * c for c in co)), "doubled witness reported minimal")
    vs, co, bez = family_all(3)
    raised = False
    try:
        certify_circuit(vs, tuple(2 * c for c in co), bez, (3, 3, 3))
    except ValueError:
        raised = True
    check(raised, "doubled cube circuit passed certification")
    raised = False
    try:
        certify_circuit(vs, co, bez, (2, 2, 2))
    except ValueError:
        raised = True
    check(raised, "cube circuit for m = 3 accepted in [-2,2]^3")
    for m in range(2, 13):
        check(gcd_list(chiral_d(m, m, m)) != 1, "cube chiral circuit unexpectedly primitive")
    print("[7] negative controls: odd family non-primitive at even m, m = 1 breaks the "
          "Diophantine exclusion, perturbed/doubled witnesses rejected, cube chiral circuits "
          "non-primitive")


def main():
    section_chiral()
    section_dio()
    section_gap()
    section_cube()
    section_wallc()
    section_negative()
    print("ALL CHECKS PASSED: %d" % CHECKS[0])
    return 0


if __name__ == "__main__":
    sys.exit(main())
