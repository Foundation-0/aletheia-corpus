"""Exploration part 2b: outside-box audit (fixed), asymptotic, counterfactuals."""
from fractions import Fraction

RANGE = 211815584

TABLE = [
    (0, 12, 981, 1, 9, 19, 75), (1, 11, 899, 1, 15, 22, 87),
    (2, 26, 2122, 1, 20, 27, 99), (3, 19, 1552, 1, 26, 33, 111),
    (4, 53, 4323, 1, 31, 38, 123), (5, 31, 2530, 1, 37, 44, 135),
    (6, 24, 1959, 1, 43, 50, 147), (7, 50, 4079, 1, 48, 55, 158),
    (8, 34, 2774, 1, 54, 61, 170), (9, 85, 6932, 1, 59, 66, 182),
    (10, 49, 3997, 1, 65, 72, 193), (11, 36, 2937, 1, 71, 78, 205),
    (12, 72, 5872, 1, 76, 83, 216),
]


def ceil_log2(x):
    return (x - 1).bit_length()


def room_residue(d, u):
    SC = 63 * (48 * d + 2) + 64 * 33 * d - 63 * u
    if SC > 0:
        return False
    for s in range(63):
        q_min = (512 - s + 62) // 63
        A = 63 * q_min + s
        if (48 * d + 2) * A + 2 + 64 * (33 * d * A // 63 + 1) > u * A:
            return False
    return True


def least_room(d):
    u = (5136 * d + 126 + 62) // 63
    while not room_residue(d, u):
        u += 1
    return u


def b_min_slope(t, d, j, l, old=False):
    D = 16 * d * (l + 3)
    den = D * D - D * j * (t + 2)
    if den <= 0:
        return None
    num = (96 * D if old else (48 * (D + j) + 2)) * (t + 2)
    return (num + den - 1) // den


def l_lower(t, d, j):
    return max(0, (j * (t + 2)) // (16 * d) - 2)


def lb_e(t, d, l, b_lo=1):
    """Lower bound on e for any admissible tuple with (t,d,l) and b >= b_lo."""
    D = 16 * d * (l + 3)
    m = 1 << l
    r = b_lo * D
    n = max(l + 7, ceil_log2(64 * r))
    P = n * (2 * m + 7) * (RANGE * 25 * 160 * r * (m + 1))
    return ceil_log2(P)


def L_inf(t):
    return max(0, (5640 * (t + 2)) // 1008 - 2)


def lb2(t, d):
    """Lower bound on P for any admissible tuple with (t,d), any l,b,u."""
    L = L_inf(t)
    m = 1 << L
    r = 16 * d * (L + 3)
    n = ceil_log2(64 * r)
    return n * (2 * m + 7) * (RANGE * 25 * 160 * r * (m + 1))


def exact_e(t, d, u, b, l):
    D = 16 * d * (l + 3)
    j = u + 8 * d + 1
    m = 1 << l
    r = b * D
    n = ceil_log2(64 * (r + m + D + j))
    P = n * (2 * m + 7) * (RANGE * 25 * 160 * r * (m + 1))
    return n, ceil_log2(P)


def main():
    u_min = {d: least_room(d) for d in range(1, 30000)}

    print("== outside-box audit per t ==")
    for t in range(13):
        tab = TABLE[t][6]
        # Region A: d >= 97, any b >= 1.
        D0 = 97
        while lb2(t, D0) <= 2 ** tab:
            D0 += 1
        minA = None
        argA = None
        cntA = 0
        for d in range(97, D0):
            u = u_min[d]
            j = u + 8 * d + 1
            l = max(0, l_lower(t, d, j) - 1)
            while lb_e(t, d, l) <= tab:
                D = 16 * d * (l + 3)
                bm = b_min_slope(t, d, j, l)
                if bm is not None:
                    b = max(1, (512 + D - 1) // D, bm)
                    n, e = exact_e(t, d, u, b, l)
                    cntA += 1
                    if minA is None or e < minA:
                        minA, argA = e, (d, u, b, l, n)
                l += 1
                if l > 500:
                    break
        # Region B: d in [1,96], b >= 257.
        minB = None
        argB = None
        cntB = 0
        for d in range(1, 97):
            u = u_min[d]
            j = u + 8 * d + 1
            l = max(0, l_lower(t, d, j) - 1)
            while lb_e(t, d, l, b_lo=257) <= tab:
                D = 16 * d * (l + 3)
                bm = b_min_slope(t, d, j, l)
                if bm is not None:
                    b = max(257, (512 + D - 1) // D, bm)
                    n, e = exact_e(t, d, u, b, l)
                    cntB += 1
                    if minB is None or e < minB:
                        minB, argB = e, (d, u, b, l, n)
                l += 1
                if l > 500:
                    break
        out = min([x for x in (minA, minB) if x is not None], default=None)
        verdict = "NO outside tuple ties/beats" if (out is None or out > tab) else "OUTSIDE BEATS/TIES!"
        print(f"t={t:2d} tab={tab} D0={D0} A:min={minA} {argA} (n={cntA}) "
              f"B:min={minB} {argB} (n={cntB}) -> {verdict}")

    print("\n== actual outside-box optimum (info scan d in [97,396], any b) ==")
    for t in range(13):
        tab = TABLE[t][6]
        best = None
        arg = None
        for d in range(97, 397):
            u = u_min[d]
            j = u + 8 * d + 1
            l = max(0, l_lower(t, d, j) - 1)
            while lb_e(t, d, l) <= (best if best else tab + 30):
                D = 16 * d * (l + 3)
                bm = b_min_slope(t, d, j, l)
                if bm is not None:
                    b = max(1, (512 + D - 1) // D, bm)
                    n, e = exact_e(t, d, u, b, l)
                    if best is None or e < best:
                        best, arg = e, (d, u, b, l, n)
                l += 1
                if l > 500:
                    break
        print(f"t={t:2d} tab={tab} outside_info_min={best} arg={arg}")


if __name__ == "__main__":
    main()
