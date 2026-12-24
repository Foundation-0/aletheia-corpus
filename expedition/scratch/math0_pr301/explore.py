"""Exploratory independent re-derivation of the PR301 certificate math."""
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
    assert x >= 1
    return (x - 1).bit_length()


def room_residue(d, u):
    """Room condition via residue classes mod 63 (independent derivation).

    A = 63q + s. floor(33dA/63) = 33dq + floor(33ds/63).
    LHS - RHS = q*SC + (48d+2)s + 2 + 64*(floor(33ds/63)+1) - u*s
    where SC = 63*(48d+2) + 64*33*d - 63*u.
    Need <= 0 for all q >= q_min(s) = ceil((512-s)/63).
    If SC <= 0 the worst case is q = q_min(s); if SC > 0 it fails for large q.
    """
    SC = 63 * (48 * d + 2) + 64 * 33 * d - 63 * u
    if SC > 0:
        return False
    for s in range(63):
        q_min = (512 - s + 62) // 63
        # value of LHS-RHS at A = 63*q_min + s:
        A = 63 * q_min + s
        lhs = (48 * d + 2) * A + 2 + 64 * (33 * d * A // 63 + 1)
        if lhs > u * A:
            return False
    return True


def room_pr(d, u):
    """PR-style room check (for cross-validation only)."""
    step = (48 * d + 2) * 63 + 64 * 33 * d - 63 * u
    return step <= 0 and all(
        (48 * d + 2) * a + 2 + 64 * (33 * d * a // 63 + 1) <= u * a
        for a in range(512, 512 + 63))


def least_room(d):
    u = (5136 * d + 126 + 62) // 63
    while not room_residue(d, u):
        u += 1
    return u


def slope_ok(t, d, j, b, l):
    D = 16 * d * (l + 3)
    return (b * D * j + 48 * (D + j) + 2) * (t + 2) <= b * D * D


def b_min_slope(t, d, j, l):
    """Least b satisfying the slope condition at (t,d,j,l), or None if impossible."""
    D = 16 * d * (l + 3)
    den = D * D - D * j * (t + 2)
    if den <= 0:
        return None
    num = (48 * (D + j) + 2) * (t + 2)
    return (num + den - 1) // den


def tuple_e(t, d, u, b, l):
    """Least (n, e) for a tuple, or None if side conditions fail."""
    D = 16 * d * (l + 3)
    j = u + 8 * d + 1
    m = 1 << l
    r = b * D
    if d < 1 or r < 512:
        return None
    if not room_residue(d, u):
        return None
    if not slope_ok(t, d, j, b, l):
        return None
    n = ceil_log2(64 * (r + m + D + j))
    P = n * (2 * m + 7) * (RANGE * 25 * 160 * r * (m + 1))
    return n, ceil_log2(P), P


def best_over_l(t, d, u, l_lo, l_hi, b_cap=None, b_floor=1):
    """Min e over l in [l_lo, l_hi] with optimal (least) b per l."""
    j = u + 8 * d + 1
    best = None
    beststuff = None
    for l in range(l_lo, l_hi + 1):
        D = 16 * d * (l + 3)
        bm = b_min_slope(t, d, j, l)
        if bm is None:
            continue
        b = max(b_floor, (512 + D - 1) // D, bm)
        if b_cap is not None and b > b_cap:
            continue
        m = 1 << l
        r = b * D
        n = ceil_log2(64 * (r + m + D + j))
        P = n * (2 * m + 7) * (RANGE * 25 * 160 * r * (m + 1))
        e = ceil_log2(P)
        if best is None or e < best:
            best = e
            beststuff = (l, b, n, P)
    return best, beststuff


def lower_bound_e(t, d, l):
    """Lower bound on e for any tuple with this (t,d,l), any u,b admissible."""
    # j >= (5640d+189)/63 (from room), b >= 1, n >= 1
    D = 16 * d * (l + 3)
    m = 1 << l
    jmin = (5640 * d + 189 + 62) // 63
    r = D  # b >= 1
    n = 1
    P = n * (2 * m + 7) * (RANGE * 25 * 160 * r * (m + 1))
    return ceil_log2(P)


def main():
    # cross-validate room implementations
    import random
    random.seed(1)
    for _ in range(3000):
        d = random.randint(1, 200)
        u = random.randint(1, 20000)
        assert room_residue(d, u) == room_pr(d, u), (d, u)
    print("room cross-validation OK (3000 random pairs)")

    # least_room cross-check vs PR formula behaviour
    for d in [1, 2, 12, 32, 96, 97, 500]:
        u = least_room(d)
        assert room_residue(d, u) and not room_residue(d, u - 1)
        print(f"least_room({d}) = {u}, j_min = {u + 8*d + 1}, "
              f"63j - (5640d+189) = {63*(u+8*d+1) - (5640*d+189)}")

    # 1. verify table rows
    print("\n== table rows ==")
    for (t, d, u, b, l, n, e) in TABLE:
        res = tuple_e(t, d, u, b, l)
        assert res is not None, (t, "side conditions fail")
        n2, e2, P = res
        ok_n = (n2 == n)
        ok_e = (e2 == e) and (2 ** (e - 1) < P <= 2 ** e)
        D = 16 * d * (l + 3)
        j = u + 8 * d + 1
        print(f"t={t:2d} d={d:3d} u={u:5d} b={b} l={l:3d} n={n} e={e} "
              f"| n_ok={ok_n} e_ok={ok_e} j<D={j < D} log2P~{P.bit_length()-1}")
        assert ok_n and ok_e

    # 2. box optimum per t via (d,l) parametrization with optimal b
    print("\n== box optimum (d<=96, b<=256) via independent parametrization ==")
    u_min = {d: least_room(d) for d in range(1, 97)}
    for t in range(13):
        best = None
        arg = None
        for d in range(1, 97):
            u = u_min[d]
            j = u + 8 * d + 1
            # l lower bound from slope: D > j(t+2)
            l_lo = max(0, (j * (t + 2)) // (16 * d) - 3)
            # cutoff: lower bound on e grows ~2l; stop when LB > best
            l = l_lo
            while True:
                lb = lower_bound_e(t, d, l)
                if best is not None and lb > best:
                    break
                if l > 200:
                    break
                D = 16 * d * (l + 3)
                bm = b_min_slope(t, d, j, l)
                if bm is not None:
                    b = max(1, (512 + D - 1) // D, bm)
                    if b <= 256:
                        m = 1 << l
                        r = b * D
                        n = ceil_log2(64 * (r + m + D + j))
                        P = n * (2 * m + 7) * (RANGE * 25 * 160 * r * (m + 1))
                        e = ceil_log2(P)
                        if best is None or e < best:
                            best = e
                            arg = (d, u, b, l, n)
                l += 1
        tab = TABLE[t][6]
        print(f"t={t:2d} box_best={best} table={tab} match={best == tab} arg={arg}")


if __name__ == "__main__":
    main()
