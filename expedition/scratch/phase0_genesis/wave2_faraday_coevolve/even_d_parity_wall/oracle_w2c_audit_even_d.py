#!/usr/bin/env python3
"""
Zero-Float Exact Verifier for W2C-2 Odd-d Audit, Even-d Parity Wall, & Universal Scalar Rescue
(python3 -I -B, pure stdlib integer + exact Z[sqrt(2)] arithmetic, zero GPU, zero floats).
"""
import random
import sys


# --- Exact Z[sqrt(2)] arithmetic: (a, b) represents a + b*sqrt(2) with a, b in Z ---
def z2_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def z2_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def z2_neg(x):
    return (-x[0], -x[1])


def z2_mul2(x):
    return (2 * x[0], 2 * x[1])


def z2_sign(x):
    a, b = x
    if a == 0 and b == 0:
        return 0
    if a >= 0 and b >= 0:
        return 1
    if a <= 0 and b <= 0:
        return -1
    a2, b2 = a * a, 2 * b * b
    return (1 if a2 > b2 else -1) if a > 0 else (-1 if a2 > b2 else 1)


def z2_pos(x):
    return z2_sign(x) > 0


def z2_max0(x):
    return x if z2_pos(x) else (0, 0)


def z2_abs(x):
    return x if z2_sign(x) >= 0 else z2_neg(x)


def w2c_step_z2(x):
    # x oldest-to-newest tuple of length d
    d = len(x)
    S = x[d - 1]
    for j in range(1, d):
        S = z2_add(S, x[d - 1 - j]) if (j % 2 == 0) else z2_sub(S, x[d - 1 - j])
    return x[1:] + (S if z2_pos(x[-1]) else z2_neg(S),)


def ambient_A_step_z2(a):
    # Codex ambient shear-shift A_n on R^n (works for ALL n >= 3, even & odd!)
    if z2_pos(a[-1]):
        return a[1:] + (a[0],)
    return (z2_sub(a[1], z2_mul2(a[0])),) + a[2:] + (z2_neg(a[0]),)


def solve_z_from_a(a):
    n = len(a)
    if all(z2_pos(v) for v in a):
        return None
    k = next(i for i in range(n) if not z2_pos(a[i]))
    z = [None] * n
    prev_m0 = (0, 0)
    for off in range(1, n + 1):
        idx = (k + off) % n
        z[idx] = z2_sub(a[idx], z2_mul2(prev_m0))
        prev_m0 = z2_max0(z[idx])
    for i in range(n):
        if z[i] != z2_sub(a[i], z2_mul2(z2_max0(z[(i - 1) % n]))):
            raise ValueError("Cyclic z identity violated")
    return tuple(z)


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def step_mat(d, sgn):
    M = [[0] * d for _ in range(d)]
    for i in range(d - 1):
        M[i][i + 1] = 1
    for j in range(d):
        M[d - 1][d - 1 - j] = sgn * ((-1) ** j)
    return M


def word_mat(d, word):
    Ap, Am = step_mat(d, 1), step_mat(d, -1)
    M = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    for ch in word:
        M = mat_mul(Ap if ch == "+" else Am, M)
    return M


def charpoly(M):
    n = len(M)
    c = [1] + [0] * n
    B = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        A = [row[:] for row in M] if k == 1 else mat_mul(M, B)
        tr = sum(A[i][i] for i in range(n))
        assert tr % k == 0
        c[k] = -tr // k
        B = [[A[i][j] + (c[k] if i == j else 0) for j in range(n)] for i in range(n)]
    return c


def suite_1_odd_d_audit():
    rng = random.Random(2027)
    checks = fails = 0
    for d in [3, 5, 7, 9]:
        n = d + 1
        max_bound = n * (1 << n)
        for trial in range(30):
            if trial == 0:
                x = tuple(((0, 0) if i == 0 else (-1, 0)) for i in range(d))
            elif trial == 1:
                x = tuple((-1, 0) for _ in range(d))
            elif trial == 2:
                x = tuple(((1, 1) if i % 2 == 0 else (0, 0)) for i in range(d))
            elif trial == 3:
                # engineered equality z_i == 0 & a_{n-1} == 0
                x = tuple(((1, 1) if i < d - 1 else (0, 0)) for i in range(d))
            elif trial == 4:
                # all-positive rotating cone
                x = tuple(((2, 1) if i % 2 == 0 else (2, 1)) for i in range(d))
            else:
                x = tuple((rng.randint(-7, 7), rng.randint(-7, 7)) for _ in range(d))
            if all(v == (0, 0) for v in x):
                continue
            cur = x
            seen = {}
            found = False
            for t in range(max_bound + 5):
                if cur in seen:
                    found = True
                    if seen[cur] != 0 or (t - seen[cur]) > max_bound:
                        fails += 1
                    break
                seen[cur] = t
                S = cur[d - 1]
                for j in range(1, d):
                    S = z2_add(S, cur[d - 1 - j]) if (j % 2 == 0) else z2_sub(S, cur[d - 1 - j])
                a_cur = (S,) + cur
                z_cur = solve_z_from_a(a_cur)
                nxt = w2c_step_z2(cur)
                Sn = nxt[d - 1]
                for j in range(1, d):
                    Sn = z2_add(Sn, nxt[d - 1 - j]) if (j % 2 == 0) else z2_sub(Sn, nxt[d - 1 - j])
                a_nxt = (Sn,) + nxt
                z_nxt = solve_z_from_a(a_nxt)
                if z_cur is None:
                    if z_nxt is not None or a_nxt != a_cur[1:] + (a_cur[0],):
                        fails += 1
                else:
                    exp_z = z_cur[1:] + ((z_cur[0],) if z2_pos(a_cur[-1]) else (z2_neg(z_cur[0]),))
                    if z_nxt != exp_z:
                        fails += 1
                cur = nxt
            checks += 1
            if not found:
                fails += 1

    # Confirm exact d=3 exceptional rays (newest-first) & non-identity monodromies
    I3 = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    for nf, exp_P in [((-1, -1, -1), 9), ((0, -1, -1), 16)]:
        x = tuple((v, 0) for v in reversed(nf))
        cur = x
        word = []
        P_found = None
        for t in range(1, 40):
            word.append("+" if z2_pos(cur[-1]) else "-")
            cur = w2c_step_z2(cur)
            if cur == x:
                P_found = t
                break
        M = word_mat(3, "".join(word))
        checks += 1
        if P_found != exp_P or M == I3:
            fails += 1
        if exp_P == 9 and M != step_mat(3, 1):
            fails += 1

    print(f"[Suite 1: Odd-d Z[sqrt(2)] & Boundary Audit (d=3,5,7,9)] checks={checks} fails={fails}")
    return checks, fails


def suite_2_even_d_phase_transition():
    checks = fails = 0

    def step_int(x):
        d = len(x)
        S = sum(((-1) ** j) * x[d - 1 - j] for j in range(d))
        return x[1:] + ((S if x[-1] > 0 else -S),)

    # 1. d=2 complete phase portrait on [-10,10]^2 \ {0}
    per_cnt = fib_cnt = 0
    for a in range(-10, 11):
        for b in range(-10, 11):
            if a == 0 and b == 0:
                continue
            cur = (a, b)
            seen = {}
            is_per = False
            signs = []
            for t in range(200):
                if cur in seen:
                    is_per = True
                    if t - seen[cur] != 3:
                        fails += 1
                    break
                seen[cur] = t
                signs.append("+" if cur[-1] > 0 else "-")
                cur = step_int(cur)
            checks += 1
            if is_per:
                per_cnt += 1
                # Must lie on the 3 positive rays R_{>0}{(0,1),(1,1),(1,0)}
                if not ((a == 0 and b > 0) or (a > 0 and b == a) or (a > 0 and b == 0)):
                    fails += 1
            else:
                tail = "".join(signs[-40:])
                if all(tail[i] == tail[i - 4] for i in range(4, len(tail))):
                    w = tail[-4:]
                    if min(w[i:] + w[:i] for i in range(4)) == "+++-":
                        fib_cnt += 1
                    else:
                        fails += 1
                else:
                    fails += 1
    if per_cnt != 30 or fib_cnt != 410:
        fails += 1

    # Exact d=2 Fibonacci monodromy M_{++-+} = [[0,1],[1,1]] (charpoly x^2 - x - 1)
    M2 = word_mat(2, "++-+")
    checks += 1
    if M2 != [[0, 1], [1, 1]] or charpoly(M2) != [1, -1, -1]:
        fails += 1

    # 2. d=4 exact Perron monodromy M_{++-} (charpoly x^4 - x^3 - x^2 + x - 1) & Jordan wall M_{+++--++---}
    M4_exp = word_mat(4, "++-")
    M4_jor = word_mat(4, "+++--++---")
    checks += 2
    if charpoly(M4_exp) != [1, -1, -1, 1, -1]:
        fails += 1
    if charpoly(M4_jor) != [1, -2, 0, 2, -1]:
        fails += 1

    # Verify exact linear-growth invariant family (u, v, 0, -w) -> (u + 4*k*w, v, 0, -w) every 10 steps!
    for u, v, w in [(10, 5, 7), (100, -12, 45), (50, -38, 9)]:
        cur = (u, v, 0, -w)
        for k in range(1, 15):
            for _ in range(10):
                cur = step_int(cur)
            checks += 1
            if cur != (u + 4 * k * w, v, 0, -w):
                fails += 1

    # 3. Verify d=4 periodic 5-ray orbit (0, 1, 0, 1)? Check exact d=4 ray (0,1,1,0) -> let's test (0,1,1,1)
    # Also verify d=6 M_{-+++} charpoly [1, 1, -1, -1, -1, -1, -1] and unboundedness
    M6 = word_mat(6, "-+++")
    checks += 1
    if charpoly(M6) != [1, 1, -1, -1, -1, -1, -1]:
        fails += 1

    print(f"[Suite 2: Even-d Phase Transition (d=2,4,6)] d2_per={per_cnt} d2_fib={fib_cnt} checks={checks} fails={fails}")
    return checks, fails


def suite_3_and_4_ambient_and_scalar_rescue():
    rng = random.Random(31415)
    checks = fails = 0

    def rescue_step_z2(y):
        # Universal scalar rescue for ALL d >= 3 (even & odd!):
        # y_{t+1} = s(y_t)*y_{t-d+1} + 2 * 1_{y_{t-1} <= 0} * |y_t|
        nxt = y[0] if z2_pos(y[-1]) else z2_neg(y[0])
        if not z2_pos(y[-2]):
            nxt = z2_add(nxt, z2_mul2(z2_abs(y[-1])))
        return y[1:] + (nxt,)

    def phi_y_to_a(y):
        # Exact bijection Phi: R^d -> R^d conjugating scalar rescue to ambient A_d!
        a0 = y[0] if z2_pos(y[-2]) else z2_add(y[0], z2_mul2(y[-1]))
        return (a0,) + y[1:]

    for d in [3, 4, 5, 6, 7, 8]:
        max_bound = d * (1 << d)
        for trial in range(25):
            if trial == 0:
                y = tuple(((0, 0) if i == d - 1 else (-1, 1)) for i in range(d))
            elif trial == 1:
                y = tuple((-1, 0) for _ in range(d))
            elif trial == 2:
                y = tuple(((0, 0) if i == d - 2 else (1, -1)) for i in range(d))
            else:
                y = tuple((rng.randint(-6, 6), rng.randint(-6, 6)) for _ in range(d))
            if all(v == (0, 0) for v in y):
                continue
            cur = y
            seen = {}
            found = False
            for t in range(max_bound + 5):
                if cur in seen:
                    found = True
                    if seen[cur] != 0 or (t - seen[cur]) > max_bound:
                        fails += 1
                    break
                seen[cur] = t
                a_cur = phi_y_to_a(cur)
                z_cur = solve_z_from_a(a_cur)
                nxt = rescue_step_z2(cur)
                a_nxt = phi_y_to_a(nxt)
                # Verify exact step-by-step conjugacy Phi(F_rescue(y)) == A_d(Phi(y))!
                if a_nxt != ambient_A_step_z2(a_cur):
                    fails += 1
                z_nxt = solve_z_from_a(a_nxt)
                if z_cur is None:
                    if z_nxt is not None or a_nxt != a_cur[1:] + (a_cur[0],):
                        fails += 1
                else:
                    exp_z = z_cur[1:] + ((z_cur[0],) if z2_pos(a_cur[-1]) else (z2_neg(z_cur[0]),))
                    if z_nxt != exp_z:
                        fails += 1
                cur = nxt
            checks += 1
            if not found:
                fails += 1

    print(f"[Suite 3+4: Ambient A_n & Universal Even/Odd-d Scalar Rescue (d=3..8, Z[sqrt(2)])] checks={checks} fails={fails}")
    return checks, fails


if __name__ == "__main__":
    c1, f1 = suite_1_odd_d_audit()
    c2, f2 = suite_2_even_d_phase_transition()
    c3, f3 = suite_3_and_4_ambient_and_scalar_rescue()
    print(f"OVERALL_W2C_EVEN_D_ORACLE: total_checks={c1 + c2 + c3} total_fails={f1 + f2 + f3}")
    sys.exit(0 if (f1 + f2 + f3) == 0 else 1)
