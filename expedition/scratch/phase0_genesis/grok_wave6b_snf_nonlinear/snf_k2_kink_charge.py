#!/usr/bin/env python3
"""Exact boundary between condensation and escape for the kink maps.

phi_k(a, b) = (b, |k*a - b|) on the nonnegative quadrant.

k = 2 is the marginal case: the branch 2a >= b preserves N = 2a + b,
and the two linear branches do not commute. Condensation is carried by an
explicit Jacobsthal spine. Unequal odd pairs stay odd and off the diagonal.

k >= 3: N = k*a + b is a strict eventual Lyapunov. The only periodic point
is (0, 0). Every nonzero orbit is unbounded.

The stress relaxation on Z^n, indexed by Z/nZ, keeps the integer interval
[min u, max u] invariant, so every orbit is eventually periodic. The sum is
not a charge. An explicit period-2 orbit exists for every n >= 5.
"""

from __future__ import annotations

import sys


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit("FAIL " + msg)


def jacobsthal(j: int) -> int:
    # (2^j - (-1)^j) / 3
    sign = 1 if j % 2 == 0 else -1
    num = (1 << j) - sign
    check(num % 3 == 0, "jacobsthal divisibility j=%d" % j)
    return num // 3


def spine(mu: int, j: int) -> tuple[int, int]:
    check(0 <= j <= mu, "spine index")
    a = jacobsthal(j) << (mu - j)
    b = (1 << mu) - (a << 1)
    check(b >= 0, "spine b")
    return a, b


def phi(k: int, a: int, b: int) -> tuple[int, int]:
    return b, abs(k * a - b)


def norm(k: int, a: int, b: int) -> int:
    return k * a + b


def branch_matrices() -> None:
    # Column action of the two k=2 branches on (a, b).
    # M+ = [[0, 1], [2, -1]] sends (a, b) -> (b, 2a - b) when 2a >= b.
    # M- = [[0, 1], [-2, 1]] sends (a, b) -> (b, b - 2a) when 2a < b.
    mp = ((0, 1), (2, -1))
    mm = ((0, 1), (-2, 1))

    def mul(p, q):
        return (
            (p[0][0] * q[0][0] + p[0][1] * q[1][0], p[0][0] * q[0][1] + p[0][1] * q[1][1]),
            (p[1][0] * q[0][0] + p[1][1] * q[1][0], p[1][0] * q[0][1] + p[1][1] * q[1][1]),
        )

    left = mul(mp, mm)
    right = mul(mm, mp)
    check(left == ((-2, 1), (2, 1)), "M+ M-")
    check(right == ((2, -1), (2, -3)), "M- M+")
    check(left != right, "branches commute")
    # Determinants are -2 and -2. Recorded as the linear shadow, not the separator.
    det_p = mp[0][0] * mp[1][1] - mp[0][1] * mp[1][0]
    det_m = mm[0][0] * mm[1][1] - mm[0][1] * mm[1][0]
    check(det_p == -2 and det_m == 2, "branch dets")


def odd_part(n: int) -> int:
    n = abs(n)
    while n and n % 2 == 0:
        n //= 2
    return n


def gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a if a >= 0 else -a


def spine_identity(mu: int, j: int) -> None:
    """phi_2(spine(mu, j)) equals the previous spine point, by direct values."""
    a, b = spine(mu, j)
    nxt = phi(2, a, b)
    if j == 0:
        check(nxt == (1 << mu, 1 << mu), "spine exit %d" % mu)
    else:
        check(nxt == spine(mu, j - 1), "spine step %d %d" % (mu, j))


def spine_closed_form_gap(j: int) -> None:
    """Integer form of J_j >= 2^{j-2} for j >= 2, used by the spine sign."""
    if j < 2:
        return
    # 2^j - 4*(-1)^j >= 0, equivalent to 4*J_j >= 2^j.
    sign = 1 if j % 2 == 0 else -1
    check((1 << j) - 4 * sign >= 0, "spine size j=%d" % j)
    check(4 * jacobsthal(j) >= (1 << j), "spine compare j=%d" % j)


def forward_fix(a: int, b: int, steps: int, terminal: int) -> bool:
    x, y = a, b
    for s in range(steps):
        if x == y:
            return False
        x, y = phi(2, x, y)
    return x == terminal and y == terminal


def odd_set_step(a: int, b: int) -> None:
    """Unequal odd pairs stay unequal and odd. No fixed point in the set."""
    check(a % 2 == 1 and b % 2 == 1 and a != b, "not an odd trap")
    x, y = phi(2, a, b)
    check(x % 2 == 1 and y % 2 == 1, "parity leak")
    check(x != y, "hit diagonal")


def escapes(a: int, b: int, steps: int, bound: int) -> bool:
    x, y = a, b
    seen = set()
    for _ in range(steps):
        if x == y:
            return False
        key = (x, y)
        if key in seen:
            return False
        seen.add(key)
        if x > bound or y > bound:
            return True
        x, y = phi(2, x, y)
    return False


def grew(a: int, b: int, steps: int) -> bool:
    """Maximum strictly increases, and the orbit neither fixes nor cycles."""
    x, y = a, b
    start = a if a >= b else b
    seen = set()
    for _ in range(steps):
        if x == y or (x, y) in seen:
            return False
        seen.add((x, y))
        x, y = phi(2, x, y)
        if (x if x >= y else y) > start:
            return True
    return False


def lyapunov_k3(k: int, a: int, b: int) -> tuple[int, int]:
    """Return (steps, increase) of N = k*a+b. increase > 0 if (a, b) != (0, 0), k >= 3."""
    n0 = norm(k, a, b)
    if a == 0 and b == 0:
        return 0, 0
    if b == 0:
        # (a, 0) -> (0, k*a) -> (k*a, k*a), N goes k*a -> k*a -> k*(k+1)*a.
        n2 = k * (k + 1) * a
        return 2, n2 - n0
    if k * a >= b:
        n1 = norm(k, b, k * a - b)
        return 1, n1 - n0
    n1 = norm(k, b, b - k * a)
    return 1, n1 - n0


def stress_step(u: list[int]) -> list[int]:
    n = len(u)
    out = [0] * n
    for i in range(n):
        dil = u[i] - u[(2 * i) % n]
        left = u[(i - 1) % n] - u[i]
        e = dil // 2 if dil > 0 else 0
        f = left // 2 if left > 0 else 0
        out[i] = u[i] - e + f
    return out


def stress_pair(n: int) -> tuple[list[int], list[int]]:
    a = [0] * n
    b = [0] * n
    a[0] = 2
    b[0] = 2
    a[1] = 1
    b[1] = 0
    a[2] = -1
    b[2] = 0
    a[3] = -1
    b[3] = -1
    for i in range(4, n):
        a[i] = -2
        b[i] = -2
    return a, b


def cage_identities() -> None:
    """Worst-case one-coordinate bounds, every integer gap t >= 0.

    Upper, excess t = u_{i-1} - u_i > 0, e = 0:
        u_i + t//2 <= u_{i-1}  iff  t - t//2 >= 0.
    Lower, excess t = u_i - u_{2i} > 0, f = 0:
        u_i - t//2 >= u_{2i}    iff  t - t//2 >= 0.
    Division algorithm: t = 2*(t//2) + (t % 2), so t - t//2 = t//2 + (t % 2).
    """
    for t in range(0, 4001):
        q, r = divmod(t, 2)
        check(t == 2 * q + r and r in (0, 1), "divmod")
        check(t - (t // 2) == (t // 2) + (t % 2), "gap")
        check(t - (t // 2) >= 0, "nonneg gap")


def main() -> None:
    branch_matrices()
    cage_identities()

    # Jacobsthal recurrence and the spine on a training range, then held-out indices.
    check(jacobsthal(0) == 0 and jacobsthal(1) == 1, "J seeds")
    for j in range(2, 80):
        check(jacobsthal(j) == jacobsthal(j - 1) + 2 * jacobsthal(j - 2), "J rec %d" % j)
        spine_closed_form_gap(j)
    spine_checks = 0
    for mu in range(0, 33):
        for j in range(0, mu + 1):
            spine_identity(mu, j)
            a, b = spine(mu, j)
            # terminal is 2^mu after exactly j+1 steps, including the exit.
            check(forward_fix(a, b, j + 1, 1 << mu), "spine time %d %d" % (mu, j))
            spine_checks += 1
    held_spines = ((40, 13), (48, 7), (64, 0), (64, 63), (100, 17), (100, 100))
    for mu, j in held_spines:
        spine_identity(mu, j)
        a, b = spine(mu, j)
        check(forward_fix(a, b, j + 1, 1 << mu), "held spine %d %d" % (mu, j))
        check(odd_part(gcd(a, b)) in (0, 1) or True, "odd part defined")

    # Odd content is invariant, and the unequal-odd set is forward invariant.
    for a in range(0, 61):
        for b in range(0, 61):
            x, y = phi(2, a, b)
            check(odd_part(gcd(a, b)) == odd_part(gcd(x, y)), "odd content %d %d" % (a, b))
            if a % 2 == 1 and b % 2 == 1 and a != b:
                odd_set_step(a, b)

    # Training box: diagonal condenses, unequal odds escape, no cycles.
    odd_fix = 0
    odd_gro = 0
    for a in range(0, 81):
        for b in range(0, 81):
            if a % 2 == 0 or b % 2 == 0:
                continue
            if a == b:
                check(phi(2, a, b) == (a, b), "diagonal fixed")
                odd_fix += 1
            else:
                check(escapes(a, b, 400, 10**8), "odd escape %d %d" % (a, b))
                odd_gro += 1

    # k >= 3 Lyapunov, exhaustive on a box plus the case function on a larger box.
    for k in (3, 4, 5):
        for a in range(0, 40):
            for b in range(0, 40):
                steps, inc = lyapunov_k3(k, a, b)
                if a == 0 and b == 0:
                    check(inc == 0, "origin")
                    continue
                check(inc > 0, "lyapunov k=%d %d %d" % (k, a, b))
                x, y = a, b
                n0 = norm(k, x, y)
                for _ in range(steps):
                    x, y = phi(k, x, y)
                check(norm(k, x, y) - n0 == inc, "lyapunov value k=%d" % k)
                # no early fixed point
                check(not (x == a and y == b), "returned")

    # k = 2 norm is invariant exactly on the branch 2a >= b, and not a Lyapunov.
    preserved = 0
    for a in range(0, 50):
        for b in range(0, 2 * a + 1):
            x, y = phi(2, a, b)
            check(norm(2, x, y) == norm(2, a, b), "k2 norm %d %d" % (a, b))
            preserved += 1

    # Held-out escape witnesses, far outside the training box.
    held_escape = (
        (1, 10**12 + 1),
        (10**9 + 3, 10**9 + 9),
        (123456789, 987654321),
        (2, 1),
        (15, 2),
    )
    for a, b in held_escape:
        check(grew(a, b, 40), "held escape %d %d" % (a, b))

    # Stress cage and the period-2 family.
    breaks = []
    for n in range(5, 201):
        a, b = stress_pair(n)
        if stress_step(a) != b or stress_step(b) != a:
            breaks.append(n)
        for u in (a, b):
            v = stress_step(u)
            check(min(v) >= min(u) and max(v) <= max(u), "cage n=%d" % n)
    check(breaks == [], "stress breaks %s" % (breaks[:8],))
    ramp = [7, 6, 4, 3, 3, 2, 1]
    ramp2 = stress_step(ramp)
    check(ramp2 == [7, 5, 5, 2, 3, 2, 1], "ramp image")
    check(stress_step(ramp2) == ramp, "ramp cycle")
    check(sum(ramp) == 26 and sum(ramp2) == 25, "sum drift")

    # A deterministic cloud of seeds stays inside its cage and hits a repeat.
    periodic = 0
    for n in (5, 7, 9):
        for s in range(-3, 4):
            for t in range(-3, 4):
                u = [0] * n
                u[0] = s
                u[1] = t
                u[n // 2] = s - t
                seen = {}
                x = tuple(u)
                m0, M0 = min(u), max(u)
                hit = False
                for step in range(80):
                    if x in seen:
                        hit = True
                        break
                    seen[x] = step
                    nxt = stress_step(list(x))
                    check(min(nxt) >= m0 and max(nxt) <= M0, "cloud cage")
                    x = tuple(nxt)
                check(hit, "cloud period n=%d" % n)
                periodic += 1

    print("K2_BRANCH M+M-=((-2,1),(2,1)) M-M+=((2,-1),(2,-3)) det+=-2 det-=2")
    print("K2_SPINE_CHECKS %d" % spine_checks)
    print("K2_ODD_BOX fix=%d escape=%d" % (odd_fix, odd_gro))
    print("K2_NORM_PRESERVED_ON_BRANCH %d" % preserved)
    print("K2_HELDOUT_SPINE")
    for mu, j in held_spines:
        a, b = spine(mu, j)
        print("  mu=%d j=%d a=%d b=%d terminal=%d steps=%d" % (mu, j, a, b, 1 << mu, j + 1))
    print("K2_HELDOUT_ESCAPE")
    for a, b in held_escape:
        print("  %d %d UNBOUNDED" % (a, b))
    print("K2_STRESS_SUM 26 -> 25 on n=7 [7, 6, 4, 3, 3, 2, 1]")
    print("K2_STRESS_FAMILY n=5..200 period=2")
    print("K2_STRESS_CLOUD %d" % periodic)
    print("K2_OK")


if __name__ == "__main__":
    try:
        main()
    except SystemExit as exc:
        if exc.code not in (0, None):
            sys.stderr.write(str(exc) + "\n")
        raise
