#!/usr/bin/env python3
"""Exact checker for the folded dilation theorems.

Integer arithmetic only. No assert statements. No floating point.
Direct iteration of phi is the oracle. The parity descent is the claim.
"""

from __future__ import annotations


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit("FAIL: " + msg)


def gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    if a < 0:
        return -a
    return a


def odd_part(n: int) -> int:
    n = abs(n)
    while n and n % 2 == 0:
        n //= 2
    return n


def phi(a: int, b: int) -> tuple[int, int]:
    return b, abs((a << 1) - b)


def c_coeff(j: int) -> int:
    """(2^j - (-1)^j) / 3."""
    sign = 1 if j % 2 == 0 else -1
    num = (1 << j) - sign
    check(num % 3 == 0, "c_j divisibility j=%d" % j)
    return num // 3


def spine_pair(mu: int, j: int) -> tuple[int, int]:
    check(0 <= j <= mu, "spine index")
    a = c_coeff(j) << (mu - j)
    b = (1 << mu) - (a << 1)
    check(b >= 0, "spine b negative")
    return a, b


def is_trap(a: int, b: int) -> bool:
    """Coprime pair that the parity argument says never hits a fixed point."""
    if gcd(a, b) != 1:
        return False
    if a % 2 == 1 and b % 2 == 1:
        return not (a == 1 and b == 1)
    if a % 2 == 0 and b % 2 == 1:
        return not (a == 0 and b == 1)
    return False


def descend(a: int, b: int) -> tuple[str, int, int, int, int, int]:
    """Return a tagged prediction.

    ("T", terminal, steps, 0, 0, 0) if the orbit hits (terminal, terminal)
    in exactly `steps` applications of phi.
    ("U", 0, peels, wa, wb, scale) if phi^peels(a, b) = (scale*wa, scale*wb)
    and (wa, wb) is a parity trap.
    """
    check(a >= 0 and b >= 0, "nonnegative")
    if a == 0 and b == 0:
        return ("T", 0, 0, 0, 0, 0)
    scale = gcd(a, b)
    check(scale > 0, "gcd")
    a //= scale
    b //= scale
    peels = 0
    guard = scale + a + b + 5
    while guard > 0:
        guard -= 1
        if a == 1 and b == 1:
            return ("T", scale, peels, 0, 0, 0)
        if a == 0 and b == 1:
            return ("T", scale, peels + 1, 0, 0, 0)
        if is_trap(a, b):
            return ("U", 0, peels, a, b, scale)
        check(a % 2 == 1 and b % 2 == 0, "expected odd-even pair")
        na = b
        nb = abs((a << 1) - b)
        check(gcd(na, nb) == 2, "image gcd is 2")
        check(na % 2 == 0 and nb % 2 == 0, "image even")
        a = na // 2
        b = nb // 2
        scale *= 2
        peels += 1
    raise SystemExit("FAIL: descent did not finish")


def oracle_fix(a: int, b: int, terminal: int, steps: int) -> bool:
    """True iff phi^steps(a,b) = (terminal, terminal) and no earlier hit."""
    if steps < 0 or terminal < 0:
        return False
    x, y = a, b
    s = 0
    while s < steps:
        if x == y:
            return False
        x, y = phi(x, y)
        s += 1
    return x == terminal and y == terminal


def oracle_reach(a: int, b: int, peels: int, wa: int, wb: int, scale: int) -> bool:
    x, y = a, b
    s = 0
    while s < peels:
        if x == y:
            return False
        x, y = phi(x, y)
        s += 1
    return x == scale * wa and y == scale * wb and is_trap(wa, wb)


def trap_step_ok(wa: int, wb: int) -> bool:
    """One forward step keeps a trap off every fixed point."""
    if wa % 2 == 1 and wb % 2 == 1:
        na, nb = phi(wa, wb)
        return na % 2 == 1 and nb % 2 == 1 and na != nb
    if wa % 2 == 0 and wb % 2 == 1:
        na, nb = phi(wa, wb)
        return na % 2 == 1 and nb % 2 == 1 and not (na == 1 and nb == 1)
    return False


def accept_prediction(a: int, b: int) -> bool:
    tag, p1, p2, p3, p4, p5 = descend(a, b)
    if tag == "T":
        return oracle_fix(a, b, p1, p2)
    if tag == "U":
        return oracle_reach(a, b, p2, p3, p4, p5) and trap_step_ok(p3, p4)
    return False


def odd_content_one_step(a: int, b: int) -> bool:
    if a == 0 and b == 0:
        return True
    return odd_part(gcd(a, b)) == odd_part(gcd(*phi(a, b)))


def matrices_disagree() -> bool:
    # M+ = [[0,1],[2,-1]], M- = [[0,1],[-2,1]], column action on (a,b).
    # Products computed by hand and rechecked here on the four entries.
    # M+ M- = [[-2, 1], [2, 1]]
    # M- M+ = [[2, -1], [2, -3]]
    mp = ((0, 1), (2, -1))
    mm = ((0, 1), (-2, 1))

    def mul(p: tuple[tuple[int, int], tuple[int, int]],
            q: tuple[tuple[int, int], tuple[int, int]]) -> tuple[tuple[int, int], tuple[int, int]]:
        return (
            (p[0][0] * q[0][0] + p[0][1] * q[1][0], p[0][0] * q[0][1] + p[0][1] * q[1][1]),
            (p[1][0] * q[0][0] + p[1][1] * q[1][0], p[1][0] * q[0][1] + p[1][1] * q[1][1]),
        )

    left = mul(mp, mm)
    right = mul(mm, mp)
    return left == ((-2, 1), (2, 1)) and right == ((2, -1), (2, -3)) and left != right


def branch_agrees(a: int, b: int) -> bool:
    na, nb = phi(a, b)
    if b <= (a << 1):
        return na == b and nb == (a << 1) - b
    return na == b and nb == b - (a << 1)


def check_box(a0: int, a1: int, b0: int, b1: int) -> int:
    seen = 0
    a = a0
    while a <= a1:
        b = b0
        while b <= b1:
            check(odd_content_one_step(a, b), "odd content %d %d" % (a, b))
            check(branch_agrees(a, b), "branch %d %d" % (a, b))
            check(accept_prediction(a, b), "predict %d %d" % (a, b))
            seen += 1
            b += 1
        a += 1
    return seen


def check_spine_range(mu_max: int) -> int:
    seen = 0
    mu = 0
    while mu <= mu_max:
        j = 0
        while j <= mu:
            a, b = spine_pair(mu, j)
            if j == 0:
                check(phi(a, b) == (1 << mu, 1 << mu), "spine exit %d" % mu)
            else:
                check(phi(a, b) == spine_pair(mu, j - 1), "spine step %d %d" % (mu, j))
            tag, term, steps, _, _, _ = descend(a, b)
            check(tag == "T", "spine condenses %d %d" % (mu, j))
            check(term == (1 << mu), "spine terminal %d %d" % (mu, j))
            check(steps == j + 1, "spine time %d %d" % (mu, j))
            check(oracle_fix(a, b, term, steps), "spine oracle %d %d" % (mu, j))
            # Positive integer scale leaves the time alone and multiplies the terminal.
            if mu <= 8:
                for m in (1, 3, 5, 8):
                    tag_m, term_m, steps_m, _, _, _ = descend(m * a, m * b)
                    check(tag_m == "T" and term_m == m * term and steps_m == steps,
                          "spine scale %d %d %d" % (mu, j, m))
            seen += 1
            j += 1
        mu += 1
    return seen


def check_named_spines() -> int:
    named = ((40, 13), (48, 7), (48, 47), (64, 0), (64, 1), (64, 63), (64, 64))
    for mu, j in named:
        a, b = spine_pair(mu, j)
        if j == 0:
            check(phi(a, b) == (1 << mu, 1 << mu), "named exit")
        else:
            check(phi(a, b) == spine_pair(mu, j - 1), "named step")
        tag, term, steps, _, _, _ = descend(a, b)
        check(tag == "T" and term == (1 << mu) and steps == j + 1, "named predict")
        check(oracle_fix(a, b, term, steps), "named oracle")
    return len(named)


def held_rows() -> list[tuple[int, int]]:
    return [
        (1, 86),
        (1, 342),
        (1, 1366),
        (47, 18),
        (85, 174),
        (100, 184),
        (15, 42),
        (9, 6),
        (0, 81),
        (81, 81),
        (7, 2),
        (5, 14),
        (21, 46),
        (13, 26),
        (1 << 20, 0),
        (1 << 20, 1 << 20),
        (3 ** 10, 3 ** 10),
        (18, 6),
        (123, 321),
        (255, 1),
        (4096, 1024),
        ((5 * (3 ** 8)), (2 * (3 ** 8))),
        (1, 3),
        (4, 2),
        (6, 9),
    ]


def emit_held() -> int:
    count = 0
    for a, b in held_rows():
        check(accept_prediction(a, b), "held accept %d %d" % (a, b))
        tag, p1, p2, p3, p4, p5 = descend(a, b)
        if tag == "T":
            print("HELD %d %d %d %d" % (a, b, p1, p2))
        else:
            check(tag == "U", "held tag")
            print("HELD %d %d UNBOUNDED" % (a, b))
        count += 1
    return count


def negative_controls() -> int:
    rejected = 0
    # Wrong terminal for a condenser.
    if not oracle_fix(1, 6, 8, 5):
        rejected += 1
    else:
        raise SystemExit("FAIL: NC1")
    # A grower is not the fixed point (4,4) at time 3.
    if not oracle_fix(1, 3, 4, 3):
        rejected += 1
    else:
        raise SystemExit("FAIL: NC2")
    # A spine coordinate shifted by 1 leaves the closed orbit.
    a, b = spine_pair(8, 3)
    if phi(a + 1, b) != spine_pair(8, 2):
        rejected += 1
    else:
        raise SystemExit("FAIL: NC3")
    # (9,6) hits 24 in 4 steps, not 12 in 4 steps.
    if not oracle_fix(9, 6, 12, 4):
        rejected += 1
    else:
        raise SystemExit("FAIL: NC4")
    return rejected


def main() -> int:
    check(matrices_disagree(), "branch matrices commute or product mismatch")
    train = check_box(0, 40, 0, 40)
    # Held-out frame: every pair with 0..80 in each coordinate, outside the training box.
    frame = 0
    a = 0
    while a <= 80:
        b = 0
        while b <= 80:
            if a > 40 or b > 40:
                check(odd_content_one_step(a, b), "frame content")
                check(accept_prediction(a, b), "frame %d %d" % (a, b))
                frame += 1
            b += 1
        a += 1
    spine = check_spine_range(28)
    named = check_named_spines()
    held = emit_held()
    neg = negative_controls()
    check(neg == 4, "negative count")
    print("TRAIN %d %d" % (train, train))
    print("FRAME %d %d" % (frame, frame))
    print("SPINE %d %d" % (spine + named, spine + named))
    print("NEGATIVE %d %d" % (neg, neg))
    print("R4_VERIFIER_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
