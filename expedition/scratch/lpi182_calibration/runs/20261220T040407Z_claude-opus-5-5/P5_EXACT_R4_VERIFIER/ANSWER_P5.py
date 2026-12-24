#!/usr/bin/env python3
"""Exact verifier for Farey sequence theorems T1 (structure), T2 (neighbor),
T3 (count) for orders 1..60. Pure integer arithmetic, stdlib only."""

import sys
from math import gcd


def _is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def euler_phi(m: int) -> int:
    """Euler's totient via trial-division factorization (phi(1) = 1)."""
    if not _is_int(m) or m < 1:
        raise ValueError("euler_phi requires a positive integer")
    result = m
    k = m
    p = 2
    while p * p <= k:
        if k % p == 0:
            while k % p == 0:
                k //= p
            result -= result // p
        p += 1
    if k > 1:
        result -= result // k
    return result


def farey_sequence(n: int) -> list:
    """Farey sequence F_n as sorted reduced (num, den) tuples."""
    if not _is_int(n) or n < 1:
        raise ValueError("farey_sequence requires a positive integer order")
    a, b, c, d = 0, 1, 1, n
    seq = [(a, b)]
    while c <= n:
        k = (n + b) // d
        a, b, c, d = c, d, k * c - a, k * d - b
        seq.append((a, b))
    return seq


def _check_farey_impl(fracs, n):
    if not _is_int(n) or n < 1:
        return False
    if not isinstance(fracs, (list, tuple)):
        return False
    items = []
    for e in fracs:
        if not isinstance(e, (tuple, list)) or len(e) != 2:
            return False
        a, b = e[0], e[1]
        if not _is_int(a) or not _is_int(b):
            return False
        # T1: denominator bound, range [0, 1], reduced form
        if b < 1 or b > n:
            return False
        if a < 0 or a > b:
            return False
        if gcd(a, b) != 1:
            return False
        items.append((a, b))
    if len(items) < 2:
        return False
    if items[0] != (0, 1) or items[-1] != (1, 1):
        return False
    for i in range(len(items) - 1):
        a, b = items[i]
        c, d = items[i + 1]
        # T1: strictly increasing (exact cross-multiplication, b, d > 0)
        if not (a * d < c * b):
            return False
        # T2: neighbor theorem
        if b * c - a * d != 1:
            return False
    # T3: count
    expected = 1
    for m in range(1, n + 1):
        expected += euler_phi(m)
    if len(items) != expected:
        return False
    return True


def check_farey(fracs, n) -> bool:
    """True iff fracs satisfies T1 + T2 + T3 for order n; never raises."""
    try:
        return _check_farey_impl(fracs, n) is True
    except Exception:
        return False


def main() -> int:
    pos_total = 60
    pos_ok = 0
    for n in range(1, pos_total + 1):
        try:
            ok = check_farey(farey_sequence(n), n)
        except Exception:
            ok = False
        if ok:
            pos_ok += 1
        else:
            print("FAILED positive check n=%d" % n)
            return 1

    base = farey_sequence(5)
    if (1, 2) not in base or (1, 3) not in base or (2, 5) not in base:
        print("FAILED base sequence malformed")
        return 1

    nc1 = [(2, 4) if e == (1, 2) else e for e in base]
    nc2 = [e for e in base if e != (1, 2)]
    nc3 = list(base)
    i = nc3.index((1, 3))
    j = nc3.index((2, 5))
    if j != i + 1:
        print("FAILED NC3 entries not adjacent")
        return 1
    nc3[i], nc3[j] = nc3[j], nc3[i]
    nc4 = list(base) + [(1, 6)]

    controls = [("NC1", nc1), ("NC2", nc2), ("NC3", nc3), ("NC4", nc4)]
    neg_ok = 0
    for name, data in controls:
        if data == base:
            print("FAILED %s corruption had no effect" % name)
            return 1
        if check_farey(data, 5):
            print("FAILED %s accepted" % name)
            return 1
        neg_ok += 1

    if pos_ok != 60 or neg_ok != 4:
        print("FAILED counts")
        return 1

    print("POSITIVE %d %d" % (pos_ok, pos_total))
    print("NEGATIVE %d %d" % (neg_ok, len(controls)))
    print("R4_VERIFIER_OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
