"""Exact integer verifier for the Farey-sequence theorems (orders 1..60)."""

from fractions import Fraction
from math import gcd


def _is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def _valid_order(n):
    return _is_int(n) and n >= 1


def _normalize(fracs, n):
    """Return a list of (a, b) int tuples, or None on any structural defect."""
    if not isinstance(fracs, (list, tuple)):
        return None
    pairs = []
    for item in fracs:
        if not isinstance(item, (tuple, list)):
            return None
        if len(item) != 2:
            return None
        a, b = item
        if not _is_int(a) or not _is_int(b):
            return None
        # T1: reduced, 1 <= b <= n, and the fraction lies in [0, 1].
        if gcd(a, b) != 1:
            return None
        if not (1 <= b <= n):
            return None
        if not (0 <= a <= b):
            return None
        pairs.append((a, b))
    return pairs


def euler_phi(m: int) -> int:
    if not _is_int(m) or m < 1:
        raise ValueError("m must be a positive integer")
    result = m
    x = m
    p = 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            result -= result // p
        p += 1
    if x > 1:
        result -= result // x
    return result


def farey_sequence(n: int) -> list[tuple[int, int]]:
    if not _valid_order(n):
        raise ValueError("n must be a positive integer")
    seen = set()
    for b in range(1, n + 1):
        for a in range(0, b + 1):
            if gcd(a, b) == 1:
                seen.add(Fraction(a, b))
    ordered = sorted(seen)
    return [(f.numerator, f.denominator) for f in ordered]


def check_farey(fracs, n) -> bool:
    try:
        if not _valid_order(n):
            return False
        pairs = _normalize(fracs, n)
        if pairs is None:
            return False
        length = len(pairs)
        if length == 0:
            return False
        # T1: first entry 0/1, last entry 1/1, strictly increasing.
        if pairs[0] != (0, 1):
            return False
        if pairs[-1] != (1, 1):
            return False
        for i in range(length - 1):
            a, b = pairs[i]
            c, d = pairs[i + 1]
            if not (a * d < c * b):
                return False
            # T2: neighbor theorem.
            if b * c - a * d != 1:
                return False
        # T3: count.
        expected = 1
        for m in range(1, n + 1):
            expected += euler_phi(m)
        if length != expected:
            return False
        return True
    except Exception:
        return False


def _make_negatives(base):
    """Four corrupted copies of the order-5 sequence."""
    out = []
    # NC1: replace (1, 2) by the unreduced (2, 4).
    c1 = list(base)
    c1[c1.index((1, 2))] = (2, 4)
    out.append(c1)
    # NC2: drop (1, 2).
    c2 = list(base)
    c2.remove((1, 2))
    out.append(c2)
    # NC3: swap the adjacent entries (1, 3) and (2, 5).
    c3 = list(base)
    i = c3.index((1, 3))
    j = c3.index((2, 5))
    c3[i], c3[j] = c3[j], c3[i]
    out.append(c3)
    # NC4: append an entry whose denominator exceeds the order.
    c4 = list(base) + [(1, 6)]
    out.append(c4)
    return out


def main() -> int:
    try:
        passed = 0
        for n in range(1, 61):
            if check_farey(farey_sequence(n), n):
                passed += 1
        if passed != 60:
            print("FAILED positive " + str(passed))
            return 1
        negatives = _make_negatives(farey_sequence(5))
        rejected = 0
        for lst in negatives:
            if not check_farey(lst, 5):
                rejected += 1
        if rejected != 4:
            print("FAILED negative " + str(rejected))
            return 1
        print("POSITIVE 60 60")
        print("NEGATIVE 4 4")
        print("R4_VERIFIER_OK")
        return 0
    except Exception:
        print("FAILED exception")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
