"""Exact Farey-sequence verifier for orders 1..60.

Stdlib only, deterministic, integer arithmetic throughout.
"""

from fractions import Fraction
from math import gcd


def euler_phi(m: int) -> int:
    """Return Euler's totient of m (phi(1) = 1), exactly."""
    if not isinstance(m, int) or isinstance(m, bool) or m < 1:
        raise ValueError("euler_phi requires a positive integer")
    result = m
    remaining = m
    prime = 2
    while prime * prime <= remaining:
        if remaining % prime == 0:
            while remaining % prime == 0:
                remaining //= prime
            result -= result // prime
        prime += 1
    if remaining > 1:
        result -= result // remaining
    return result


def farey_sequence(n: int) -> list[tuple[int, int]]:
    """Return F_n as reduced (numerator, denominator) integer tuples."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 1:
        raise ValueError("n must be a positive integer")
    entries = []
    for den in range(1, n + 1):
        for num in range(0, den + 1):
            if gcd(num, den) == 1:
                entries.append((num, den))
    entries.sort(key=lambda pair: Fraction(pair[0], pair[1]))
    return entries


def _as_pair(entry):
    """Coerce a sequence entry to an integer pair, or return None."""
    if not isinstance(entry, (tuple, list)):
        return None
    if len(entry) != 2:
        return None
    num, den = entry
    if not isinstance(num, int) or isinstance(num, bool):
        return None
    if not isinstance(den, int) or isinstance(den, bool):
        return None
    return (num, den)


def check_farey(fracs, n) -> bool:
    """Return True iff fracs satisfies T1, T2 and T3 for order n."""
    try:
        if not isinstance(n, int) or isinstance(n, bool) or n < 1:
            return False
        if not isinstance(fracs, (list, tuple)):
            return False
        pairs = []
        for entry in fracs:
            pair = _as_pair(entry)
            if pair is None:
                return False
            pairs.append(pair)
        if len(pairs) == 0:
            return False

        # T1: reduced, denominators in range, fractions in [0, 1], endpoints.
        for num, den in pairs:
            if den < 1 or den > n:
                return False
            if num < 0 or num > den:
                return False
            if gcd(num, den) != 1:
                return False
        if pairs[0] != (0, 1) or pairs[-1] != (1, 1):
            return False

        # T1 strict increase and T2 determinant-one neighbour relation.
        for index in range(1, len(pairs)):
            left_num, left_den = pairs[index - 1]
            right_num, right_den = pairs[index]
            determinant = left_den * right_num - left_num * right_den
            if determinant <= 0:
                return False
            if determinant != 1:
                return False

        # T3: cardinality equals 1 + sum of totients.
        expected = 1
        for order in range(1, n + 1):
            expected += euler_phi(order)
        if len(pairs) != expected:
            return False
        return True
    except Exception:
        return False


def _report_failure(message: str) -> int:
    print("FAILED " + message)
    return 1


def main() -> int:
    positive_total = 60
    positive_passed = 0
    for n in range(1, 61):
        sequence = farey_sequence(n)
        if check_farey(sequence, n):
            positive_passed += 1
        else:
            return _report_failure("positive check n=%d" % n)
    if positive_passed != positive_total:
        return _report_failure("positive count mismatch")

    base = farey_sequence(5)

    nc1 = [(2, 4) if pair == (1, 2) else pair for pair in base]

    nc2 = [pair for pair in base if pair != (1, 2)]

    nc3 = list(base)
    swap_index = nc3.index((1, 3))
    nc3[swap_index], nc3[swap_index + 1] = nc3[swap_index + 1], nc3[swap_index]

    nc4 = list(base)
    nc4.append((1, 6))

    negative_total = 4
    negative_rejected = 0
    for label, corrupted in (
        ("NC1", nc1),
        ("NC2", nc2),
        ("NC3", nc3),
        ("NC4", nc4),
    ):
        if check_farey(corrupted, 5):
            return _report_failure(label + " was accepted")
        negative_rejected += 1
    if negative_rejected != negative_total:
        return _report_failure("negative count mismatch")

    print("POSITIVE %d %d" % (positive_passed, positive_total))
    print("NEGATIVE %d %d" % (negative_rejected, negative_total))
    print("R4_VERIFIER_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
