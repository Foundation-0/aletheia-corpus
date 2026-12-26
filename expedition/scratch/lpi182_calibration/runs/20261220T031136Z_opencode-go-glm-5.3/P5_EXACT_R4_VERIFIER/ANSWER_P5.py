"""EXACT R4 verifier for the Farey theorems T1, T2, T3 over orders 1 to 60.

F_n is the Farey sequence of order n: the strictly increasing sequence of
fully reduced fractions a/b in [0, 1] with 1 <= b <= n, including 0/1 and
1/1.  The three theorems verified for every integer n with 1 <= n <= 60:

  T1 (structure): every entry (a, b) has gcd(a, b) == 1 and 1 <= b <= n;
      the entries are strictly increasing; the first entry is 0/1 and the
      last entry is 1/1.
  T2 (neighbor): any two consecutive entries a/b < c/d of F_n satisfy
      b*c - a*d == 1.
  T3 (count): |F_n| == 1 + the sum of euler_phi(m) for m from 1 to n,
      where euler_phi is Euler's totient and euler_phi(1) == 1.

Contract notes, honored by this single standard-library file:

  * Deterministic, pure ASCII, no file, network, or environment access;
    importing this module is silent and side effect free (all real work
    happens inside main(), behind the __main__ guard at the bottom).
  * Exact integer arithmetic everywhere: Euclid gcd, trial-division
    totient, and fractions.Fraction used purely as an exact sort key.
    Every numeric literal in this file is an int.
  * Every verification is explicit if/raise control flow (public API) or
    if/return-False screening (defensive rejection of malformed input).
"""

from __future__ import annotations

import fractions

_POSITIVE_ORDERS = 60
_CONTROL_ORDER = 5
_CONTROL_COUNT = 4


def _gcd(x: int, y: int) -> int:
    """Exact Euclidean greatest common divisor of two integers."""
    if x < 0:
        x = -x
    if y < 0:
        y = -y
    while y:
        x, y = y, x % y
    return x


def _is_int(value) -> bool:
    """True only for a genuine int; bool is deliberately excluded."""
    return isinstance(value, int) and not isinstance(value, bool)


def euler_phi(m: int) -> int:
    """Euler's totient of m, exact, for an integer m with m >= 1.

    Trial-division factorization with integer arithmetic only;
    euler_phi(1) == 1.
    """
    if not _is_int(m) or m < 1:
        raise ValueError("euler_phi requires an integer m with m >= 1")
    result = m
    remaining = m
    p = 2
    while p * p <= remaining:
        if remaining % p == 0:
            while remaining % p == 0:
                remaining //= p
            result -= result // p
        p += 1
    if remaining > 1:
        result -= result // remaining
    return result


def _expected_size(n: int) -> int:
    """1 + the sum of euler_phi(m) for m from 1 to n (theorem T3)."""
    total = 1
    for m in range(1, n + 1):
        total += euler_phi(m)
    return total


def farey_sequence(n: int) -> list[tuple[int, int]]:
    """Farey sequence F_n as reduced (num, den) int tuples, sorted.

    Brute-force scan of every pair (num, den) with 1 <= den <= n and
    0 <= num <= den, keeping exactly the reduced pairs, then one exact
    sort with fractions.Fraction as the key.  The result starts with
    (0, 1) and ends with (1, 1).
    """
    if not _is_int(n) or n < 1:
        raise ValueError("farey_sequence requires an integer n with n >= 1")
    entries: list[tuple[int, int]] = []
    for den in range(1, n + 1):
        for num in range(0, den + 1):
            if _gcd(num, den) == 1:
                entries.append((num, den))
    entries.sort(key=lambda pair: fractions.Fraction(pair[0], pair[1]))
    return entries


def check_farey(fracs: list[tuple[int, int]], n: int) -> bool:
    """True iff fracs satisfies theorems T1 + T2 + T3 for order n.

    T1: fracs is a list or tuple of two-int pairs (each pair a tuple or
        list), strictly increasing as exact rationals, each pair reduced
        with 1 <= den <= n and 0 <= num <= den, first pair (0, 1) and
        last pair (1, 1).
    T2: every adjacent pair a/b < c/d has b*c - a*d == 1.
    T3: the entry count equals 1 + the sum of euler_phi(m) for m from
        1 to n.

    Malformed input of any kind is rejected by returning False; this
    function never raises on bad data.
    """
    try:
        if not _is_int(n) or n < 1:
            return False
        if not isinstance(fracs, (list, tuple)):
            return False
        size = len(fracs)
        if size != _expected_size(n):
            return False
        prev_num = 0
        prev_den = 0
        for index in range(size):
            entry = fracs[index]
            if not isinstance(entry, (tuple, list)):
                return False
            if len(entry) != 2:
                return False
            num = entry[0]
            den = entry[1]
            if not _is_int(num) or not _is_int(den):
                return False
            if den < 1 or den > n:
                return False
            if num < 0 or num > den:
                return False
            if _gcd(num, den) != 1:
                return False
            if index == 0:
                if num != 0 or den != 1:
                    return False
            else:
                if prev_den * num - prev_num * den != 1:
                    return False
                if prev_num * den >= num * prev_den:
                    return False
            prev_num = num
            prev_den = den
        if prev_num != 1 or prev_den != 1:
            return False
        return True
    except Exception:
        return False


def _find_index(entries: list[tuple[int, int]], target: tuple[int, int]) -> int:
    """Index of the first entry equal to target, or -1 if absent."""
    for index in range(len(entries)):
        if entries[index] == target:
            return index
    return -1


def _negative_controls(base: list[tuple[int, int]]) -> list[list[tuple[int, int]]]:
    """Four corrupted copies of F_5, or None if they cannot be built.

    NC1 replaces the entry (1, 2) with the unreduced entry (2, 4).
    NC2 drops the entry (1, 2).
    NC3 swaps the two adjacent entries (1, 3) and (2, 5).
    NC4 appends the entry (1, 6), whose denominator exceeds the order.
    """
    half = _find_index(base, (1, 2))
    third = _find_index(base, (1, 3))
    two_fifths = _find_index(base, (2, 5))
    if half < 0 or third < 0 or two_fifths < 0:
        return None
    if abs(third - two_fifths) != 1:
        return None
    nc1 = list(base)
    nc1[half] = (2, 4)
    nc2 = list(base)
    del nc2[half]
    nc3 = list(base)
    nc3[third] = (2, 5)
    nc3[two_fifths] = (1, 3)
    nc4 = list(base)
    nc4.append((1, 6))
    return [nc1, nc2, nc3, nc4]


def main() -> int:
    """Run the 60 positive checks and the 4 negative controls.

    Positive: check_farey(farey_sequence(n), n) must hold for every n
    from 1 to 60.  Negative: the four specific corrupted copies of
    farey_sequence(5) built by _negative_controls must all be rejected
    by check_farey.

    Returns 0 on full success, after printing the three fixed report
    lines; any failure prints a line starting with FAILED and returns
    a nonzero code.
    """
    try:
        positive_ok = 0
        for n in range(1, _POSITIVE_ORDERS + 1):
            if check_farey(farey_sequence(n), n):
                positive_ok += 1
        if positive_ok != _POSITIVE_ORDERS:
            print("FAILED positive checks: passed "
                  + str(positive_ok) + " of " + str(_POSITIVE_ORDERS))
            return 1
        base = farey_sequence(_CONTROL_ORDER)
        controls = _negative_controls(base)
        if controls is None:
            print("FAILED negative controls: construction was impossible")
            return 1
        rejected = 0
        for corrupted in controls:
            if not check_farey(corrupted, _CONTROL_ORDER):
                rejected += 1
        if rejected != _CONTROL_COUNT:
            print("FAILED negative controls: rejected "
                  + str(rejected) + " of " + str(_CONTROL_COUNT))
            return 1
        print("POSITIVE 60 60")
        print("NEGATIVE 4 4")
        print("R4_VERIFIER_OK")
        return 0
    except Exception:
        print("FAILED unexpected internal error")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
