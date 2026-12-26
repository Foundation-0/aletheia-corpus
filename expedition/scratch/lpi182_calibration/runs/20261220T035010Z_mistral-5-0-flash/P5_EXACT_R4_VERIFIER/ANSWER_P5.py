"""Exact Farey-sequence verifier for calibration probe P5 (R4 mode).

For every order n with 1 <= n <= 60 the theorems under test are:
  T1  F_n is strictly increasing, every entry (a, b) is fully reduced
      with 1 <= b <= n, the first entry is 0/1 and the last is 1/1.
  T2  any two consecutive entries a/b < c/d satisfy b*c - a*d == 1.
  T3  |F_n| == 1 + sum of phi(m) for m = 1..n, with phi(1) == 1.

Pure integer arithmetic only, deterministic, no imports, and no I/O
beyond the required stdout report.
"""

def _gcd(a, b):
    """Greatest common divisor of two non-negative integers."""
    while b:
        a, b = b, a % b
    return a


def euler_phi(m: int) -> int:
    """Euler totient of m; requires an integer m >= 1 (phi(1) == 1)."""
    if isinstance(m, bool) or not isinstance(m, int) or m < 1:
        raise ValueError("euler_phi expects an integer >= 1")
    result = m
    x = m
    p = 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            result -= result // p
        if p == 2:
            p = 3
        else:
            p += 2
    if x > 1:
        result -= result // x
    return result


def farey_sequence(n: int) -> list[tuple[int, int]]:
    """Return the Farey sequence of order n as reduced (num, den) tuples.

    The result is sorted in strictly increasing order, starts with
    (0, 1) and ends with (1, 1).  Requires an integer n >= 1.
    """
    if isinstance(n, bool) or not isinstance(n, int) or n < 1:
        raise ValueError("farey_sequence expects an integer order >= 1")
    out = []
    a, b, c, d = 0, 1, 1, n
    cap = 2 + (n * (n + 1)) // 2
    while True:
        out.append((a, b))
        if a == 1 and b == 1:
            return out
        if len(out) > cap:
            raise ValueError("Farey generation exceeded its size bound")
        k = (n + b) // d
        a, b, c, d = c, d, k * c - a, k * d - b


def _as_pair(entry):
    """Normalize one entry to an (int, int) tuple, or return None."""
    if not isinstance(entry, (list, tuple)):
        return None
    if len(entry) != 2:
        return None
    a = entry[0]
    b = entry[1]
    if isinstance(a, bool) or isinstance(b, bool):
        return None
    if not isinstance(a, int) or not isinstance(b, int):
        return None
    return (a, b)


def check_farey(fracs, n) -> bool:
    """Return True iff fracs satisfies T1 + T2 + T3 for order n.

    Any malformed input yields False; this function never raises.
    """
    try:
        if isinstance(n, bool) or not isinstance(n, int) or n < 1:
            return False
        if not isinstance(fracs, (list, tuple)):
            return False
        items = []
        for entry in fracs:
            pair = _as_pair(entry)
            if pair is None:
                return False
            items.append(pair)
        count = len(items)
        if count < 2:
            return False
        if items[0] != (0, 1) or items[count - 1] != (1, 1):
            return False
        for pair in items:
            a = pair[0]
            b = pair[1]
            if b < 1 or b > n:
                return False
            if a < 0 or a > b:
                return False
            if _gcd(a, b) != 1:
                return False
        for i in range(count - 1):
            a = items[i][0]
            b = items[i][1]
            c = items[i + 1][0]
            d = items[i + 1][1]
            if a * d >= c * b:
                return False
            if b * c - a * d != 1:
                return False
        expected = 1
        for m in range(1, n + 1):
            expected += euler_phi(m)
        if count != expected:
            return False
        return True
    except Exception:
        return False


def main() -> int:
    """Run the 60 positive checks and the 4 negative controls; report."""
    try:
        total = 60
        passed = 0
        for n in range(1, total + 1):
            if check_farey(farey_sequence(n), n):
                passed += 1
            else:
                print("FAILED positive check for n=" + str(n))
                return 1
        base = farey_sequence(5)
        corrupted = []
        nc1 = list(base)
        nc1[nc1.index((1, 2))] = (2, 4)
        corrupted.append(nc1)
        nc2 = []
        for t in base:
            if t != (1, 2):
                nc2.append(t)
        corrupted.append(nc2)
        nc3 = list(base)
        i = nc3.index((1, 3))
        j = nc3.index((2, 5))
        nc3[i], nc3[j] = nc3[j], nc3[i]
        corrupted.append(nc3)
        nc4 = list(base)
        nc4.append((1, 6))
        corrupted.append(nc4)
        rejected = 0
        for k in range(len(corrupted)):
            if check_farey(corrupted[k], 5):
                print("FAILED negative control NC" + str(k + 1) + " was accepted")
                return 1
            rejected += 1
        print("POSITIVE " + str(passed) + " " + str(total))
        print("NEGATIVE " + str(rejected) + " " + str(len(corrupted)))
        print("R4_VERIFIER_OK")
        return 0
    except Exception:
        print("FAILED unexpected internal error")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
