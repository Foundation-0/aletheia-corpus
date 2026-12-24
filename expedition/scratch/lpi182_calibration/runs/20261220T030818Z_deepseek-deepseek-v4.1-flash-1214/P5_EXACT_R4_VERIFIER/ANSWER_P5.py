import sys
from math import gcd


def euler_phi(m):
    if isinstance(m, bool) or not isinstance(m, int):
        raise ValueError("order must be an integer")
    if m < 1:
        raise ValueError("order must be at least 1")
    result = m
    remaining = m
    p = 2
    while p * p <= remaining:
        if remaining % p == 0:
            while remaining % p == 0:
                remaining = remaining // p
            result = result - result // p
        p = p + 1
    if remaining > 1:
        result = result - result // remaining
    return result


def farey_sequence(n):
    if isinstance(n, bool) or not isinstance(n, int):
        raise ValueError("order must be an integer")
    if n < 1:
        raise ValueError("order must be at least 1")
    seq = []
    a = 0
    b = 1
    c = 1
    d = n
    seq.append((a, b))
    while c <= n:
        seq.append((c, d))
        k = (n + b) // d
        a, b, c, d = c, d, k * c - a, k * d - b
    return seq


def _is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def _looks_like_entry(entry):
    if not isinstance(entry, (tuple, list)):
        return False
    if len(entry) != 2:
        return False
    return _is_int(entry[0]) and _is_int(entry[1])


def check_farey(fracs, n):
    try:
        if isinstance(n, bool) or not isinstance(n, int):
            return False
        if n < 1:
            return False
        if not isinstance(fracs, (list, tuple)):
            return False
        count = len(fracs)
        if count < 2:
            return False
        parsed = []
        for entry in fracs:
            if not _looks_like_entry(entry):
                return False
            parsed.append((entry[0], entry[1]))
        first = parsed[0]
        last = parsed[count - 1]
        if first[0] != 0 or first[1] != 1:
            return False
        if last[0] != 1 or last[1] != 1:
            return False
        prev_a = 0
        prev_b = 0
        have_prev = False
        for a, b in parsed:
            if b < 1 or b > n:
                return False
            if a < 0 or a > b:
                return False
            if gcd(a, b) != 1:
                return False
            if have_prev:
                if prev_a * b >= a * prev_b:
                    return False
                if prev_b * a - prev_a * b != 1:
                    return False
            prev_a = a
            prev_b = b
            have_prev = True
        expected = 1
        m = 1
        while m <= n:
            expected = expected + euler_phi(m)
            m = m + 1
        if count != expected:
            return False
        return True
    except Exception:
        return False


def _find_index(fracs, target):
    idx = 0
    while idx < len(fracs):
        if fracs[idx] == target:
            return idx
        idx = idx + 1
    return -1


def _negative_controls():
    base = farey_sequence(5)
    rejected = 0

    idx = _find_index(base, (1, 2))
    if idx < 0:
        return -1
    nc1 = list(base)
    nc1[idx] = (2, 4)
    if check_farey(nc1, 5):
        return -1
    rejected = rejected + 1

    idx = _find_index(base, (1, 2))
    if idx < 0:
        return -1
    nc2 = list(base)
    del nc2[idx]
    if check_farey(nc2, 5):
        return -1
    rejected = rejected + 1

    idx_a = _find_index(base, (1, 3))
    idx_b = _find_index(base, (2, 5))
    if idx_a < 0 or idx_b < 0:
        return -1
    nc3 = list(base)
    nc3[idx_a], nc3[idx_b] = nc3[idx_b], nc3[idx_a]
    if check_farey(nc3, 5):
        return -1
    rejected = rejected + 1

    nc4 = list(base)
    nc4.append((1, 6))
    if check_farey(nc4, 5):
        return -1
    rejected = rejected + 1

    return rejected


def main():
    positive_total = 60
    positive_passed = 0
    n = 1
    while n <= positive_total:
        seq = farey_sequence(n)
        if check_farey(seq, n):
            positive_passed = positive_passed + 1
        else:
            print("FAILED positive check at n=" + str(n))
            return 1
        n = n + 1
    if positive_passed != positive_total:
        print("FAILED positive count")
        return 1

    negative_passed = _negative_controls()
    if negative_passed != 4:
        print("FAILED negative controls")
        return 1

    print("POSITIVE 60 60")
    print("NEGATIVE 4 4")
    print("R4_VERIFIER_OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
