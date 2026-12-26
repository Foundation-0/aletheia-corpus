from math import gcd as _gcd


def euler_phi(m: int) -> int:
    if type(m) is not int:
        raise ValueError("m must be an integer")
    if m < 1:
        raise ValueError("m must be positive")
    if m == 1:
        return 1
    result = m
    remaining = m
    factor = 2
    while factor * factor <= remaining:
        if remaining % factor == 0:
            while remaining % factor == 0:
                remaining //= factor
            result -= result // factor
        factor += 1
    if remaining > 1:
        result -= result // remaining
    return result


def farey_sequence(n: int) -> list[tuple[int, int]]:
    if type(n) is not int or n < 1:
        raise ValueError("n must be a positive integer")
    entries: list[tuple[int, int]] = []
    a, b = 0, 1
    c, d = 1, n
    while c <= n:
        entries.append((a, b))
        k = (n + b) // d
        a, b, c, d = c, d, k * c - a, k * d - b
    entries.append((1, 1))
    return entries


def check_farey(fracs, n) -> bool:
    try:
        if type(n) is not int or n < 1:
            return False
        expected_count = 1
        for m in range(1, n + 1):
            expected_count += euler_phi(m)
        entries = list(fracs)
        if len(entries) != expected_count:
            return False
        parsed: list[tuple[int, int]] = []
        for entry in entries:
            if not isinstance(entry, (tuple, list)):
                return False
            if len(entry) != 2:
                return False
            numerator = entry[0]
            denominator = entry[1]
            if type(numerator) is not int or type(denominator) is not int:
                return False
            if denominator < 1 or denominator > n:
                return False
            if numerator < 0 or numerator > denominator:
                return False
            if _gcd(numerator, denominator) != 1:
                return False
            parsed.append((numerator, denominator))
        if len(parsed) < 2:
            return False
        if parsed[0] != (0, 1) or parsed[-1] != (1, 1):
            return False
        for index in range(len(parsed) - 1):
            left_num, left_den = parsed[index]
            right_num, right_den = parsed[index + 1]
            if left_num * right_den >= right_num * left_den:
                return False
            if left_den * right_num - left_num * right_den != 1:
                return False
        return True
    except Exception:
        return False


def main() -> int:
    try:
        positive_passed = 0
        for n in range(1, 61):
            if check_farey(farey_sequence(n), n) is True:
                positive_passed += 1
            else:
                print("FAILED positive check at n=" + str(n))
                return 1
        base = farey_sequence(5)

        nc1 = list(base)
        nc1[nc1.index((1, 2))] = (2, 4)

        nc2 = list(base)
        nc2.remove((1, 2))

        nc3 = list(base)
        index_13 = nc3.index((1, 3))
        index_25 = nc3.index((2, 5))
        nc3[index_13], nc3[index_25] = nc3[index_25], nc3[index_13]

        nc4 = list(base)
        nc4.append((1, 6))

        controls = [nc1, nc2, nc3, nc4]
        negative_rejected = 0
        for control in controls:
            if check_farey(control, 5) is False:
                negative_rejected += 1
            else:
                print("FAILED negative control accepted")
                return 1

        if positive_passed != 60 or negative_rejected != 4:
            print("FAILED result count mismatch")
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
