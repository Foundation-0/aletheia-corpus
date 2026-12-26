import math
import sys


def euler_phi(m: int) -> int:
    if type(m) is not int or m < 1:
        raise ValueError("m must be a positive integer")
    result = m
    x = m
    if x % 2 == 0:
        while x % 2 == 0:
            x //= 2
        result -= result // 2
    p = 3
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            result -= result // p
        p += 2
    if x > 1:
        result -= result // x
    return result


def farey_sequence(n: int) -> list[tuple[int, int]]:
    if type(n) is not int or n < 1:
        raise ValueError("n must be a positive integer")
    a, b = 0, 1
    c, d = 1, n
    seq = [(a, b)]
    while c <= n:
        seq.append((c, d))
        k = (n + b) // d
        a, b, c, d = c, d, k * c - a, k * d - b
    return seq


def check_farey(fracs, n) -> bool:
    if type(n) is not int or n < 1:
        return False
    if isinstance(fracs, (str, bytes, bytearray)):
        return False
    try:
        entries = list(fracs)
    except Exception:
        return False
    try:
        expected_count = 1
        for m in range(1, n + 1):
            expected_count += euler_phi(m)
        if len(entries) != expected_count or len(entries) < 2:
            return False
        parsed = []
        for entry in entries:
            if not isinstance(entry, tuple) or len(entry) != 2:
                return False
            a, b = entry
            if type(a) is not int or type(b) is not int:
                return False
            if b < 1 or b > n:
                return False
            if a < 0 or a > b:
                return False
            if math.gcd(a, b) != 1:
                return False
            parsed.append((a, b))
        if parsed[0] != (0, 1) or parsed[-1] != (1, 1):
            return False
        for i in range(len(parsed) - 1):
            a, b = parsed[i]
            c, d = parsed[i + 1]
            if b * c - a * d != 1:
                return False
        return True
    except Exception:
        return False


def main() -> int:
    try:
        positive_total = 60
        positive_passed = 0
        for n in range(1, 61):
            if check_farey(farey_sequence(n), n):
                positive_passed += 1
        if positive_passed != positive_total:
            sys.stdout.write("FAILED positive checks passed %d of 60\n" % positive_passed)
            return 1

        base = farey_sequence(5)
        if not check_farey(base, 5):
            sys.stdout.write("FAILED base Farey(5) rejected\n")
            return 1

        neg = []
        if (1, 2) not in base:
            sys.stdout.write("FAILED missing (1, 2) in Farey(5)\n")
            return 1
        i_half = base.index((1, 2))
        nc1 = list(base)
        nc1[i_half] = (2, 4)
        neg.append(nc1)

        nc2 = list(base)
        del nc2[i_half]
        neg.append(nc2)

        if (1, 3) not in base or (2, 5) not in base:
            sys.stdout.write("FAILED missing swap entries in Farey(5)\n")
            return 1
        i3 = base.index((1, 3))
        i25 = base.index((2, 5))
        if i25 != i3 + 1:
            sys.stdout.write("FAILED swap entries not adjacent\n")
            return 1
        nc3 = list(base)
        nc3[i3], nc3[i25] = nc3[i25], nc3[i3]
        neg.append(nc3)

        nc4 = list(base)
        nc4.append((1, 6))
        neg.append(nc4)

        negative_total = 4
        negative_rejected = 0
        for corrupted in neg:
            if not check_farey(corrupted, 5):
                negative_rejected += 1
        if negative_rejected != negative_total:
            sys.stdout.write("FAILED negative controls rejected %d of 4\n" % negative_rejected)
            return 1

        sys.stdout.write("POSITIVE 60 60\n")
        sys.stdout.write("NEGATIVE 4 4\n")
        sys.stdout.write("R4_VERIFIER_OK\n")
        return 0
    except Exception as exc:
        sys.stdout.write("FAILED unexpected error: %s\n" % type(exc).__name__)
        return 1


if __name__ == "__main__":
    sys.exit(main())
