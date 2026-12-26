"""Exact Farey sequence verifier. Integer arithmetic only, no imports needed."""

from __future__ import annotations


def _is_int(x) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def euler_phi(m: int) -> int:
    if not _is_int(m):
        raise ValueError("euler_phi expects an int")
    if m <= 0:
        return 0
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
    if not _is_int(n):
        raise ValueError("farey_sequence expects an int order")
    if n < 1:
        return []
    # lcm(1..n) gives an exact integer sort key: a * (lcm // b) == (a / b) * lcm
    modulus = 1
    for k in range(2, n + 1):
        modulus = modulus * k // _gcd(modulus, k)
    keyed = []
    for b in range(1, n + 1):
        step = modulus // b
        for a in range(0, b + 1):
            if _gcd(a, b) == 1:
                keyed.append((a * step, a, b))
    keyed.sort()
    return [(a, b) for (_, a, b) in keyed]


def check_farey(fracs, n) -> bool:
    try:
        if not _is_int(n):
            return False
        if n < 1:
            return False
        if not isinstance(fracs, (list, tuple)):
            return False
        items = list(fracs)
        if len(items) < 2:
            return False
        parsed = []
        for entry in items:
            if not isinstance(entry, (list, tuple)):
                return False
            if len(entry) != 2:
                return False
            a = entry[0]
            b = entry[1]
            if not _is_int(a) or not _is_int(b):
                return False
            parsed.append((a, b))
        if parsed[0] != (0, 1):
            return False
        if parsed[-1] != (1, 1):
            return False
        # |F_n| = 1 + sum(phi(m)) >= n + 1, so this short-circuits absurd orders
        if len(parsed) < n + 1:
            return False
        expected = 1
        for m in range(1, n + 1):
            expected += euler_phi(m)
        if len(parsed) != expected:
            return False
        prev_a = 0
        prev_b = 1
        first = True
        for a, b in parsed:
            if b < 1 or b > n:
                return False
            if a < 0 or a > b:
                return False
            if _gcd(a, b) != 1:
                return False
            if not first:
                # strict increase via exact cross multiplication
                if prev_a * b >= a * prev_b:
                    return False
                # neighbor theorem: b*c - a*d == 1 for consecutive a/b, c/d
                if prev_b * a - prev_a * b != 1:
                    return False
            first = False
            prev_a = a
            prev_b = b
        return True
    except Exception:
        return False


def main() -> int:
    try:
        positive = 0
        for n in range(1, 61):
            if check_farey(farey_sequence(n), n) is True:
                positive += 1
        if positive != 60:
            print("FAILED positive %d of 60" % positive)
            return 1
        base = farey_sequence(5)
        nc1 = []
        for entry in base:
            if entry == (1, 2):
                nc1.append((2, 4))
            else:
                nc1.append(entry)
        nc2 = []
        for entry in base:
            if entry != (1, 2):
                nc2.append(entry)
        idx = base.index((1, 3))
        if idx + 1 >= len(base) or base[idx + 1] != (2, 5):
            print("FAILED setup")
            return 1
        nc3 = list(base)
        nc3[idx], nc3[idx + 1] = nc3[idx + 1], nc3[idx]
        nc4 = list(base)
        nc4.append((1, 6))
        negative = 0
        for corrupted in (nc1, nc2, nc3, nc4):
            if check_farey(corrupted, 5) is False:
                negative += 1
        if negative != 4:
            print("FAILED negative %d of 4" % negative)
            return 1
        print("POSITIVE 60 60")
        print("NEGATIVE 4 4")
        print("R4_VERIFIER_OK")
        return 0
    except Exception as exc:
        print("FAILED " + type(exc).__name__)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
