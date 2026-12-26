"""Exact checks of the Farey sequence theorems for orders 1 through 60."""

import math


def euler_phi(m: int) -> int:
    """Apply the totient product formula once per distinct prime divisor."""
    if type(m) is not int or m < 1:
        raise ValueError("m must be a positive integer")

    result = m
    factor = 2
    while factor * factor <= m:
        if m % factor == 0:
            result -= result // factor
            while m % factor == 0:
                m //= factor
        factor = 3 if factor == 2 else factor + 2
    if m > 1:
        result -= result // m
    return result


def farey_sequence(n: int) -> list[tuple[int, int]]:
    """Generate successive neighbors, starting with 0/1 and 1/n."""
    if type(n) is not int or n < 1:
        raise ValueError("n must be a positive integer")

    a, b, c, d = 0, 1, 1, n
    fracs = [(a, b), (c, d)]
    while c < d:
        # Choose the largest k for which the next denominator k*d - b fits.
        k = (n + b) // d
        a, b, c, d = c, d, k * c - a, k * d - b
        fracs.append((c, d))
    return fracs


def check_farey(fracs, n) -> bool:
    """Check structure, consecutive determinants and the totient count."""
    if type(n) is not int or n < 1:
        return False
    if type(fracs) is not list and type(fracs) is not tuple:
        return False
    # Each totient contributes at least one entry.
    if len(fracs) < n + 1:
        return False

    for index, pair in enumerate(fracs):
        if type(pair) is not tuple or len(pair) != 2:
            return False
        c, d = pair
        if type(c) is not int or type(d) is not int:
            return False
        if not (1 <= d <= n and 0 <= c <= d) or math.gcd(c, d) != 1:
            return False
        if index == 0:
            if pair != (0, 1):
                return False
        elif b * c - a * d != 1:
            # With positive denominators, determinant one also gives a/b < c/d.
            return False
        a, b = c, d

    if fracs[-1] != (1, 1):
        return False
    return len(fracs) == 1 + sum(euler_phi(m) for m in range(1, n + 1))


def main() -> int:
    try:
        for n in range(1, 61):
            if not check_farey(farey_sequence(n), n):
                raise ValueError(f"positive check at order {n}")

        base = farey_sequence(5)
        half = base.index((1, 2))
        nc1 = base.copy()
        nc1[half] = (2, 4)
        nc2 = base.copy()
        del nc2[half]
        nc3 = base.copy()
        i, j = base.index((1, 3)), base.index((2, 5))
        nc3[i], nc3[j] = nc3[j], nc3[i]
        nc4 = base.copy()
        nc4.append((1, 6))

        for number, corrupted in enumerate((nc1, nc2, nc3, nc4), 1):
            if check_farey(corrupted, 5):
                raise ValueError(f"accepted NC{number}")
    except Exception as error:
        print("FAILED", error)
        return 1

    print("POSITIVE 60 60")
    print("NEGATIVE 4 4")
    print("R4_VERIFIER_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
