"""Finite checks on the partition in PROOF.md, separate from the uniform argument."""

from collections import Counter
from math import gcd

from mpmath import iv


def require(ok, witness):
    if not ok:
        raise ArithmeticError(f"Domain check failed at {witness}")


def at_most(value, limit):
    cap = iv.mpf(limit)
    if value.b <= cap.a:
        return True
    require(value.a > cap.b, ("overlapping endpoints", value, cap))
    return False


def classify(n, c, j, kappa):
    if not at_most(c * kappa ** 2, 42):
        return "2A"
    require((c * kappa ** 2).b < 42, (n, c, j))
    d = gcd(c, j)
    q = c // d
    if at_most(c * q * kappa, ".90"):
        return "2C"
    if d >= 2 and (q == 1 or at_most(q ** 2 * kappa, 2)):
        return "G2"
    require(q >= 2 and (q ** 2 * kappa).a > (iv.mpf(".88").b if d == 1 else 2), (n, c, j))
    # An inner G3 witness has 1 <= r <= c/10 and |rj-cp| <= sqrt(c/10) < c/2.
    # Thus the nearest integer to rj/c is the only possible p.
    for r in range(1, c // 10 + 1):
        p = (2 * r * j + c) // (2 * c)
        det = r * j - c * p
        if det == 0 or gcd(r, p) != 1 or 10 * r * det ** 2 > c:
            continue
        if (at_most(r * kappa, ".45") and at_most(r ** 3 * c * kappa ** 2, 60)
                and at_most(45 * det ** 4 / (c ** 3 * r * kappa ** 2), 1)):
            return "G3"
    return "G1"


def main():
    iv.dps = 50
    for c, j in ((21, 22), (20, 21)):
        n = 84
        a1 = min(c + j, n - c - j)
        h = 2 if c % 2 else 3
        # Clear the denominators in (2c+h)/(2n) <= 1/3 + [c even]/(6n).
        bound = 2 * n + (c % 2 == 0)
        require(3 * (c + a1) > bound, ("old midpoint", n, c, j))
        require(c + h <= a1 and 3 * (2 * c + h) <= bound, ("shortened midpoint", n, c, j))
    # G1 uses the frequency divided by gcd(c,j) to test for zero shifts.
    c, j, r, k = 4, 6, 3, 4
    d = gcd(c, j)
    q, freq = c // d, abs(r * j - k * c)
    require(freq % q == 0 and (freq // d) % q != 0 and 2 * (r % q) == q,
            ("normalized frequency", c, j, r, k))

    # One Part B point of the G1 script has an inner G3 witness.
    n, c, j = 3398, 20, 21
    kappa = 2 * iv.pi * iv.sin(j * iv.pi / n) * iv.sin((j+c) * iv.pi / n) / iv.sin(c * iv.pi / n)
    require(classify(n, c, j, kappa) == "G3", ("overlap example", n, c, j))

    # For q=1 and even c the center and three symmetric pairs already
    # force M_1^+ > d at the smallest root modulus. The saddle is inside.
    n, c, j = 500, 2, 4
    sine = [iv.sin(k * iv.pi / n) for k in range(7)]
    kappa = 2 * iv.pi * sine[j] * sine[j+c] / sine[c]
    s = sine[j] / sine[j+c]
    require(classify(n, c, j, kappa) == "G2" and kappa.b < iv.mpf("2.5").a, ("G2", n, c, j))
    loss = 2 * iv.pi**2 * s / (n * (1-s)**2)
    mass = iv.mpf(".5") + 2 * sum(1 / (1 + iv.exp(loss * k**2)) for k in range(1, 4))
    require(loss.b < iv.mpf(".245").a and mass.a > c, ("interior saddle", loss, mass))
    print("Normalized shift, G1/G3 diagnostic and interior G2 saddle checks passed.")

    counts = Counter()
    for n in range(132, 301, 2):
        sine = [iv.sin(iv.pi * k / n) for k in range(n)]
        for c in range(2, (n - 3) // 3 + 1):
            for j in range(c + 1, (n - c - 1) // 2 + 1):
                kappa = 2 * iv.pi * sine[j] * sine[j + c] / sine[c]
                if kappa.a >= iv.mpf("2.5").b:
                    # The product of the two sines increases while 2j+c < n.
                    break
                require(kappa.b < iv.mpf("2.5").a, (n, c, j))
                counts[classify(n, c, j, kappa)] += 1
    print("Regime 2, even n from 132 through 300", sum(counts.values()), dict(sorted(counts.items())))
    require(sum(counts.values()) == 3012, counts)
    print("Both midpoint regressions and the finite partition check passed.")


if __name__ == "__main__":
    main()
