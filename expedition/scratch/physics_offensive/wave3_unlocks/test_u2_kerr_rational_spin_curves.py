"""Exact extremal census and rational-spin classification for unscaled alpha."""

from fractions import Fraction as Q
from itertools import permutations
import json
from math import isqrt, prod


def verify():
    checks = 0

    def check(condition, description):
        nonlocal checks
        if not condition:
            raise ValueError(description)
        checks += 1

    def polynomial(n, m, t, x):
        return x**3 - 2*n*n*x + n*n*m*t

    signed_permutations = [
        (perm, (-1)**sum(perm[i] > perm[j] for i in range(5) for j in range(i+1, 5)))
        for perm in permutations(range(5))
    ]

    def discriminant_resultant(n, m):
        a, b = -2*n*n, n*n*m
        sylvester = [[1, 0, a, b, 0], [0, 1, 0, a, b],
                     [3, 0, a, 0, 0], [0, 3, 0, a, 0], [0, 0, 3, 0, a]]
        return -sum(sign*prod(sylvester[i][col] for i, col in enumerate(perm))
                    for perm, sign in signed_permutations)

    def certify_factor(n, m, t, r, b):
        check(b == r*r - 2*n*n and -r*b == n*n*m*t, "coefficient comparison")
        for x in (-2*n, -n, 0, 1, n, 2*n):
            check(polynomial(n, m, t, x) == (x-r)*(x*x+r*x+b), "factor recomposition")

    def squarefree(value):
        radicand = 1
        divisor = 2
        while divisor*divisor <= value:
            exponent = 0
            while value % divisor == 0:
                exponent += 1
                value //= divisor
            if exponent % 2:
                radicand *= divisor
            divisor += 1
        return radicand*value

    extremal = []
    witnesses = []
    for n in range(1, 31):
        for m in range(1, n + 1):
            # Monicity makes every rational root integral. All roots are in (-2n,2n).
            root_list = [r for r in range(-2*n + 1, 2*n) if polynomial(n, m, 1, r) == 0]
            delta = n**4*(32*n*n - 27*m*m)
            check(delta == discriminant_resultant(n, m), "Sylvester resultant")
            check(delta > 0 and isqrt(delta)**2 != delta, "positive nonsquare discriminant")
            check(len(root_list) <= 1, "nonsquare discriminant excludes complete splitting")
            row = {"n": n, "m": m, "discriminant": delta, "rational_roots": root_list}
            if root_list:
                r = root_list[0]
                b = r*r - 2*n*n
                certify_factor(n, m, 1, r, b)
                quadratic_discriminant = r*r - 4*b
                check(delta == ((3*r*r - 2*n*n)**2)*quadratic_discriminant, "factor discriminant")
                row.update(quadratic=[1, r, b],
                           splitting_field=f"Q(sqrt({squarefree(quadratic_discriminant)}))")
                if (n, m) != (1, 1):
                    witnesses.append([n, m, r])
            else:
                row.update(splitting_field="Q(alpha, sqrt(discriminant))", galois_group="S3")
            extremal.append(row)

    rational_spins = []
    for n in range(1, 31):
        for b in (-1, 1):
            square = 2*n*n + b
            r = -b*isqrt(square)
            if r*r != square:
                continue
            for m in range(1, n+1):
                t = Q(-r*b, n*n*m)
                if not 0 < t < 1:
                    continue
                chi = 2*t/(1+t*t)
                s = (1-t*t)/(1+t*t)
                check(chi*chi+s*s == 1 and chi/(1+s) == t, "spin parametrisation")
                certify_factor(n, m, t, r, b)
                discriminant = r*r - 4*b
                check(discriminant > 0 and isqrt(discriminant)**2 != discriminant, "minimal quadratic")
                # The smaller positive quadratic root is below 1.
                check((r+b+1 < 0) if b == 1 else (r+b+1 > 0), "quadratic signs at 0 and 1")
                if b == 1:
                    check(n >= 2, "1 lies below n sqrt(2/3)")
                else:
                    # At positive r the quadratic has only one positive root, and r is upper.
                    check(3*r*r > 2*n*n, "rational root lies above fold")
                rational_spins.append({"n": n, "m": m, "t": str(t), "chi": str(chi),
                                       "horizon_radical": str(s), "quadratic": [1, r, b],
                                       "rational_root": r, "norm": b})
    check(len(extremal) == 465, "extremal scope")
    check(any(row["n"] == 2 and row["m"] == 1 and row["t"] == "3/4"
              for row in rational_spins), "subextremal counterexample")
    return {
        "verdict": "FALSIFIED", "checks": checks, "extremal": extremal,
        "extremal_other_rational_roots": witnesses,
        "rational_spin_units_through_n30": rational_spins,
        "all_rational_spin_units": "b=+/-1, r=-b sqrt(2n^2+b) integral, t=|r|/(n^2 m)",
    }


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True))
