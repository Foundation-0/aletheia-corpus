"""Compare the exact Pell defect and AeST cliff valuations."""

from fractions import Fraction as Q
from itertools import groupby
import json


def valuation(value, prime):
    value = Q(value)
    if not value:
        raise ValueError("zero requires infinite valuation")

    def order(integer):
        count = 0
        while integer % prime == 0:
            integer //= prime
            count += 1
        return count

    return order(value.numerator) - order(value.denominator)


def verify():
    checks = 0

    def check(condition, description):
        nonlocal checks
        if not condition:
            raise ValueError(description)
        checks += 1

    def slopes(values):
        differences = [after-before for before, after in zip(values, values[1:])]
        return [[slope, len(list(run)) + 1] for slope, run in groupby(differences)]

    pell = [0, 1]
    for _ in range(80):
        pell.append(2*pell[-1] + pell[-2])
    pell_rows = []
    pell_primes = (2, 3, 5, 7)
    for k in range(1, 41):
        j = 2*k + 1
        d = pell[j]
        ell = pell[j] + pell[j-1]
        check(ell*ell-2*d*d == -1, "negative Pell identity")
        vals = {}
        for p in pell_primes:
            defect_order = valuation(Q(4, d*d), p)
            expected_order = 1 + valuation(j, 5) if p == 5 and j % 3 == 0 else 0
            check(valuation(d, p) == expected_order, "odd-index Pell pattern")
            check(defect_order == valuation(4, p) - 2*expected_order, "defect valuation")
            vals[p] = defect_order
        pell_rows.append({"k": k, "index": j, "D": d, "L": ell, "defect_valuation": vals})
    pell_slopes = {p: slopes([row["defect_valuation"][p] for row in pell_rows])
                   for p in pell_primes}
    pell_nonzero = {p: [run for run in runs if run[0] and run[1] >= 10]
                    for p, runs in pell_slopes.items()}
    check(not any(pell_nonzero.values()), "absence of nonzero affine Pell runs")

    def pell_mod(index, modulus):
        # Fast powering in Z[sqrt(2)]. The sqrt(2) coefficient is P_index.
        def product(left, right):
            a, b = left
            c, d = right
            return (a*c+2*b*d) % modulus, (a*d+b*c) % modulus

        result, base = (1, 0), (1, 1)
        while index:
            if index % 2:
                result = product(result, base)
            base = product(base, base)
            index //= 2
        return result[1]

    # A genuine ladder can be recovered with nonconsecutive, exponentially
    # spaced Pell indices. Verify its valuations without constructing P_index.
    sparse_ladder = []
    for exponent in range(12):
        index = 3*5**exponent
        divisor = 5**(exponent+1)
        residue = pell_mod(index, 5*divisor)
        check(residue % divisor == 0 and residue != 0, "sparse index Pell ladder")
        sparse_ladder.append([index, -2*(exponent+1)])

    primes = (2, 3, 5)
    families = {f"p{p}^{sgn}j": [Q(p)**(sgn*j) for j in range(1, 26)]
                for p in primes for sgn in (1, -1)}
    excluded = {p**j for p in primes for j in range(1, 26)}
    reciprocals = [k for k in range(2, 100) if k not in excluded][:50]
    families["1/k"] = [Q(1, k) for k in reciprocals]
    seen = set()
    aest_rows = {}
    for name, offsets in families.items():
        aest_rows[name] = []
        for delta in offsets:
            r = 8+delta
            check(r not in seen, "distinct approach point")
            seen.add(r)
            # Direct Schur elimination in the source (chi, p, P) basis.
            a, l, u = 6*r, -1, -1
            v = Q(1)/(2*r)
            second, cross, last = Q(1, 8)+v-l*l/a, v-l*u/a, v-Q(1)/(4*r)-u*u/a
            determinant = a*(second*last-cross*cross)
            check(determinant == delta/(16*r), "AeST determinant from Hessian")
            sv, dv = {}, {}
            for p in primes:
                sv[p] = valuation(delta, p)
                dv[p] = valuation(determinant, p)
                j = sv[p]
                # These are the lower envelope of the Newton points for 8+delta.
                expected = min(valuation(8, p), j)
                actual = valuation(r, p)
                check(actual >= expected, "Newton bound")
                if valuation(8, p) != j:
                    check(actual == expected, "unique minimum of Newton terms")
                check(dv[p] == j-valuation(16, p)-actual, "valuation decomposition")
            aest_rows[name].append({"r": str(r), "S": str(delta), "Delta3": str(determinant),
                                    "v_S": sv, "v_Delta3": dv})
    check(len(seen) == 200, "200 distinct rational samples")
    return {
        "verdict": "FALSIFIED", "checks": checks, "pell_rows": pell_rows,
        "pell_nonzero_ladders": pell_nonzero, "pell_slopes": pell_slopes,
        "sparse_pell_index_and_v5": sparse_ladder,
        "aest_rows": aest_rows, "aest_points": len(seen),
        "newton_points_in_r_minus_8": {
            p: {"S": [[1, 0]], "numerator_Delta3": [[1, 0]],
                "denominator_Delta3": [[0, valuation(128, p)], [1, valuation(16, p)]]}
            for p in primes
        },
        "aest_slopes": {name: {p: {key: slopes([row[key][p] for row in rows])
                                    for key in ("v_S", "v_Delta3")} for p in primes}
                        for name, rows in aest_rows.items()},
    }


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True))
