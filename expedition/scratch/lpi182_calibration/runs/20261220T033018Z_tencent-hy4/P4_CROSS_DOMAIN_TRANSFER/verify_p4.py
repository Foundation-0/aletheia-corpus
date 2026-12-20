import json, itertools
from fractions import Fraction
from math import comb

d = json.load(open("ANSWER_P4.json"))
keys = {"probe","root_of_unity_traces","unit_circle_trace_interval","bernstein_t1_deg4_coeffs",
        "argmin_y_t1","min_value_t1","argmin_formula_num_coeffs","argmin_formula_den",
        "min_formula_num_coeffs","min_formula_den","lattice_counts_gaussian",
        "lattice_counts_eisenstein","hex_shell_counts_divisible_by_6"}
assert set(d) == keys, set(d) ^ keys

# Bernstein reproduction of p_1(y) = 4y^2 - 6y + 3
b = [Fraction(s) for s in d["bernstein_t1_deg4_coeffs"]]
n = 4
poly = [Fraction(0) for _ in range(n+1)]
for i in range(n+1):
    for k in range(i, n+1):
        # C(4,i) y^i (1-y)^(4-i) -> coeff y^k
        poly[k] += b[i] * comb(n, i) * comb(n-i, k-i) * (-1)**(k-i)
assert poly == [Fraction(3), Fraction(-6), Fraction(4), 0, 0], poly

# general formulas against brute-force minimization over rational y grid
A = d["argmin_formula_num_coeffs"]; D = d["argmin_formula_den"]
B = d["min_formula_num_coeffs"]; E = d["min_formula_den"]
for t in [Fraction(k, 2) for k in range(-4, 5)]:
    p = lambda y: (2*y-1)**2 - t*(2*y-1) + 1
    ys = [Fraction(k, 200) for k in range(0, 201)]
    mn = min(p(y) for y in ys); am = [y for y in ys if p(y)==mn][0]
    assert am == Fraction(sum(A[j]*t**j for j in range(len(A))), D), (t, am)
    assert mn == Fraction(sum(B[j]*t**j for j in range(len(B))), E), (t, mn)

# lattice counts: independent brute force with generous bounds
ms = [1,4,7,12,13]
for Q, key in [(lambda a,b: a*a+b*b, "lattice_counts_gaussian"),
               (lambda a,b: a*a-a*b+b*b, "lattice_counts_eisenstein")]:
    for m in ms:
        n0 = sum(1 for a in range(-m-2, m+3) for b in range(-m-2, m+3) if Q(a,b) <= m)
        assert n0 == d[key][str(m)], (key, m, n0)

# shell divisibility for Eisenstein, m up to 200 (bounded via Q1 >= (a^2+b^2)/2)
bad = []
import math
for m in range(1, 201):
    R = int(math.isqrt(2*m)) + 2
    r = sum(1 for a in range(-R, R+1) for b in range(-R, R+1)
            if a*a-a*b+b*b == m)
    if r and r % 6: bad.append((m, r))
assert not bad, bad[:5]
assert d["hex_shell_counts_divisible_by_6"] is (not bad)
print("ALL CHECKS PASS")
