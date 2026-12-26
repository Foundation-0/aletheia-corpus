"""Exact rows for Alexandersson's long-cycle excedance conjecture.

rows(k, N) lists E_0, ..., E_N as integer coefficient lists, from the recurrence in
alexandersson-long-cycle-research.md. gamma(E_n, n) lists the coefficients of G_n.
The first version of this file was never committed. This one follows the note.
"""
from itertools import permutations, zip_longest
from math import comb

import sympy as sp

x = sp.symbols("x")


def add(a, b):
    return [u + v for u, v in zip_longest(a, b, fillvalue=0)]


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i + j] += u * v
    return out


def cycle(m):
    """c_m(t) = t A_{m-1}(t), the excedance polynomial of one m-cycle."""
    row = [1]
    for size in range(2, m):
        row = [(j + 1) * (row[j] if j < len(row) else 0)
               + (size - j) * (row[j - 1] if j else 0) for j in range(size)]
    return [0] + row


def rows(k, N):
    out = [[1]] + [[0] for _ in range(1, k)]
    for n in range(k, N + 1):
        old = out[n - 1]
        slope = [j * v for j, v in enumerate(old)][1:] or [0]
        new = add(mul([0, n - 1], old), mul([0, 1, -1], slope))
        out.append(add(new, [comb(n - 1, k - 1) * v for v in mul(cycle(k), out[n - k])]))
    return out


def gamma(row, n):
    rest = list(row) + [0] * (n + 1 - len(row))
    out = []
    for j in range(n // 2 + 1):
        g = rest[j]
        out.append(g)
        for i in range(n - 2 * j + 1):
            rest[j + i] -= g * comb(n - 2 * j, i)
    if any(rest):
        raise ValueError(f"row {n} is not palindromic")
    return out


def brute(k, n):
    out = [0] * n
    for p in permutations(range(n)):
        seen, ok = set(), True
        for i in range(n):
            size, j = 0, i
            while j not in seen:
                seen.add(j)
                j, size = p[j], size + 1
            ok = ok and (size == 0 or size >= k)
        if ok:
            out[sum(v > i for i, v in enumerate(p))] += 1
    return out


def main():
    trim = lambda row: list(sp.Poly(row[::-1], x).all_coeffs())[::-1]
    for k in range(3, 6):
        for n, row in enumerate(rows(k, 7)):
            if n >= k and trim(row) != trim(brute(k, n)):
                raise ValueError(f"recurrence disagrees with enumeration at k={k}, n={n}")
    if gamma(rows(4, 8)[8], 8)[1:] != [1, 149, 860, 412] or gamma(rows(5, 8)[8], 8)[1:] != [1, 114, 720, 272]:
        raise ValueError("row 8 disagrees with the note")
    for k in range(3, 13):
        for n in range(2 * k, 2 * k + 3):
            free = sp.Poly(gamma(rows(k, n)[n], n)[::-1], x).sqf_part()
            if free.count_roots(-sp.oo, 0) != free.degree():
                raise ValueError(f"G_{n} has a root off the nonpositive axis at k={k}")
    print("PASS: rows match enumeration up to n=7; first multi-cycle rows are real-rooted for k=3..12")


if __name__ == "__main__":
    main()
