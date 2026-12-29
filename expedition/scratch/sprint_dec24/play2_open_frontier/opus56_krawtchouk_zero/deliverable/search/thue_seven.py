"""Enumerate the offset-seven Thue cases using PARI/GP 2.19.1."""

import argparse
import ast
from math import comb, gcd, isqrt
import re
import subprocess


def cubic(y, x):
    return y**3 - 21*y**2*x + 35*y*x**2 - 7*x**3


def ordered_zeros(gp):
    version = subprocess.run([gp, "--version"], capture_output=True, text=True, check=True)
    if not re.search(r"Version 2\.19\.1\b", version.stdout + version.stderr):
        raise RuntimeError("This replay requires PARI/GP 2.19.1")

    bound = 23296
    divisors = [d for d in range(1, bound + 1) if bound % d == 0]
    command = (
        "T=thueinit(x^3-21*x^2+35*x-7,1);\n"
        f"for(d=1,#{divisors},print(thue(T,{divisors}[d])));\n"
    )
    result = subprocess.run([gp, "-q", "-f"], input=command, capture_output=True,
                            text=True, check=True)
    lines = result.stdout.splitlines()
    if result.stderr or len(lines) != len(divisors):
        raise RuntimeError(f"PARI/GP enumeration failed: {result.stderr}")

    zeros = set()
    for d, line in zip(divisors, lines):
        for y, x in ast.literal_eval(line):
            if cubic(y, x) != d:
                raise RuntimeError(f"Thue value mismatch at {(y, x, d)}")
            numerator = 32*(7*x - 3*y)
            if gcd(x, y) != 1 or numerator <= 0 or numerator % d:
                continue
            g = isqrt(numerator // d)
            if g*g*d != numerator or not (g*x % 2 and g*y % 2):
                continue
            for sign in (-1, 1):
                # Simultaneously negating x and y supplies the negative divisor.
                u, v = (sign*g*x - 1)//2, (sign*g*y - 1)//2
                if u % 2 or v % 2 != 1:
                    continue
                for a, b in ((u, v), (v, u)):
                    if a < 0 or b - a < 7:
                        continue
                    k = (a + b - 7)//2
                    coeff = sum((-1)**j * comb(a, j) * comb(b, k-j)
                                for j in range(min(a, k) + 1))
                    if coeff != 0:
                        raise RuntimeError(f"Direct coefficient mismatch at {(a, b, k)}")
                    zeros.add((a, b, k))
    return sorted(zeros)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", default="gp")
    args = parser.parse_args()
    zeros = ordered_zeros(args.gp)
    if zeros != [(2, 47, 21), (3, 14, 5)]:
        raise RuntimeError(f"Unexpected ordered zeros: {zeros}")
    print(f"THUE_OK PARI/GP 2.19.1 ordered zeros {zeros}")


if __name__ == "__main__":
    main()
