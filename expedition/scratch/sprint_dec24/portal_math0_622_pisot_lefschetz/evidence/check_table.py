"""Certify the rounded Theta and theta columns in section 6 with integers.

Disk centers are untrusted Gaussian integer guesses on the scale S. For
each center z, Rouche's theorem with the linear term of S^d f((z+t)/S)
proves exactly one root for |t| < R. Disjointness accounts for all d
roots. Integer powers compare the logarithm ratio to the two half steps.
"""
import json
from math import comb, isqrt
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[1].joinpath("t0_pr622/studies/pisot_clock_lefschetz_defect_and_metallic_rigidity")
S = 10**10
R = 2
DISKS = [
    ((2, 2), [(27320508076, 0), (-7320508076, 0)]),
    ((1, 1, 1), [(18392867552, 0), (-4196433776, 6062907292)]),
    ((1, 1, 0), [(13247179572, 0), (-6623589786, 5622795121)]),
    ((1, 0, 1), [(14655712319, 0), (-2327856159, 7925519925)]),
    ((-1, 0, 3), [(28793852416, 0), (-5320888862, 0), (6527036447, 0)]),
    ((-1, 1, 2), [(22469796037, 0), (-8019377358, 0), (5549581321, 0)]),
    ((1, 0, 2), [(22055694304, 0), (-1027847152, 6654569512)]),
    ((1, 2, 1), [(21478990357, 0), (-5739495179, 3689894075)]),
    ((1, 1, 2), [(25468182769, 0), (-2734091384, 5638210928)]),
    ((1, 1, 1, 1), [(19275619755, 0), (-763789311, 8147036472), (-7748041132, 0)]),
    ((1, 0, 0, 1), [(13802775691, 0), (2194474721, 9144736630), (-8191725134, 0)]),
    ((1, 1, 1, 1, 1), [(19659482366, 0), (1953765946, 8488536405), (-6783507130, 4585361873)]),
    ((1, 1, 1, 1, 1, 1), [(19835828434, 0), (3902920340, 8178616563),
                          (-4619289065, 7191443780), (-8403090983, 0)]),
]


def check(test):
    if not test:
        raise ArithmeticError("disk or table verification failed")


def disk(c, x, y):
    d = len(c)
    coeff = [-a*S**(d-i) for i, a in enumerate(c)]+[1]
    powers = [(1, 0)]
    for _ in range(d):
        a, b = powers[-1]
        powers.append((a*x-b*y, b*x+a*y))
    remainder = linear = 0
    for j in range(d+1):
        u, v = (sum(coeff[i]*comb(i, j)*powers[i-j][k] for i in range(j, d+1))
                for k in range(2))
        if j == 1:
            linear = R*max(abs(u), abs(v))
        else:
            remainder += R**j*(abs(u)+abs(v))
    check(remainder < linear)
    t = isqrt(x*x+y*y)
    return t-R, t+R+1


def milli(t):
    a, b = t.strip().split(".")
    check(len(b) == 3)
    return 1000*int(a)+int(b)


def main():
    data = json.loads(SOURCE.joinpath("CERTIFICATES.json").read_text())
    rows = {tuple(r["c"]): r for r in data["spectral"]}
    manuscript = SOURCE.joinpath("MANUSCRIPT.md").read_text().splitlines()
    for line, index in enumerate((1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 4, 9, 10), 255):
        row = rows[DISKS[index][0]]
        label = row["label"]
        _, _, age, norm, q, e, delta, _ = manuscript[line-1].split("|")
        n, q = int(age), int(q)
        e = int(e.strip().strip("$"))
        census = data["census"][label]["census"][str(q)]
        states = sum(t*k for t, k in census["state_cycles"] if n % t == 0)
        classes = sum(t*k for t, k in census["class_cycles"] if n % t == 0)
        check(row["norm"][n-1] == int(norm) == classes)
        check(row["fixed"][n-1] == states)
        check(row["E"][n-1] == e == states-classes)
        check(census["P"] - q**len(row["c"]) == int(delta) >= abs(e))
        print("PASS", line, label, n, q, states, classes, e, int(delta))
    for line, (coeff, upper) in enumerate(DISKS, 219):
        row = rows[coeff]
        check(row["G1"] in ([1], [1, -1, 1]))
        points = upper+[(x, -y) for x, y in upper if y]
        check(len(points) == len(coeff))
        for j, (x, y) in enumerate(points):
            check(all((x-a)**2+(y-b)**2 > (2*R)**2 for a, b in points[:j]))
        (lo, hi), *others = [disk(coeff, x, y) for x, y in points]
        check(lo > S and upper[0][1] == 0 and all(v < S for _, v in others))
        lower = lo*max(u for u, _ in others)
        higher = hi*max(v for _, v in others)
        check(lower > S*S)
        _, _, digits, factor, values, big, small, _ = manuscript[line-1].split("|")
        word, m = row["dstar"], row["pre"]
        check(digits.strip() == "$"+word[:m]+"("+word[m:]+r")^\omega$")
        check(factor.strip() == ("1" if row["G1"] == [1] else "$1-z+z^2$"))
        check(list(map(int, values.strip().strip("$").split(","))) == row["E"][:12])
        b, s = milli(big), milli(small)
        check((2*b-1)*S*S < 2000*lower <= 2000*higher < (2*b+1)*S*S)
        check(lower**2000 > hi**(2*s-1)*S**(4000-(2*s-1)))
        check(higher**2000 < lo**(2*s+1)*S**(4000-(2*s+1)))
        print("PASS", line, row["label"], "E[1..12], Theta, theta", big.strip(), small.strip())


if __name__ == "__main__":
    main()
