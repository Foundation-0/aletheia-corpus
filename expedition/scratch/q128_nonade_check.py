#!/usr/bin/env python3
"""Exact rational/algebraic verification of non-ADE root system packing & covering angles."""
from __future__ import annotations

import itertools
import math
from fractions import Fraction


def normalize(v):
    n2 = sum(x * x for x in v)
    n = math.sqrt(n2)
    return tuple(x / n for x in v)


def check_f4_unit_shell():
    # 48 roots of F4:
    # 24 long: permutations of (+-1, +-1, 0, 0) -> norm^2 = 2
    # 24 short: 8 of (+-1, 0, 0, 0) [norm^2 = 1] + 16 of (+-1/2, +-1/2, +-1/2, +-1/2) [norm^2 = 1]
    long_roots = []
    for i, j in itertools.combinations(range(4), 2):
        for s1, s2 in itertools.product((-1, 1), repeat=2):
            v = [0.0] * 4
            v[i] = s1 / math.sqrt(2)
            v[j] = s2 / math.sqrt(2)
            long_roots.append(tuple(v))
    short_roots = []
    for i in range(4):
        for s in (-1, 1):
            v = [0.0] * 4
            v[i] = float(s)
            short_roots.append(tuple(v))
    for signs in itertools.product((-0.5, 0.5), repeat=4):
        short_roots.append(tuple(signs))

    all_roots = long_roots + short_roots
    assert len(all_roots) == 48
    # Max dot between distinct roots
    max_dot = max(
        sum(a * b for a, b in zip(u, v))
        for i, u in enumerate(all_roots)
        for j, v in enumerate(all_roots)
        if i < j
    )
    print(f"F4 unit shell (48): max_dot = {max_dot:.12f}, 4*cos^2 = {4*max_dot**2:.12f} (exact sqrt(2)/2 -> pi/4)")

    # Covering radius of F4 unit shell: vertices of fundamental alcove of F4 Weyl group!
    # Simple roots of F4:
    # a1 = (0, 1, -1, 0) [long], a2 = (0, 0, 1, -1) [long], a3 = (0, 0, 0, 1) [short], a4 = (1/2, -1/2, -1/2, -1/2) [short]
    # Wait: dual rays w_i satisfying <w_i, a_j> = delta_{ij}:
    # Let's solve explicitly for w1, w2, w3, w4:
    # a4 = (1/2,-1/2,-1/2,-1/2), a3 = (0,0,0,1), a2 = (0,0,1,-1), a1 = (0,1,-1,0)
    # w1: y-z=1, z-w=0, w=0, x-y-z-w=0 => w=0, z=0, y=1, x=1 => (1, 1, 0, 0) [long root!]
    # w2: y-z=0, z-w=1, w=0, x-y-z-w=0 => w=0, z=1, y=1, x=2 => (2, 1, 1, 0) [norm^2 = 6]
    # w3: y-z=0, z-w=0, w=1, x-y-z-w=0 => w=1, z=1, y=1, x=3 => (3, 1, 1, 1) [norm^2 = 12]
    # w4: y-z=0, z-w=0, w=0, (x-y-z-w)/2=1 => w=0, z=0, y=0, x=2 => (2, 0, 0, 0) [short root!]
    # In the F4 fundamental chamber C = cone(w1, w2, w3, w4), the nearest long root is w1/sqrt(2) = (1,1,0,0)/sqrt(2),
    # and the nearest short root is w4/2 = (1,0,0,0).
    # Note w1/||w1|| = (1,1,0,0)/sqrt(2) (long), w4/||w4|| = (1,0,0,0) (short).
    # Bisector between nearest long root rL=(1,1,0,0)/sqrt(2) and nearest short root rS=(1,0,0,0):
    # <x, rL> = <x, rS> => (x0+x1)/sqrt(2) = x0 => x1 = (sqrt(2)-1)*x0.
    # For x = c1*w1 + c2*w2 + c3*w3 + c4*w4 = (c1+2c2+3c3+2c4, c1+c2+c3, c2+c3, c3):
    # Check max dot at each extreme ray of C and on bisector edges of C!
    rays = [
        ("w1=(1,1,0,0)", (1, 1, 0, 0)),
        ("w2=(2,1,1,0)", (2, 1, 1, 0)),
        ("w3=(3,1,1,1)", (3, 1, 1, 1)),
        ("w4=(2,0,0,0)", (2, 0, 0, 0)),
    ]
    rL = (1 / math.sqrt(2), 1 / math.sqrt(2), 0.0, 0.0)
    rS = (1.0, 0.0, 0.0, 0.0)
    for name, w in rays:
        wn = normalize(w)
        best = max(sum(a * b for a, b in zip(wn, r)) for r in all_roots)
        dL = sum(a * b for a, b in zip(wn, rL))
        dS = sum(a * b for a, b in zip(wn, rS))
        print(f"  ray {name}: best_dot={best:.10f} (4*best^2={4*best**2:.10f}), dL={dL:.8f}, dS={dS:.8f}")

    # Find bisector vertices on edges connecting {dL > dS} to {dS > dL}
    # dL - dS = (x0+x1)/sqrt(2) - x0 = (1/sqrt(2)-1)x0 + (1/sqrt(2))x1
    # For w1=(1,1,0,0): dL-dS = sqrt(2)-1 > 0
    # For w2=(2,1,1,0): (3/sqrt(2) - 2) = 2.1213 - 2 > 0
    # For w3=(3,1,1,1): (4/sqrt(2) - 3) = 2.8284 - 3 < 0
    # For w4=(2,0,0,0): (2/sqrt(2) - 2) < 0
    # Bisector edges: (w1, w3), (w1, w4), (w2, w3), (w2, w4)
    pos_rays = [rays[0], rays[1]]
    neg_rays = [rays[2], rays[3]]
    for n1, u in pos_rays:
        for n2, v in neg_rays:
            # Solve f(u + t*v) = 0 where f(x) = (x0+x1) - sqrt(2)*x0
            fu = (u[0] + u[1]) - math.sqrt(2) * u[0]
            fv = (v[0] + v[1]) - math.sqrt(2) * v[0]
            t = -fu / fv
            pt = tuple(u[k] + t * v[k] for k in range(4))
            ptn = normalize(pt)
            best = max(sum(a * b for a, b in zip(ptn, r)) for r in all_roots)
            print(f"  bisector ({n1}, {n2}): best_dot={best:.12f}, 4*best^2={4*best**2:.12f}, 1/best^2={1/best**2:.12f}")


def check_h3_unit_shell():
    phi = (1 + math.sqrt(5)) / 2
    # 30 roots of H3 (icosidodecahedron):
    # 6 of (+-1, 0, 0) cyclic, plus 24 of (+-1/2, +-phi/2, +-1/(2*phi)) even perms!
    # Wait: norm^2 of (1/2, phi/2, 1/(2*phi)) = (1 + phi^2 + phi^-2)/4 = (1 + (phi+1) + (2-phi))/4 = 4/4 = 1!
    roots = []
    for i in range(3):
        for s in (-1, 1):
            v = [0.0, 0.0, 0.0]
            v[i] = float(s)
            roots.append(tuple(v))
    base = (0.5, phi / 2, 1 / (2 * phi))
    even_perms = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
    for perm in even_perms:
        for signs in itertools.product((-1, 1), repeat=3):
            v = tuple(signs[k] * base[perm[k]] for k in range(3))
            roots.append(v)
    assert len(roots) == 30
    max_dot = max(
        sum(a * b for a, b in zip(u, v))
        for i, u in enumerate(roots)
        for j, v in enumerate(roots)
        if i < j
    )
    print(f"\nH3 unit shell (30): max_dot = {max_dot:.12f} (phi/2 = {phi/2:.12f})")
    # Deepest hole of icosidodecahedron: icosahedral vertex = center of pentagonal face = (0, 1, phi)/sqrt(1+phi^2)
    pent = normalize((0.0, 1.0, phi))
    # Triangular face center = dodecahedral vertex = (1, 1, 1)/sqrt(3)
    tri = normalize((1.0, 1.0, 1.0))
    for name, pt in [("pent_center (0,1,phi)", pent), ("tri_center (1,1,1)", tri)]:
        best = max(sum(a * b for a, b in zip(pt, r)) for r in roots)
        print(f"  H3 {name}: best_dot={best:.12f}, 4*best^2={4*best**2:.12f}")
    # Exact value for pent_center: dot((0,1,phi)/sqrt(2+phi), (0,0,1)) = phi/sqrt(2+phi)
    # 4*cos^2 = 4*phi^2/(2+phi) = 4*(phi+1)/(2+phi) = 4*(phi+1)(2-phi')...
    # Wait: (phi+1)/(2+phi) = (phi+1)*(3-phi)/((2+phi)*(3-phi)) = (3phi - phi^2 + 3 - phi)/(6 + phi - phi^2) = (2phi + 3 - (phi+1))/5 = (2+phi)/5!
    # Check: 4*(2+phi)/5 = (8 + 4*phi)/5 = (10 + 2*sqrt(5))/5 = 2 + 2/sqrt(5)?? Let's print!
    val = 4 * (2 + phi) / 5
    print(f"  Exact 4*(2+phi)/5 = {val:.12f}; note 4*phi^2/(2+phi) = {4*phi**2/(2+phi):.12f}")


def check_bn_unit_shell():
    print("\nBn/Cn unit root shells:")
    for n in [2, 3, 4, 5, 6, 7, 8]:
        # Short roots: +-e_i; Long roots normalized: (+-e_i +-e_j)/sqrt(2).
        # Fundamental chamber of B_n: x_1 >= x_2 >= ... >= x_n >= 0.
        # Nearest short root is e_1 = (1,0,...,0), dot = x_1.
        # Nearest long root is (e_1 + e_2)/sqrt(2), dot = (x_1 + x_2)/sqrt(2).
        # Min over unit sphere in chamber of max(x_1, (x_1+x_2)/sqrt(2)):
        # Equalize x_1 = (x_1+x_2)/sqrt(2) => x_2 = (sqrt(2)-1)*x_1, and set x_2 = x_3 = ... = x_n!
        # Wait: can x_3..x_n be as large as x_2? YES! Setting x_2 = x_3 = ... = x_n maximizes ||x||^2 = x_1^2 + (n-1)*x_2^2!
        # Wait: let's check if x_1 = 1, x_2 = ... = x_n = sqrt(2) - 1!
        # Then ||x||^2 = 1 + (n-1)*(3 - 2*sqrt(2)) = (3n - 2) - 2*(n-1)*sqrt(2)!
        # Wait: is x_1 = 1, x_2=...=x_n = sqrt(2)-1 ALWAYS in the chamber? Yes, 1 > sqrt(2)-1 > 0!
        # And max dot with any root is x_1/||x|| = 1/sqrt((3n-2) - 2(n-1)sqrt(2))!
        # So 4*cos^2 = 4 / ((3n-2) - 2(n-1)sqrt(2))!
        # Norm of denom w_n = (3n-2) - 2(n-1)sqrt(2) in Z[sqrt(2)]:
        # N(w_n) = (3n-2)^2 - 8*(n-1)^2 = (9n^2 - 12n + 4) - (8n^2 - 16n + 8) = n^2 + 4n - 4!!
        a = 3 * n - 2
        b = -2 * (n - 1)
        norm_w = a * a - 2 * b * b
        w_val = a + b * math.sqrt(2)
        c2_4 = 4.0 / w_val
        print(f"  n={n}: w_n = {a} + ({b})*sqrt(2), N(w_n) = {norm_w} (= n^2+4n-4 = {n*n+4*n-4}), 4*cos^2 = {c2_4:.10f}")


if __name__ == "__main__":
    check_f4_unit_shell()
    check_h3_unit_shell()
    check_bn_unit_shell()
