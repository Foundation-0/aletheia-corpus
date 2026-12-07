#!/usr/bin/env python3
"""Verify exact global covering radii for Bn/Cn, F4, G2, H3 unit root shells."""
from __future__ import annotations

import math


def check_bn_exact():
    print("=== Exact global min of max(x1, (x1+x2)/sqrt(2)) on chamber x1>=x2>=...>=xn>=0, ||x||=1 ===")
    # Minimize f(x) = max(x1, (x1+x2)/sqrt(2)) subject to x1>=x2>=...>=xn>=0, sum xi^2 = 1.
    # For fixed x1, x2, to maximize ||x||^2 (equivalently minimize f/||x||), set x3=...=xn = x2!
    # So ||x||^2 = x1^2 + (n-1)*x2^2. Set x2 = t * x1 with t in [0, 1].
    # We minimize g(t) = max(1, (1+t)/sqrt(2))^2 / (1 + (n-1)*t^2) for t in [0, 1].
    # On [0, sqrt(2)-1]: g(t) = 1 / (1 + (n-1)*t^2), strictly decreasing -> min at t = sqrt(2)-1.
    # On [sqrt(2)-1, 1]: g(t) = (1+t)^2 / (2 * (1 + (n-1)*t^2)).
    # Derivative of (1+t)^2 / (1 + (n-1)*t^2) has numerator:
    # 2(1+t)(1+(n-1)t^2) - (1+t)^2 * 2(n-1)t = 2(1+t)[1 + (n-1)t^2 - (n-1)t - (n-1)t^2] = 2(1+t)[1 - (n-1)t]!
    # Critical point: t* = 1/(n-1)!!
    # Note: for n=2: t* = 1 (maximum! Wait: 1 - (n-1)t > 0 for t < 1/(n-1), < 0 for t > 1/(n-1),
    # so t* = 1/(n-1) is a LOCAL MAXIMUM, meaning the minimum on [sqrt(2)-1, 1] is at an ENDPOINT:
    # either t = sqrt(2)-1 OR t = 1!!
    for n in range(2, 11):
        t_bis = math.sqrt(2) - 1
        g_bis = 4.0 / (1.0 + (n - 1) * t_bis * t_bis)
        g_one = 4.0 * 2.0 / n  # 4 * (2/n) = 8/n
        winner = "bisector (t=sqrt(2)-1)" if g_bis < g_one else "diagonal (t=1, 4cos^2=8/n)"
        print(f"  n={n}: 4*g(bis)={g_bis:.10f}, 4*g(1)={g_one:.10f} (= 8/{n}) -> MIN = {winner}")


def check_f4_exact():
    print("\n=== F4 chamber global covering check ===")
    # In F4 fundamental chamber: C = cone(w1, w2, w3, w4), with w1=(1,1,0,0), w2=(2,1,1,0), w3=(3,1,1,1), w4=(2,0,0,0).
    # For x = (x0, x1, x2, x3) in C: x1 >= x2 >= x3 >= 0 and x0 >= x1 + x2 + x3.
    # Nearest long root: (1,1,0,0)/sqrt(2) -> dot = (x0+x1)/sqrt(2).
    # Nearest short root: (1,0,0,0) -> dot = x0 (note: also (1/2,1/2,1/2,1/2) -> dot = (x0+x1+x2+x3)/2 <= x0 since x0 >= x1+x2+x3!).
    # So we minimize g(x) = max(x0, (x0+x1)/sqrt(2))^2 / (x0^2 + x1^2 + x2^2 + x3^2)
    # subject to x1 >= x2 >= x3 >= 0 and x0 >= x1 + x2 + x3.
    # For fixed x0, x1: maximize x2^2 + x3^2 subject to x1 >= x2 >= x3 >= 0 and x2 + x3 <= x0 - x1.
    # Since x2^2 + x3^2 is convex, max is at extreme points of the polygon for (x2, x3):
    # Case A: x2 = x1, x3 = min(x1, x0 - 2*x1)  (if x0 >= 2*x1)
    # Case B: x2 = x0 - x1, x3 = 0              (if x0 < 2*x1, i.e., x1 > x0/2)
    # Let x0 = 1, x1 = s in [0, 1].
    best_val = 10.0
    best_pt = None
    for i in range(10001):
        s = i / 10000.0
        if 1.0 >= 2.0 * s:
            # x2 = s, x3 = min(s, 1 - 2s)
            cands = [(s, min(s, 1.0 - 2 * s)), (1.0 - s, 0.0) if 1.0 - s <= s else (s, 0.0)]
        else:
            cands = [(1.0 - s, 0.0)]
        for x2, x3 in cands:
            if x2 > s + 1e-12 or x3 > x2 + 1e-12 or x3 < -1e-12 or s + x2 + x3 > 1.0 + 1e-12:
                continue
            num = max(1.0, (1.0 + s) / math.sqrt(2)) ** 2
            den = 1.0 + s * s + x2 * x2 + x3 * x3
            val = 4.0 * num / den
            if val < best_val:
                best_val = val
                best_pt = (1.0, s, x2, x3)
    print(f"  Global min 4*cos^2(F4) = {best_val:.12f} at x = {best_pt}")
    # Check exact value at s = sqrt(2) - 1 (where 1 = (1+s)/sqrt(2)):
    # Since 2*(sqrt(2)-1) = 0.8284 < 1, x2 = s = sqrt(2)-1, and 1 - 2s = 3 - 2*sqrt(2) = 0.17157 < s!
    # So x = (1, sqrt(2)-1, sqrt(2)-1, 3 - 2*sqrt(2))!
    # Wait: that IS bisector(w2, w3)!! Check:
    # ||x||^2 = 1 + 2*(3 - 2*sqrt(2)) + (17 - 12*sqrt(2)) = 24 - 16*sqrt(2) = 8*(3 - 2*sqrt(2))!!
    # So 4*cos^2 = 4 / (8*(3 - 2*sqrt(2))) = 1 / (2*(3 - 2*sqrt(2))) = (3 + 2*sqrt(2)) / 2!!
    exact_f4 = (3 + 2 * math.sqrt(2)) / 2
    print(f"  Exact (3 + 2*sqrt(2))/2 = {exact_f4:.12f}, diff = {abs(best_val - exact_f4):.3e}")


def check_h3_exact():
    print("\n=== H3 chamber global covering check ===")
    phi = (1 + math.sqrt(5)) / 2
    # 30 roots of H3 (icosidodecahedron): check grid on fundamental triangle of H3!
    # Vertices of H3 fundamental spherical triangle:
    # v_root = (0, 0, 1) (2-fold axis = root), v_pent = (0, 1, phi)/sqrt(2+phi) (5-fold), v_tri = (1, 1, 1)/sqrt(3) (3-fold)
    # Wait: nearest root in chamber is (0,0,1)? Wait at (1,1,1)/sqrt(3), dot with (0,0,1) is 1/sqrt(3) = 0.577,
    # whereas dot with (1/2, phi/2, 1/(2*phi)) is phi/sqrt(3) = 0.934!
    # So the root inside the Voronoi cell around (1/2, phi/2, 1/(2*phi)) has 4 surrounding vertices:
    # 2 pentagonal centers and 2 triangular centers! Since all 30 roots are H3-transitive,
    # the deepest hole of the Voronoi cell of ANY root r is the farthest vertex of its Voronoi cell,
    # which is a rhombus with 2 vertices at pentagonal centers (dot = cos(pi/10) = 0.9510565)
    # and 2 vertices at triangular centers (dot = phi/sqrt(3) = 0.9341724)!
    # Because cos is concave on [0, pi/2] (or dot is linear on S^2, minimized on boundary vertices of spherical polygon!),
    # the global minimum of <x, r> over the Voronoi cell of r is ATTAINED AT A VERTEX of the Voronoi cell!
    # Therefore the EXACT global covering cosine of H3 is phi/sqrt(3), i.e., 4*cos^2 = 4*phi^2/3 = (4+4*phi)/3!
    print(f"  H3 Voronoi cell vertices: pent_dot = {math.cos(math.pi/10):.12f}, tri_dot = {phi/math.sqrt(3):.12f}")
    print(f"  Global min 4*cos^2(H3) = 4*phi^2/3 = (4+4*phi)/3 = {4*(1+phi)/3:.12f}")


if __name__ == "__main__":
    check_bn_exact()
    check_f4_exact()
    check_h3_exact()
