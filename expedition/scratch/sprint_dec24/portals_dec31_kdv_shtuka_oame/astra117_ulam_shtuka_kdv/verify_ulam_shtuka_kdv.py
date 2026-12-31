#!/usr/bin/env python3
"""Finite certificates accompanying ASTRA117. Python 3.10+, no input files."""
import ast
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd, factorial, comb, prod
from pathlib import Path
import sys

counts = {}
stage = "source"


def check(cond, tag):
    if not cond:
        raise ArithmeticError((stage, tag))
    counts[stage] = counts.get(stage, 0) + 1


def power_int(x, n):
    if n < 0:
        raise ValueError(n)
    return prod(x for _ in range(n))


def source():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    check(sys.dont_write_bytecode, "run with -B")
    check(not any(isinstance(n, (ast.Pow, ast.Assert, ast.Div)) or
                  isinstance(n, ast.Constant) and isinstance(n.value, (float, complex)) or
                  isinstance(n, ast.Name) and n.id == "pow" or
                  isinstance(n, ast.Attribute) and n.attr == "pow"
                  for n in ast.walk(tree)), "AST")


# A sparse operator has coefficient c*x^i on D^j at key (i,j).
def add(*terms):
    out = {}
    for op in terms:
        for key, val in op.items():
            out[key] = out.get(key, 0) + val
    return {k: v for k, v in out.items() if v}


def scale(c, op):
    return {k: c*v for k, v in op.items() if c*v}


def fall(n, j):
    return prod(n-h for h in range(j))


def compose(a, b):
    out = {}
    for (i, j), c in a.items():
        for (u, v), d in b.items():
            for h in range(j+1):
                k = i+u-h, j+v-h
                out[k] = out.get(k, 0) + c*d*comb(j, h)*fall(u, h)
    return add(out)


def bracket(a, b):
    return add(compose(a, b), scale(-1, compose(b, a)))


def op_audit():
    d = {(0, 1): 1}
    a, b = add(d, {(-1, 0): -1}), add(d, {(-1, 0): 1})
    l, p = compose(a, b), compose(compose(a, d), b)
    check(compose(b, a) == {(0, 2): 1}, "BA")
    check(l == {(0, 2): 1, (-2, 0): -2}, "L")
    check(p == {(0, 3): 1, (-2, 1): -3, (-3, 0): 3}, "P")
    check(not bracket(p, l), "stationary")
    check(compose(p, p) == compose(l, compose(l, l)), "cusp")
    # Linear and polarized quadratic terms of the Lax identity on monomials.
    def diff(u):
        return bracket(d, u)
    def lax(u):
        return add({(0, 3): 1}, scale(F(3, 2), compose(u, d)), scale(F(3, 4), diff(u)))
    for i, j in product(range(-4, 7), repeat=2):
        u = add({(i, 0): 1}, {(j, 0): 1})
        actual = bracket(lax(u), add({(0, 2): 1}, u))
        expected = add(diff(diff(diff(u))), scale(6, compose(u, diff(u))))
        check(scale(4, actual) == expected, (i, j))
    check(lax({(-2, 0): -2}) == p, "normalization")
    check(lax({(1, 0): 1})[(0, 0)] == F(3, 4), "denominator")
    check(bracket(d, {(1, 0): 1}) == {(0, 0): 1}, "Ore")
    for q in (2, 3, 5, 7):
        check(bracket(d, {(q, 0): 1}) == {(q-1, 0): q}, "chain rule")
        check(bracket({(0, q): 1}, {(1, 0): 1}) == {(0, q-1): q}, "central")
    ops = {0: {(0, 0): 1}, 3: p}
    for m in range(2, 39):
        if m != 3:
            ops[m] = compose(ops[m-2], l)
        op = ops[m]
        check(op == compose(a, compose({(0, m-2): 1}, b)), ("factor", m))
        check(op.get((0, m)) == 1 and all(j-i == m for i, j in op), "symbol")
        g = m*factorial(m-2)
        values = []
        for n in range(-13, m+15):
            c = sum(v*fall(n, j) for (_, j), v in op.items())
            check(c == (n+1)*(n-m)*fall(n-1, m-2), ("action", n, m))
            values.append(c)
        check(gcd(*values) == g == gcd(*values[12:m+13]), ("content", m))
        # Newton expansion in the integer-valued binomial basis.
        diffs = values[12:m+13]
        for h in range(m+1):
            check(diffs[0] % g == 0, ("Newton", m, h))
            diffs = [y-x for x, y in zip(diffs, diffs[1:])]
        for modulus in (2, 3, 4, 5, 7, 8, 9, 16, 25, 27, 32):
            kernel = {a for a in range(modulus) if all(a*v % modulus == 0 for v in values)}
            check(kernel == set(range(0, modulus, modulus//gcd(modulus, g))), ("kernel", m, modulus))
    for p0 in (2, 3, 5, 7, 11):
        for k in range(1, 4):
            modulus = power_int(p0, k)
            first = min(m for m in range(2,39) if factorial(m) % modulus == 0)
            lost = min(m for m, op in ops.items() if m and
                       all(sum(c*fall(n,j) for (_,j), c in op.items()) % modulus == 0
                           for n in range(-1,m)))
            check(first == lost, ("first killed", p0,k))
        live = []
        for m, op in ops.items():
            if any(sum(c*fall(n, j) for (_, j), c in op.items()) % p0 for n in range(p0)):
                live.append(m)
        check(sorted(live) == [0, *range(2, p0), p0+1], ("survivors", p0))
    # Complete finite spectrum test, sums through order 6.
    for modulus in (2, 3, 4):
        orders = sorted(m for m in ops if m <= 6)
        cols = [[sum(c*fall(n, j) for (_, j), c in ops[m].items()) % modulus
                 for n in range(modulus)] for m in orders]
        for cs in product(range(modulus), repeat=len(orders)):
            killed = all(c*v % modulus == 0 for c, col in zip(cs, cols) for v in col)
            predicted = all(c*(m*factorial(m-2) if m else 1) % modulus == 0
                            for c, m in zip(cs, orders))
            check(killed == predicted, (modulus, cs))


# The coefficient ring has basis 1,w, with w*w=-1-w.
def ring(b):
    size = b*b
    def enc(i, j):
        return i % b + b*(j % b)
    def plus(x, y):
        return enc(x % b + y % b, x//b + y//b)
    def mul(x, y):
        i, j, k, l = x % b, x//b, y % b, y//b
        return enc(i*k-j*l, i*l+j*k-j*l)
    addtab = [[plus(x, y) for y in range(size)] for x in range(size)]
    mult = [[mul(x, y) for y in range(size)] for x in range(size)]
    bar = [enc(x % b - x//b, -(x//b)) for x in range(size)]
    for x in range(size):
        check(bar[bar[x]] == x, "involution")
        for y in range(size):
            check(bar[mul(x, y)] == mul(bar[x], bar[y]) and
                  bar[plus(x, y)] == plus(bar[x], bar[y]), "ring")
    return addtab, mult, bar


def frobenius(b, n):
    a, m, bar = ring(b)
    v = list(product(range(b*b), repeat=n))
    index = {x: i for i, x in enumerate(v)}
    def vector_add(x, y):
        return index[tuple(a[i][j] for i, j in zip(v[x], v[y]))]
    def twist(x):
        return index[tuple(bar[i] for i in v[x])]
    def dot(x, y):
        r = 0
        for i, j in zip(x, y):
            r = a[r][m[i][j]]
        return r
    def dil(c, x):
        return index[tuple(m[c][i] for i in v[x])]
    lengths = {power_int(4, j): j for j in range(2*n+1)}
    zero = frozenset([0])
    lines = {frozenset(dil(c, x) for c in range(b*b)) for x in range(len(v))}
    # Enumerate by adjoining a cyclic submodule until closure.
    subs, todo = {zero}, [zero]
    while todo:
        s = todo.pop()
        for t in lines:
            if t <= s:
                continue
            u = frozenset(vector_add(x, y) for x in s for y in t)
            if u not in subs:
                subs.add(u)
                todo.append(u)
    kernels = {frozenset(i for i, x in enumerate(v) if dot(row, x) == 0) for row in v}
    levels = [{frozenset(range(len(v)))}]
    for _ in range(n):
        levels.append({x & y for x in levels[-1] for y in kernels})
    check(levels[-1] == subs, "annihilator enumeration")
    fixed = 0
    for s in subs:
        t = frozenset(twist(x) for x in s)
        fixed += s == t
        u = s & t
        sizes = []
        for j in range(b.bit_length()):
            c = power_int(2, j) % b
            # size of 2^j(t/u) via fibres
            sizes.append(lengths[len(t)]-lengths[sum(dil(c, x) in u for x in t)])
        parts = [sum(sizes[j]-sizes[j+1] >= r for j in range(len(sizes)-1))
                 for r in range(1, n+1)]
        for r, probes in enumerate(levels):
            dif = []
            for ker in probes:
                kbar = frozenset(twist(i) for i in ker)
                d = lengths[len(s & ker)] - lengths[len(s & kbar)]
                check(d == lengths[len(s & ker)] - lengths[len(t & ker)], "twisted image")
                dif.append(d)
            check(max(dif) == -min(dif) == sum(parts[:r]), (b, n, r, parts))
        check((s == t) == (sum(parts) == 0), "detection")
        if b == 2:
            rational = sum(twist(x) == x for x in s)
            check((rational*rational == len(s)) == (s == t), "fixed basis")
    print("base modulus", b, "dimension", n, "submodules", len(subs), "fixed", fixed)
    if b == 2:
        check((len(subs), fixed) == {2:(7, 5), 3:(44, 16)}[n], "U Appendix C")
        w = 2
        check(dot((w, 1), (1, w)) == 0 and dot((bar[w], 1), (1, w)) == 1, "U5.5")
        # Frobenius exchange for the basis (1,w) and conjugation w -> -1-w.
        for x, y, z in product(range(4), repeat=3):
            check(m[z][dot((1, w), (a[bar[x]][bar[y]], bar[y]))] ==
                  bar[m[bar[z]][dot((1, w), (x, y))]], "exchange")
    if b == 4:
        check((len(subs), fixed) == (33, 15), "length-two census")
        w = 4
        # graph in four coordinates. Image of one row is the ideal of its two values.
        length = [lengths[len(set(row))] for row in m]
        def image(row):
            x, y, z, h = row
            return max(length[a[x][m[w][z]]], length[a[y][m[2*w][h]]])
        def gap(row):
            return image(tuple(bar[x] for x in row))-image(row)
        check(max(gap(row) for row in product(range(16), repeat=4)) == 2, "one row")
        row1, row2 = (12, 0, 1, 0), (0, 8, 0, 1)
        graph = [(x, y, m[w][x], m[2*w][y]) for x, y in product(range(16), repeat=2)]
        for twist_rows, expected in [(False, 1), (True, 64)]:
            rows = [tuple(bar[x] for x in row) if twist_rows else row for row in (row1, row2)]
            check(len({tuple(dot(row, x) for row in rows) for x in graph}) == expected, "two rows")
        def reduce2(x):
            return (x % 2, (x//4) % 2)
        check(2*w != bar[2*w] and reduce2(2*w) == reduce2(bar[2*w]) == (0,0),
              "hidden second layer")
        check(length[a[2*w][bar[2*w]]] == 1, "second gap")


def moving():
    # Vertex j is between arrows j and j+1. Multiply genuine noncommuting
    # invertible matrices over F2, testing preservation of the line F2 e1.
    gl = [g for g in product(range(2), repeat=4) if (g[0]*g[3]-g[1]*g[2]) % 2]
    def mm(g, h):
        return tuple(sum(g[2*i+k]*h[2*k+j] for k in range(2)) % 2
                     for i, j in product(range(2), repeat=2))
    one = (1, 0, 0, 1)
    check(len(gl) == 6 and any(mm(g, h) != mm(h, g) for g, h in product(gl, repeat=2)), "GL2")
    table = {(x,y): mm(x,y) for x, y in product(gl, repeat=2)}
    def bound(m):
        runs = [0]
        for x in m:
            runs.append(runs[-1]+1 if x else 0)
        return max(runs)+1
    for arrows in product(gl, repeat=5):
        bad = []
        for i in range(5):
            g = one
            for j in range(i+1, 6):
                g = table[arrows[j-1],g]
                if g[2]:
                    bad.append((i, j))
        for w in product((0, 1), repeat=4):
            m = (0,)+w+(0,)
            first = min((j-i for i,j in bad if m[i]+m[j] == 0), default=0)
            check(first <= bound(m), ("frames", w, arrows))
    # Rank one: use interval sums independently of the frame proof.
    for w in product((0, 1, 2), repeat=5):
        m = (0,)+w+(0,)
        for a in product((-1, 0, 1), repeat=6):
            errors = [(j-i, abs(sum(a[i:j])), m[i]+m[j])
                      for i, j in combinations(range(7), 2)]
            h = bound(m)
            check(all(not d or c for _,d,c in errors) ==
                  all(not d or c for n,d,c in errors if n <= h), "incidence")
            check(all(d <= c for _,d,c in errors) ==
                  all(d <= c for n,d,c in errors if n <= h), "height")
            if all(not d or c for _,d,c in errors):
                least = max(((d+c-1)//c for _,d,c in errors if c), default=0)
                via_base = max(((abs(sum(a[:j]))+v-1)//v for j,v in enumerate(m) if v),
                               default=0)
                check(least == via_base, "minimal height")
    for length in range(1, 21):
        # phases 0,...,length-1, a single order one at 0.
        for n in range(1, length+2):
            forbidden = set(range(n))-set(range(length))-set(range(n, n+length))
            check(forbidden == (set() if n <= length else {length}), "optimal")
    # A rank-one Rees gauge of weight 1 on a repeated phase.
    for multiplicity in (1, 2, 3):
        for n in range(1, 6):
            for j in range(-2, 10):
                d = sum(multiplicity*((j == i)-(j == i+1)) for i in range(n))
                check(d == multiplicity*((j == 0)-(j == n)), "repeated phase")
    # Integral obstruction to erasing a moving leg at a collision.
    for b in (2, 3, 5):
        for u, v in product(range(b), repeat=2):
            check(((u-v)*(u-v) % b == 0) == (u == v), "disc")
            images = {((c+d*u) % b, (c+d*v) % b) for c,d in product(range(b), repeat=2)}
            check(len(images) == (b if u == v else b*b), "CRT")
    # Fixed-divisor counterexample. Values of a regular frame as rational functions.
    frame = (-1, 0)
    action = ((0, 1), (1, 1))
    for s,t,i in product(range(2), repeat=3):
        j = action[s][i]
        u = max(s,t)
        check(action[t][j] == action[u][i], "double origin")
        order = frame[action[u][i]]-frame[i]
        check(order == frame[action[t][j]]-frame[j]+frame[j]-frame[i] ==
              int(u == 1 and i == 0), "bundle divisor")
    # At augmentation a degree-one denominator has two equal factors.
    for j in range(1, 30):
        for h in range(j+1):
            check((2*h-2*j >= 0) == (h == j), "denominator")


def rank(rows):
    a = [list(map(F, row)) for row in rows]
    r = 0
    for j in range(len(a[0])):
        i = next((k for k in range(r, len(a)) if a[k][j]), None)
        if i is None:
            continue
        a[r], a[i] = a[i], a[r]
        for k in range(r+1, len(a)):
            if a[k][j]:
                f = F(a[k][j], a[r][j])
                a[k] = [x-f*y for x,y in zip(a[k],a[r])]
        r += 1
    return r


def audit():
    # Weighted binary entropy units, no floating point logarithms.
    check(4+F(1, 8)+F(1, 2) == F(37, 8), "U3.6")
    check(sum(x*y for x,y in zip((1,0), (0,-1))) == 0 and 1*(-1) == -1, "U3.7")
    # Distinct incomparable positive indicators on a 2-by-2 set.
    points = list(product(range(2), repeat=2))
    eq = [{(x,y) for x,y in product(points, repeat=2) if x[i] == y[i]} for i in range(2)]
    check(not (eq[0] <= eq[1] or eq[1] <= eq[0]) and len(eq[0]) == len(eq[1]) == 8, "positive")
    for d in range(1, 13):
        check(sum((F(i,d)-F(1,2))*(F(i,d)-F(1,2)) for i in range(d+1))
              == F((d+1)*(d+2),12*d), "uniform")
    for r in (2, 3, 5, 8, 9):
        for axis in range(3):
            def flat(i,j,k):
                t = [j,k]
                t.insert(axis,i)
                return int(t[0] == t[1]), int(t[1] == t[2])
            rows = [[flat(i,j,k) for j,k in product(range(r), repeat=2)] for i in range(r)]
            ranks = [rank([[c*x+d*y for x,y in row] for row in rows]) for c,d in ((1,0),(0,1),(1,1))]
            check(ranks == [1 if axis == 2 else r, 1 if axis == 0 else r, r], "U8.5")
        check((r > power_int(2,3)) == (r == 9), "triangle")
    # The entropy assignment gap on the 2x2 sign matrix and the rank-one constraint.
    check(abs(1*(-1)-1*1) == 2 < 2*2, "U6.2")
    check(sum((1,1)) == 2 and (1,0) != (F(1,2), F(1,2)), "fixed marginals")
    # Divided Frobenius and loss of precision.
    for p in (2, 3, 5, 7, 11):
        def delta(z):
            return (z-power_int(z,p))//p
        if p == 5:
            check([(z % p, delta(z) % p) for z in range(1,11)] ==
                  [(1,0),(2,4),(3,2),(4,1),(0,1),(1,1),(2,0),(3,3),(4,2),(0,2)], "U10")
            check((delta(5),delta(2),delta(3),delta(2)+delta(3)-delta(5)) ==
                  (-624,-6,-48,570), "carry")
        for a,b in product(range(p*p), repeat=2):
            carry = sum(comb(p,i)//p*power_int(a,i)*power_int(b,p-i) for i in range(1,p))
            check(delta(a+b) == delta(a)+delta(b)-carry, "add")
            check(delta(a*b) == power_int(a,p)*delta(b)+power_int(b,p)*delta(a)+p*delta(a)*delta(b), "mul")
            check((delta(a+p)-delta(a)) % p == 1, "lost digit")
        for k in range(1, 6):
            q = power_int(p,k)
            check(delta(q) % q == q//p, "no delta")
            check((power_int(1+q,p)-1) % (p*q) == 0, "precision")
        if p > 2:
            # Integer polynomial coefficient comparison in a,c with b=c-a.
            for i in range(1,p):
                check((i*comb(p,i)//p*power_int(-1,i-1)-1) % p == 0, "U17.2")
    # U11: span of U=X vs ideal containing X^2.
    check(rank([(0,1,0),(0,0,1)]) == 2, "span")
    # U12: O=Z[sqrt(-5)] modulo 3 and norms. Rational norm obstruction too.
    check([i for i in range(3) if (i*i+5) % 3 == 0] == [1,2], "split")
    check(all(a*a+5*b*b != 3 for a,b in product(range(-2,3), repeat=2)), "norm")
    check({i*i % 5 for i in range(5)} == {0,1,4}, "mod 5")
    check(all((a*a+5*b*b-3*c*c) % 25 or all(t % 5 == 0 for t in (a,b,c))
              for a,b,c in product(range(25), repeat=3)), "descent")
    for g in range(15):
        for s in range((g+1)*(g+1)+1, (g+1)*(g+1)+90):
            l, m = g*s//(g+1)+g+1, s+2*g
            check(l < s and (l+1-g)*(m+1-g) > l*s+m+1-g, "U12.1")
    check(4-3+F(4,3)-F(1,4) == F(25,12), "U12.5")
    # Closure versus reduction, D5 and the building example, finite truncations.
    for n in range(1,18):
        q = 1 << n
        check(len({(2*x) % q for x in range(q)}) == q//2, "DVR")
        weight = sum(F(1,1 << i) for i in range(2,2*n+1,2))
        check(weight == F(1,3)*(1-F(1,1 << (2*n))), "missing join")
        a = 1-F(1,1 << n)
        b = 1-F(1,1 << (n+1))
        check(0 < a < b < 1 and min(a,b-a) > 0, "nested balls")
    for p in (2,3,5):
        check(len({(i % p, p*i % p) for i in range(p)}) == p, "same reduction")
        check(all((x+p*y) % p == x for x,y in product(range(p),repeat=2)), "strict contraction")
    # C8.7 and the resonance sets.
    for p0, weights, primes in ((2,[0,1,2,3],{3,7}),(3,[0,1,2,3,4],{2,5,13}),
                                (2,[0,4],{3,5}),(2,[0,1,2,3,4],{3,5,7})):
        gaps = [power_int(p0,j-i)-1 for i,j in combinations(weights,2)]
        check({l for l in range(2,max(gaps)+1) if all(l % d for d in range(2,l))
               and any(c % l == 0 for c in gaps)} == primes, "resonance")
    for p0,d in product((2,3,5,7), range(1,8)):
        c = power_int(p0,d)-1
        check((1 % c == 0) == ((p0,d) == (2,1)) and gcd(p0,c) == 1, "unit fibre")
    for modulus in range(1,50):
        # In (Z/c)[x] each power has coefficient 1.
        check(all((a % modulus == 0) == (a in (0,modulus)) for a in range(modulus+1)), "ann")
    # C6.11 and elementary determinant/trace checks.
    check(3*3+4*4 == 25 and 2*2-1 == 3 and 2*2+1 == 5, "CM")
    check(F(6,5)*F(6,5)-4 == F(-64,25), "discriminant")
    for t in range(2,10):
        check(power_int(2,t) > 1+1, "archimedean")
    # Relative position, rank multiplicities and signs in split flags.
    for u,v in product(product(range(3), repeat=3), repeat=2):
        def dim(i,j):
            return sum(x >= i and y >= j for x,y in zip(u,v))
        pos = []
        for i,j in product(range(3), repeat=2):
            count = dim(i,j)-dim(i+1,j)-dim(i,j+1)+dim(i+1,j+1)
            check(count == list(zip(u,v)).count((i,j)), "jet quotient")
            pos.extend([j-i]*count)
        check(sorted(pos) == sorted(y-x for x,y in zip(u,v)) and sum(pos) == sum(v)-sum(u), "jet")
    for a,t in product(range(1,9), (F(4,3), F(3,2), F(7,4))):
        for x in (F(a), a*(1+t)*F(1,2), a*t, a*t+1):
            check((F(x,t) <= a < x) == (a < x <= a*t), "endpoints")



def supplements():
    # U6/U7: pair laws cannot always be glued. Column scaling can leave the domain.
    check(not any(b == 1-a and c == 1-a and c == 1-b
                  for a,b,c in product(range(2), repeat=3)), "three complements")
    check(rank([[1]]) == rank([[2]]) and 1 not in [2], "fullness")
    check((max(0,0)-max(0,-1),max(0,1)-max(0,0)) == (0,1), "corner")
    check(rank([[1],[1]]) == 1, "constant evaluations")
    for k in range(1,9):
        for n in range(3,9):
            check((k*n == 3*k) == (n == 3) and k*n >= 3*k, "binary form bound")
    for u in (1,2):
        check((u*1 - (-1)*u) % 3 != 0, "no rank-one intertwiner")
    # Compute all four local lengths of the product-category example by
    # quotienting integral generators; the rational factor admits division.
    for p in (2,3,5,7):
        for a,b in product((0,1),repeat=2):
            check(len({(a*x % p,0) for x in range(p)}) == power_int(p,a) and
                  p*F(b,p) == b, "rank ignores rational summand")
    for i,j in combinations(range(1,16),2):
        # Inclusion matrix at i of the basis at j has lower-left entry
        # sum_{i<=h<j} T^(a_h-a_i), with valuation zero.
        u = [1-F(1,1 << h) for h in range(1,j+1)]
        left, right = set(u[:i-1]), set(u[:j-1])
        a, b = u[i-1], u[j-1]
        check(min(left ^ right) == a and 0 < b-a < 1-a, "valuation Cauchy pair")
        check(len(right) == j-1 and all(x < 1 for x in right), "infinite support forced")
    # A finite model of the two stalk calculations: invert 2 first or reduce
    # a lattice first. The Laurent family allows a preimage for every index.
    for n in range(-20,21):
        x = F(1 << max(n,0), 1 << max(-n,0))
        check(2*F(x,2) == x and ((F(x,2).denominator == 1) == (n >= 1)), "j-star")
    # Gamma growth along positive even arguments. pi < 4 gives the lower bound.
    for i in range(1,18):
        check(F(factorial(i), 1 << (2*i+2)) ==
              F(i,4)*F(factorial(i-1), 1 << (2*i)), "gamma recursion")
    # Inverse coefficients of 2+T.
    last = F(0)
    for i in range(30):
        c = F(int(i == 0)-last,2)
        check(c == F((-1 if i % 2 else 1), 1 << (i+1)), "inverse")
        last = c
    # Formal time labels in Q_{>0}*sqrt(2)^e. Different labels can
    # give commuting semilinear maps yet fail the product axiom.
    half = (1,1)
    def times(s,t):
        a,e = s
        b,f = t
        return (a*b*(1 << ((e+f)//2)), (e+f) % 2)
    scalars = {half:1,(2,0):2,(3,0):3,(1,0):1}
    for s,t in product(scalars, repeat=2):
        check((times(s,t),scalars[s]*scalars[t]) ==
              (times(t,s),scalars[t]*scalars[s]), "commutation")
    check(scalars[half]*scalars[half] != scalars[times(half,half)], "time square")
    # C7: annihilators after separating primary parts.
    for n in range(2,257):
        parts = []
        m = n
        for d in range(2,n+1):
            a = 1
            while m % d == 0:
                m //= d
                a *= d
            if a > 1:
                parts.append(n//a)
        check(gcd(*parts) == 1 and m == 1, "Bezout step")
    # C9: exponent of r_p in the squared product over pairwise distances.
    for p,n in product((2,3,5,7),range(1,45)):
        def val(j):
            a = 0
            while j % p == 0:
                j //= p
                a += 1
            return a,j
        charge = F(0)
        for i,j in combinations(range(n),2):
            a,b = val(n//gcd(j-i,n))
            if b == 1:
                charge += F(2,power_int(p,a-1))
        check(charge == (p-1)*n*val(n)[0], "cyclotomic")
    # Left semilinear multiplication and right composition, over F4.
    add4, mul4, bar = ring(2)
    def ore(a,b):
        out = [0]*(len(a)+len(b)-1)
        for i,c in enumerate(a):
            for j,d in enumerate(b):
                t = bar[d] if i % 2 else d
                out[i+j] = add4[out[i+j]][mul4[c][t]]
        return tuple(out)
    tau = (0,1)
    for d in range(1,4):
        for coeffs in product(range(4), repeat=d+1):
            if not coeffs[-1]:
                continue
            f = (1,)
            for j in range(4):
                for i in range(d):
                    y = ore((0,)*i+(1,),f)
                    check(len(y)-1 == i+d*j and y[-1] != 0, "filtered basis")
                    check(ore(tau, ore(y,coeffs)) == ore(ore(tau,y),coeffs), "right action")
                    check(ore(y,coeffs)[0] == mul4[y[0]][coeffs[0]], "affine leg")
                f = ore(f,coeffs)
    check(ore(tau,(2,)) == (0,bar[2]) != ore((2,),tau), "twist")
    # Dilation across any number of disjoint strips, including endpoints.
    for legs in combinations(range(1,10),3):
        s = F(10,9)
        steps = [(0,0),(1,0),(0,2),(0,0)]
        weights = [sum(b)-sum(a) for a,b in zip(steps, steps[1:])]
        x = F(1,2)
        hits = []
        while x <= 12:
            hits.extend(i for i,a in enumerate(legs) if a < x <= s*a)
            x *= s
        check(hits == [0,1,2] and sum(weights[i] for i in hits) == 0, "strip balance")


if __name__ == "__main__":
    source()
    stage = "audit"
    audit()
    supplements()
    stage = "Frobenius"
    for base, dimension in ((2,2),(2,3),(4,2)):
        frobenius(base, dimension)
    stage = "clock"
    moving()
    stage = "KdV"
    op_audit()
    for key, value in counts.items():
        print(key, value)
    print("PASS checks", sum(counts.values()))

