"""Exact straight-line program (SLP) for the META-01 family gap polynomial.

Mirrors the Lean list-polynomial functions verbatim (same list shapes, same trailing zeros), so
every emitted literal is exactly what the Lean kernel recomputes. Integer arithmetic only.
"""
import json
import sys

OPS = [0]


def add1(p, q):
    if not p:
        return list(q)
    if not q:
        return list(p)
    OPS[0] += 1
    return [p[0] + q[0]] + add1(p[1:], q[1:])


def smul1(c, p):
    OPS[0] += len(p)
    return [c * a for a in p]


def mul1(p, q):
    if not p:
        return []
    return add1(smul1(p[0], q), [0] + mul1(p[1:], q))


def add2(p, q):
    if not p:
        return [list(r) for r in q]
    if not q:
        return [list(r) for r in p]
    return [add1(p[0], q[0])] + add2(p[1:], q[1:])


def neg2(p):
    return [smul1(-1, a) for a in p]


def cmul2(a, q):
    return [mul1(a, b) for b in q]


def mul2(p, q):
    if not p:
        return []
    return add2(cmul2(p[0], q), [[]] + mul2(p[1:], q))


def norm1(p):
    # Lean: norm1 [] = []; norm1 (a :: p) = match norm1 p with | [] => if a = 0 then [] else [a] | r => a :: r
    if not p:
        return []
    r = norm1(p[1:])
    if not r:
        return [] if p[0] == 0 else [p[0]]
    return [p[0]] + r


def norm2(p):
    if not p:
        return []
    r0 = norm1(p[0])
    r = norm2(p[1:])
    if not r:
        return [] if not r0 else [r0]
    return [r0] + r


def spread1(p):
    r = []
    for a in p:
        r += [a, 0]
    return r


def pad1(e, p):
    return [0] * e + p


def spread2(e, p):
    return [pad1(e, spread1(r)) for r in p]


def shiftx(a, p):
    # Horner: shiftx a (r :: p) = add2 [r] (mul2 [[a], [1]] (shiftx a p))
    if not p:
        return []
    return add2([p[0]], mul2([[a], [1]], shiftx(a, p[1:])))


def shift1(a, p):
    if not p:
        return []
    return add1([p[0]], mul1([a, 1], shift1(a, p[1:])))


def shifty(a, p):
    return [shift1(a, r) for r in p]


class SLP:
    def __init__(self):
        self.vals = {}
        self.steps = []  # (name, op, args, cost)

    def prim(self, name, val):
        self.vals[name] = val
        self.steps.append((name, 'prim', [], 0))
        return name

    def op(self, name, kind, *args):
        OPS[0] = 0
        vs = [self.vals[a] if isinstance(a, str) else a for a in args]
        if kind == 'add':
            r = add2(vs[0], vs[1])
        elif kind == 'sub':
            r = add2(vs[0], neg2(vs[1]))
        elif kind == 'mul':
            r = mul2(vs[0], vs[1])
        elif kind == 'spread':
            r = spread2(args[0], vs[1])
        elif kind == 'shiftx':
            r = shiftx(args[0], vs[1])
        elif kind == 'shifty':
            r = shifty(args[0], vs[1])
        else:
            raise ValueError(kind)
        r = norm2(r)
        self.vals[name] = r
        self.steps.append((name, kind, list(args), OPS[0]))
        return name


def build():
    s = SLP()
    s.prim('q', [[], [1]])
    s.prim('z', [[0, 1]])
    s.prim('one', [[1]])
    s.prim('two', [[2]])
    s.prim('three', [[3]])
    s.prim('four', [[4]])
    s.prim('mtwo', [[-2]])
    # powers of q and z
    s.op('q2', 'mul', 'q', 'q'); s.op('q3', 'mul', 'q2', 'q'); s.op('q4', 'mul', 'q3', 'q')
    s.op('q5', 'mul', 'q4', 'q'); s.op('q6', 'mul', 'q3', 'q3'); s.op('q9', 'mul', 'q6', 'q3')
    s.op('q10', 'mul', 'q5', 'q5')
    s.op('z2', 'mul', 'z', 'z'); s.op('z3', 'mul', 'z2', 'z')
    # atoms
    s.op('q3z', 'mul', 'q3', 'z'); s.op('q6z2', 'mul', 'q6', 'z2')
    s.op('A_', 'add', 'one', 'q3z'); s.op('A', 'add', 'A_', 'q6z2')
    s.op('q4z2', 'mul', 'q4', 'z2'); s.op('qp1', 'add', 'q', 'one'); s.op('qp1z', 'mul', 'qp1', 'z')
    s.op('b_', 'add', 'q4z2', 'qp1z'); s.op('b', 'sub', 'b_', 'one')
    s.op('a', 'sub', 'q3z', 'one')
    s.op('q4z', 'mul', 'q4', 'z'); s.op('v', 'sub', 'q4z', 'one')
    s.op('q10z3', 'mul', 'q10', 'z3'); s.op('f', 'sub', 'q10z3', 'one')
    # J(x) = (q x - 1)(x - 1) at x = qz, q^5 z^2, q^9 z^3
    for nm, x in (('J1', None), ('J5', None), ('J9', None)):
        pass
    s.op('qz', 'mul', 'q', 'z'); s.op('qqz', 'mul', 'q', 'qz')
    s.op('J1l', 'sub', 'qqz', 'one'); s.op('J1r', 'sub', 'qz', 'one'); s.op('J1', 'mul', 'J1l', 'J1r')
    s.op('q5z2', 'mul', 'q5', 'z2'); s.op('qq5z2', 'mul', 'q', 'q5z2')
    s.op('J5l', 'sub', 'qq5z2', 'one'); s.op('J5r', 'sub', 'q5z2', 'one'); s.op('J5', 'mul', 'J5l', 'J5r')
    s.op('q9z3', 'mul', 'q9', 'z3'); s.op('qq9z3', 'mul', 'q', 'q9z3')
    s.op('J9l', 'sub', 'qq9z3', 'one'); s.op('J9r', 'sub', 'q9z3', 'one'); s.op('J9', 'mul', 'J9l', 'J9r')
    # W = z (q+1) (q^2 z - 1) v^2
    s.op('q2z', 'mul', 'q2', 'z'); s.op('q2zm1', 'sub', 'q2z', 'one')
    s.op('v2', 'mul', 'v', 'v')
    s.op('W1', 'mul', 'z', 'qp1'); s.op('W2', 'mul', 'W1', 'q2zm1'); s.op('W', 'mul', 'W2', 'v2')
    atoms = ['q', 'z', 'A', 'b', 'a', 'v', 'f', 'J1', 'J5', 'J9', 'W']
    # H-layer (atoms as leaves)
    s.op('Af', 'mul', 'A', 'f'); s.op('Am1', 'sub', 'A', 'one')
    s.op('fa', 'mul', 'four', 'a'); s.op('fqa', 'mul', 'fa', 'q')
    # H0 = fqa*A*Am1*f*W + fa*(Af*(Af - v)*J1 - 2*b*v*J5*Af + b*(b+1)*v2*J9)
    s.op('AAm1', 'mul', 'A', 'Am1'); s.op('AAm1f', 'mul', 'AAm1', 'f'); s.op('p0', 'mul', 'fqa', 'AAm1f')
    s.op('p0W', 'mul', 'p0', 'W')
    s.op('Afmv', 'sub', 'Af', 'v'); s.op('X1', 'mul', 'Af', 'Afmv'); s.op('X1J', 'mul', 'X1', 'J1')
    s.op('bv', 'mul', 'b', 'v'); s.op('tbv', 'mul', 'two', 'bv'); s.op('tbvJ5', 'mul', 'tbv', 'J5')
    s.op('X2', 'mul', 'tbvJ5', 'Af')
    s.op('bp1', 'add', 'b', 'one'); s.op('bbp1', 'mul', 'b', 'bp1'); s.op('bbv2', 'mul', 'bbp1', 'v2')
    s.op('X3', 'mul', 'bbv2', 'J9')
    s.op('Y0a', 'sub', 'X1J', 'X2'); s.op('Y0', 'add', 'Y0a', 'X3'); s.op('faY0', 'mul', 'fa', 'Y0')
    s.op('H0', 'add', 'p0W', 'faY0')
    # H1 = -(2*fqa*Am1*v)*W + fa*(-(v*(2*Af - v))*J1 + 2*b*v2*J5)
    s.op('tfqa', 'mul', 'two', 'fqa'); s.op('tfqaAm1', 'mul', 'tfqa', 'Am1'); s.op('p1n', 'mul', 'tfqaAm1', 'v')
    s.op('p1nW', 'mul', 'p1n', 'W')
    s.op('tAf', 'mul', 'two', 'Af'); s.op('tAfmv', 'sub', 'tAf', 'v'); s.op('Z1', 'mul', 'v', 'tAfmv')
    s.op('Z1J', 'mul', 'Z1', 'J1')
    s.op('tbv2', 'mul', 'tbv', 'v'); s.op('Z2', 'mul', 'tbv2', 'J5')
    s.op('Y1', 'sub', 'Z2', 'Z1J'); s.op('faY1', 'mul', 'fa', 'Y1')
    s.op('H1', 'sub', 'faY1', 'p1nW')
    # H2 = v2*W + fa*v2*J1
    s.op('v2W', 'mul', 'v2', 'W'); s.op('v2J1', 'mul', 'v2', 'J1'); s.op('fav2J1', 'mul', 'fa', 'v2J1')
    s.op('H2', 'add', 'v2W', 'fav2J1')
    # (q, y) layer: z -> y^2, t = c y^3
    s.op('H0y', 'spread', 0, 'H0'); s.op('H1y', 'spread', 3, 'H1'); s.op('H2y', 'spread', 6, 'H2')
    s.op('c5', 'mul', 'two', 'q5'); s.op('c4', 'mul', 'two', 'q4'); s.op('c3', 'mul', 'three', 'q')
    s.op('cA', 'sub', 'c5', 'c4'); s.op('cB', 'sub', 'cA', 'q3'); s.op('cC', 'add', 'cB', 'c3')
    s.op('cc', 'add', 'cC', 'one')
    s.op('cc2', 'mul', 'cc', 'cc')
    s.op('G1', 'mul', 'H1y', 'cc'); s.op('G2', 'mul', 'H2y', 'cc2')
    s.op('Gs', 'add', 'H0y', 'G1'); s.op('Gt', 'add', 'Gs', 'G2'); s.op('Gu', 'mul', 'mtwo', 'Gt')
    s.op('Gx', 'shiftx', 2, 'Gu'); s.op('gap', 'shifty', 1, 'Gx')
    return s


if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    s = build()
    tot = 0
    for nm, k, args, c in s.steps:
        tot += c
        v = s.vals[nm]
        print(f'{nm:8s} {k:7s} cost={c:7d} dims=({len(v)},{max((len(r) for r in v), default=0)}) maxbits={max((abs(x).bit_length() for r in v for x in r), default=0)}')
    print('total', tot)
