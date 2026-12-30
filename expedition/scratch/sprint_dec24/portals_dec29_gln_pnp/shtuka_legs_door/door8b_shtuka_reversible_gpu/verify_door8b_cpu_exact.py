"""Door 8B rational witnesses. No numerical libraries or floating point."""
from fractions import Fraction as Q


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def matrix(rows):
    return tuple(tuple(Q(x) for x in row) for row in rows)


def eye(n):
    return matrix([[int(i == j) for j in range(n)] for i in range(n)])


def trans(a):
    return tuple(zip(*a, strict=True))


def mul(a, b, *rest):
    check(len(a[0]) == len(b), "dimensions")
    cols = trans(b)
    result = tuple(tuple(sum((x*y for x, y in zip(row, col, strict=True)), Q(0))
                         for col in cols) for row in a)
    return mul(result, *rest) if rest else result


def add(a, b, sign=1):
    return tuple(tuple(x + sign*y for x, y in zip(u, v, strict=True))
                 for u, v in zip(a, b, strict=True))


def inverse(a):
    n = len(a)
    rows = [list(x+y) for x, y in zip(a, eye(n), strict=True)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        check(pivot is not None, "singular")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        diag = rows[j][j]
        rows[j] = [v/diag for v in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [x-rows[i][j]*y for x, y in zip(rows[i], rows[j], strict=True)]
    out = matrix(row[n:] for row in rows)
    check(mul(a, out) == eye(n), "inverse")
    return out


def rotor(w, x, y, z):
    return matrix(((w, x, y, z), (-x, w, -z, y), (-y, z, w, -x), (-z, -y, x, w)))


def gram(x):
    return mul(x, trans(x))


def main():
    unit = eye(4)
    skew = rotor(0, 1, 2, -3)
    check(add(skew, trans(skew)) == matrix([[0]*4]*4), "skew")
    cayley = mul(add(unit, skew, -1), inverse(add(unit, skew)))
    check(cayley == rotor(*cayley[0]), "Cayley quaternion")
    frames = (unit, cayley, rotor(0, 1, 0, 0), rotor(*([Q(1, 2)]*4)))
    for u in frames:
        for v in frames:
            check(gram(mul(trans(u), v)) == unit, "relative value transport")
    check(mul(*frames) != mul(*reversed(frames)), "noncommuting")
    print("PASS Cayley, SU(2), 16 frozen relative frames and noncommutation")
    # A = B^T B for invertible B, so H = W W^T with W = B^-1.
    b = matrix(((2, 1, 0, 1), (0, 3, 2, 0), (0, 0, 1, 2), (0, 0, 0, 4)))
    a = mul(trans(b), b)
    w = inverse(b)
    h = inverse(a)
    x = matrix(((2, -1, 3, 5), (1, 3, 4, 1), (-2, 0, 1, 4)))
    check(h == gram(w) and mul(a, h) == unit, "stationarity")
    shear = matrix(((1, 2, 0, 1), (0, 1, -3, 0), (0, 0, 1, 1), (0, 0, 0, 1)))
    for p in (cayley, shear, mul(cayley, shear)):
        hp = inverse(mul(trans(p), a, p))
        pi = inverse(p)
        check(hp == mul(pi, h, trans(pi)), "congruence")
        check(mul(x, p, hp, trans(p), trans(x)) == mul(x, h, trans(x)), "Gram")
        wp = mul(pi, w, frames[-1])
        q = mul(b, p, wp)
        check(gram(wp) == hp and gram(q) == unit, "residual frame")
        check(mul(x, p, wp, trans(q), cayley, q) == mul(x, w, cayley, q), "aligned leg")
    check(gram(mul(x, shear)) != gram(x), "uncalibrated witness")
    print("PASS LogDet stationarity, O and SL pullbacks, residual frame, wrong-metric witness")
    start = mul(x, w)
    g0 = gram(start)
    state = start
    tape = []
    for step in range(1, 1025):
        before = state
        if (step-1) % 4 == 0:
            gate = frames[2+int(len(tape) % 3 == 0)]
            state = mul(state, gate)
            tape.append(gate)
            check(gram(state) == g0, "prefix Gram")
        else:
            check(state is before, "silent band")
    for gate in reversed(tape):
        state = mul(state, trans(gate))
    check(len(tape) == 256 and state == start, "reverse")
    print("PASS 1024 prefixes, 256 legs, Gram drift = 0, reverse error = 0")
    born = mul(start, cayley)
    old = matrix(((1, 2), (2, -1), (0, 3), (-1, 1)))
    zeros = matrix([[0, 0]]*4)
    expanded = tuple(u+v for u, v in zip(start, born, strict=True))
    logits = mul(start, old)
    check(mul(expanded, old+zeros) == logits, "zero shock")
    check(mul(trans(born), logits) != zeros, "outgoing derivative witness")
    check(mul(logits, trans(zeros)) == matrix([[0]*4]*3), "incoming derivative")
    print("PASS zero-shock identity, nonzero outgoing and zero incoming derivative witness")


if __name__ == "__main__":
    main()
