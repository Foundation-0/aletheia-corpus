#!/usr/bin/env python3
"""Door 16. Exact, deterministic identities and counterexamples over Q."""
from fractions import Fraction as Q
from itertools import combinations, product
import json
from random import Random

# Door 9, with reversed last two indices for each negative blade.
LINES = ((0,1,2), (0,3,4), (0,5,6), (1,3,5), (1,6,4), (2,6,3), (2,5,4))
STEP = Q(2, 63)
CHI = 1 - STEP
RATE = CHI * (1 + STEP)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), Q(0))


def cross(u, v):
    require(len(u) == len(v) and len(u) > 0 and len(u) % 7 == 0, "block shape")
    result = [Q(0)] * len(u)
    for base in range(0, len(u), 7):
        for line in LINES:
            i, j, k = (base + index for index in line)
            for a, b, c in ((i,j,k), (j,k,i), (k,i,j)):
                result[c] += u[a]*v[b] - u[b]*v[a]
    return tuple(result)


def basis(i, d=7):
    return tuple(Q(i == j) for j in range(d))


def gram(rows):
    return tuple(tuple(dot(u, v) for v in rows) for u in rows)


def det2(u, v):
    return dot(u, u)*dot(v, v) - dot(u, v)**2


def prove_identities():
    # The output coefficients of each polynomial vanish. Sorting subscripts
    # identifies commutative monomials, including the repeated-index cases.
    e = [basis(i) for i in range(7)]
    pairs = list(product(range(7), repeat=2))
    c = {(i,j): cross(e[i], e[j]) for i,j in pairs}
    require(len({tuple(sorted(p)) for t in LINES for p in combinations(t, 2)}) == 21, "incidence")
    for (i,j), value in c.items():
        require(value == tuple(-x for x in c[j,i]), "antisymmetry coefficient")
    orth_u, orth_v, lagrange = {}, {}, {}

    def accumulate(table, key, value):
        table[key] = table.get(key, Q(0)) + value

    for (i,j), value in c.items():
        for k, coefficient in enumerate(value):
            accumulate(orth_u, (min(i,k), max(i,k), j), coefficient)
            accumulate(orth_v, (i, min(j,k), max(j,k)), coefficient)
        for k,l in pairs:
            key = (min(i,k), max(i,k), min(j,l), max(j,l))
            # coefficient of u_i v_j u_k v_l before like terms are collected
            err = dot(value, c[k,l]) - int(i == k and j == l) + int(i == j and k == l)
            accumulate(lagrange, key, err)
    for table, size in ((orth_u,196), (orth_v,196), (lagrange,784)):
        require(len(table) == size and not any(table.values()), "polynomial coefficient")
    return dict(antisymmetric_pairs=len(c), orthogonal_coefficients=[len(orth_u), len(orth_v)],
                lagrange_coefficients=len(lagrange))


def sample(rng, d):
    return tuple(Q(rng.randint(-31,31), rng.randint(1,19)) for _ in range(d))


def check_blocks(rng):
    for blocks in (1,2,6):
        for _ in range(96):
            u, v = sample(rng, 7*blocks), sample(rng, 7*blocks)
            w = cross(u, v)
            require(w == tuple(-x for x in cross(v,u)), "antisymmetry")
            require(dot(w,u) == dot(w,v) == 0, "orthogonality")
            rhs = sum(det2(u[i:i+7], v[i:i+7]) for i in range(0, len(u), 7))
            require(dot(w,w) == rhs, "block Lagrange")
    u, v = basis(0,14), basis(7,14)
    require(dot(cross(u,v),cross(u,v)) == 0 and det2(u,v) == 1, "global counterexample")
    return dict(block_counts=[1,2,6], samples_each=96, global_14D_counterexample=[0,1])


def separation():
    # Rows are role-ordered vertices, edges carry only Gram data.
    states = []
    for i,j,k in LINES:
        other = min(set(range(7)) - {i,j,k})
        sign = tuple(-1 if p in (i,other) else 1 for p in range(7))
        a = (basis(i), basis(j), basis(k))
        b = tuple(tuple(x*s for x,s in zip(row,sign,strict=True)) for row in a)
        require(sign.count(-1) == 2 and gram(a) == gram(b), "SO and Gram")
        fa, fb = (dot(cross(x,y),z) for x,y,z in (a,b))
        require(fa == 1 and fb == -1 and fa-fb >= 1, "signed margin")
        states.append(dict(A=a, B=b, gram=gram(a), diagonal=sign, scores=[fa, fb], gap=fa-fb))
    require(states[1]["diagonal"] == (-1,-1,1,1,1,1,1), "Door 9 witness")
    return states


def add(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))


def mul(s,a):
    return tuple(s*x for x in a)


def shear(a):
    return tuple(STEP*a[i+1] if i % 7 == 0 else Q(0) for i in range(len(a)))


def inf(a):
    return max(map(abs,a))


def apex_certificate(rng):
    # T(x) = chi (I+N)x + a m. N^2=0 and a=1-chi, so
    # x* = (I + chi/a N)m. The inverse is checked on a basis.
    require(0 < CHI < RATE < 1 and STEP+CHI == 1, "gate")
    for i in range(7):
        x = basis(i)
        nx = shear(x)
        require(inf(shear(nx)) == 0, "N squared")
        inverse = add(x,mul(CHI/STEP,nx))
        require(add(inverse,mul(-CHI/STEP,shear(inverse))) == x, "inverse")
    witness = (Q(1),)*7
    for blocks in (1,3):
        d = blocks*7
        for index in range(6):
            message = sample(rng,d)
            apex = add(message,mul(CHI/STEP,shear(message)))
            def coupled(x):
                return add(mul(CHI,add(x,shear(x))),mul(STEP,message))
            require(coupled(apex) == apex, "fixed point")
            v = sample(rng,d) if index else witness*blocks
            free, gated = v, add(apex,v)
            for k in range(129):
                power = add(v,mul(k,shear(v)))
                require(free == power and gated == add(apex,mul(CHI**k,power)), "all powers")
                op_norm = CHI**k*(1+k*STEP)
                err = inf(add(gated,mul(-1,apex)))
                require(err <= op_norm*inf(v) <= RATE**k*inf(v), "geometric envelope")
                if not index:
                    require(err == op_norm and inf(free) == 1+k*STEP, "sharp norm")
                free, gated = add(free,shear(free)), coupled(gated)
    return dict(step=STEP, chi=CHI, infinity_rate=RATE, sharp_power="(61/63)^k (1+2k/63)",
                drift_at_128=1+128*STEP, trajectories=12, powers_each=129)


def main():
    rng = Random(16063)
    result = dict(polynomials=prove_identities(), blocks=check_blocks(rng), states=separation(),
                  apex=apex_certificate(rng), status="PASS")
    print(json.dumps(result, default=str, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
