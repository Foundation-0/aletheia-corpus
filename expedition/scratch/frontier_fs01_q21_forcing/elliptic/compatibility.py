"""Finite consistency checks on the transfer consequence, using exact integer sums."""
from functools import lru_cache
from math import comb


def valuation(x, p, bound):
    i = 0
    while i < bound and x % p == 0:
        x //= p
        i += 1
    return i


def solve(rows, p):
    """Eliminate over Z/(p^e), normalizing each congruence's own precision."""
    e = max(precision for row, value, precision in rows)
    modulus = p**e
    matrix = [[(x*p**(e-precision)) % modulus for x in row + [value]]
              for row, value, precision in rows]
    n = len(matrix[0]) - 1
    pivots = []
    while n:
        precision, i, j = min((valuation(row[j], p, e), i, j)
                              for i, row in enumerate(matrix) for j in range(n))
        if precision == e:
            break
        num = p**precision
        pivot = matrix.pop(i)
        if pivot[-1] % num:
            raise ValueError(("incompatible pivot", pivot, e, p, precision))
        inv = pow(pivot[j]//num, -1, modulus)
        pivot = [((x//num)*inv) % modulus for x in pivot]
        pivot.pop(j)
        pivots.append((j, pivot))
        for i, row in enumerate(matrix):
            multiplier = row.pop(j)
            matrix[i] = [(x-multiplier*c) % modulus for x, c in zip(row, pivot)]
        n -= 1
    if any(row[-1] for row in matrix):
        raise ValueError(("inconsistent system", e, p, matrix))
    result = [0]*n
    for j, row in reversed(pivots):
        result.insert(j, (row[-1]-sum(x*c for x,c in zip(result, row))) % modulus)
    for row, value, precision in rows:
        if (sum(x*c for x,c in zip(result, row))-value) % (p**precision):
            raise ValueError(("residual", row, value, precision, result))
    return result, e


@lru_cache(maxsize=4096)
def central(k):
    return comb(2*k,k)


@lru_cache(maxsize=4096)
def original(m, s, x):
    v, u, high = 0, 0, 0
    upper = m*x
    for k in range(x+1):
        h = s*k
        first = comb(upper+h,h)
        weight = (-4)**(x-k)*comb(x,k)*central(k)
        v += weight*first
        if k == x:
            continue
        beta = (k-x)*weight//x
        first_diff = first*upper//(h+1)
        u += beta*first_diff
        second_diff = (first+first_diff)*upper//(h+2)
        if s == 3:
            high += beta*second_diff
        else:
            third_diff = (first+first_diff+second_diff)*upper//(h+3)
            high += beta*(third_diff-upper*second_diff)
    return v, u, high


def trace(p, s):
    count = sum((y*y - (x**3+1 if s==3 else x**3-x)) % p == 0
                for x in range(p) for y in range(p))
    return p-count


def check(p, s):
    # Unknowns are the high-column-scaled entries of M,H,J,D for each m.
    # The sole nonzero M entry of each row is shared across all m.
    ms = (1, 2, p-1)
    matrix_rows = []
    tested = 0
    for i, m in enumerate(ms):
        observation_rows = []
        samples = sorted({*(range(1, p+2)), p, 2*p, 3*p, *( [p*p] if p <= 7 else [])})
        for x in samples:
            y = p*x
            depth = valuation(y,p,64)
            v, a, b = original(m,s,x)
            new_v, new_a, new_b = original(m,s,y)
            observation_rows.append(([y*a, y*p*b, y*y*a, y*y*p*b],new_v-v,3*depth))
            for rowid, target in enumerate((new_a, new_b)):
                row = [0]*(2+4*len(ms))
                coordinate = rowid if p%s==1 else 1-rowid
                row[rowid] = (a,p*b)[coordinate]
                start = 2+4*i+2*rowid
                row[start:start+2] = [y*a,y*p*b]
                matrix_rows.append((row,target,2*depth))
            tested += 1
        solve(observation_rows,p)
    # A determinant and trace check on the fitted leading entries.
    sol, e = solve(matrix_rows,p)
    if p%s==1:
        h, k = sol[0], p*sol[1]
        computed_trace, determinant = h+k, h*k
    else:
        computed_trace, determinant = 0, -p*sol[0]*sol[1]
    expected = trace(p,s)
    exponent = max(0, min(valuation(determinant-p,p,e), valuation(computed_trace-expected,p,e)))
    if exponent < 2:
        raise ValueError(("leading trace/determinant", p,s,sol[:2],expected,exponent))
    print(f"p={p} s={s} samples={tested} trace={expected} compatible modulus exponent={exponent}")
    return tested


if __name__ == "__main__":
    total = sum(check(p,s) for p in (5,7,11,13,17,19) for s in (3,4))
    print(f"Passed simultaneous congruences at {total} scales, {3*total} equations.")
