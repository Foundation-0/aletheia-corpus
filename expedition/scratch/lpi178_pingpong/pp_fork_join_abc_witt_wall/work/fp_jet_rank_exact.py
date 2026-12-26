"""Rebuild integer Witt translates, then eliminate their coefficient columns over prime fields."""
from fractions import Fraction as F
from math import comb
from itertools import product


def check(condition, explanation):
    if not condition:
        raise ArithmeticError(explanation)


def weight(a, w):
    return sum(i*j for i, j in zip(a, w, strict=True))


def simplex(w, t):
    if not w:
        if t >= 0:
            yield ()
        return
    for h in range(t//w[-1]+1):
        for a in simplex(w[:-1], t-h*w[-1]):
            yield a+(h,)


def multiply(f, h, w, limit, p=0):
    out = {}
    for a, c in f.items():
        for b, d in h.items():
            ab = tuple(i+j for i, j in zip(a, b, strict=True))
            if weight(ab, w) < limit:
                out[ab] = out.get(ab, 0)+c*d
    if p:
        out = {e: c % p for e, c in out.items()}
    return {e: c for e, c in out.items() if c}


def power(f, k, w, g):
    h = {(0,)*len(w): 1}
    while k:
        if k % 2:
            h = multiply(h, f, w, g)
        k //= 2
        if k:
            f = multiply(f, f, w, g)
    return h


def witt(p, w, g, a):
    # Each ghost of the integer a is a. Work in Z[Y]/(weight >= g).
    coords = []
    for j, q in enumerate(w):
        z = {(0,)*len(w): a}
        for i, u in enumerate(w[:j+1]):
            if q < g:
                e = tuple(q//u if i == k else 0 for k in range(len(w)))
                z[e] = z.get(e, 0)+u
            if i < j:
                for e, c in power(coords[i], q//u, w, g).items():
                    z[e] = z.get(e, 0)-u*c
        check(all(c % q == 0 for c in z.values()), 'ghost division')
        coords.append({e: c//q for e, c in z.items() if c})
    return [{e: c % p for e, c in f.items() if c % p} for f in coords]


def translate_columns(p, w, g, a, basis):
    z = witt(p, w, g, a)
    cache = {(0,)*len(w): {(0,)*len(w): 1}}
    for b in basis:
        if any(b):
            i = next(j for j, c in enumerate(b) if c)
            prev = b[:i]+(b[i]-1,)+b[i+1:]
            cache[b] = multiply(cache[prev], z[i], w, g, p)
        yield cache[b]


def rank(p, columns):
    pivots = {}
    for col in columns:
        v = col.copy()
        while v:
            i = min(v)
            c = v[i]
            if i not in pivots:
                inv = pow(c, -1, p)
                pivots[i] = {j: d*inv % p for j, d in v.items()}
                break
            for j, d in pivots[i].items():
                x = (v.get(j, 0)-c*d) % p
                if x:
                    v[j] = x
                else:
                    v.pop(j, None)
    return len(pivots)


def stack(p, blocks):
    return rank(p, ({(i, e): c for i, part in enumerate(col) for e, c in part.items()}
                    for col in zip(*blocks, strict=True)))


def prefix_ranks(p, w, g, basis):
    # Pack each row in base 256. Adding (p-c)*pivot cannot carry for p <= 7.
    check((p-1)*p < 256, 'byte width')
    n = len(basis)
    reduce_bytes = bytes(j % p for j in range(256))
    pivots = {}
    for a in range(p):
        rows = {}
        if len(pivots) < n:
            for b, col in enumerate(translate_columns(p, w, g, a, basis)):
                for e, c in col.items():
                    if e not in rows:
                        rows[e] = bytearray(n)
                    rows[e][b] = c
        for raw in rows.values():
            v = int.from_bytes(raw, 'big')
            while v:
                i = (v.bit_length()-1)//8
                c = v >> (8*i)
                if i not in pivots:
                    out = (v*pow(c, -1, p)).to_bytes(i+1, 'big').translate(reduce_bytes)
                    pivots[i] = int.from_bytes(out, 'big')
                    break
                out = (v+(p-c)*pivots[i]).to_bytes(i+1, 'big').translate(reduce_bytes)
                v = int.from_bytes(out, 'big')
        yield len(pivots)


def grid(p, ell, g, T):
    m = 2**ell
    w = tuple(p**i for i in range(m+1))
    basis = list(simplex(w, T))
    h = len(list(simplex(w, g-1)))
    ranks = list(prefix_ranks(p, w, g, basis))
    for q, r in enumerate(ranks, 1):
        check(r <= min(len(basis), q*h), 'dimension')
        if T >= q*g-1:
            check(r == q*h, 'Hermite')
    # C <= T outside the first coordinate, restricted Taylor Wronskian at 1
    outside = [b for b in basis if not b[0]]
    wr = rank(p, ({e: c for e, c in col.items() if not e[0]}
                  for col in translate_columns(p, w, T+1, 1, outside)))
    check(wr == len(outside), 'Wronskian')
    print(p, ell, m, g, T, len(basis), h, ','.join(map(str, ranks)), wr)


def two(p, T, allowed):
    w = (1, p)
    basis = list(simplex(w, T))
    blocks = [[{e: c for e, c in col.items() if not allowed(*e)}
               for col in translate_columns(p, w, T+1, a, basis)] for a in (0, 1)]
    return len(basis), stack(p, blocks)


def binary(g, T, cap):
    basis = [(i, j) for i, j in simplex((1, 2), T)
             if not cap or i+4*j <= T+g]
    def columns():
        for i, j in basis:
            v = {}
            if i+2*j < g:
                v[0, i, j] = 1
            for a in range(i+1):
                for b in range(j+1):
                    if a+j+b < g and comb(i, a)*comb(j, b) % 2:
                        v[1, a+j-b, b] = 1
            yield v
    return len(basis), rank(2, columns())


def aux(p, D, M):
    def ok(i, j):
        for e in range(1-p, p):
            if e and (D-min(D*e, M*e))*p+e*(i+p*j)-p*j < 0:
                return False
        return True
    return two(p, p*M, ok)


def cutoff(t, ell):
    d = 3200*ell+6900
    gap = d-(t+2)*11799
    if gap <= 0:
        return None
    r = max(2, -(-8*d*(t+2)//gap))
    m = 2**ell
    M = 2*d+11799
    K = -(-(20*(r+m)+1)*r//d)
    N = K*M
    u = N.bit_length()
    y = 1+(m+1)*u
    b = 2**35*25*(15*r+18)*(m+1)
    check(2*m+1 < N+1 and (20*(r+m)+1)*r <= K*d, 'ratio')
    check(8*d*(t+2) <= r*gap and 2**u >= N+1, 'parameters')
    check(max(256*(m+1), 15*r+18, K*d*r+r+m,
              K*(d*r+(r+1)*M)+r+m).bit_length() <= y, 'atlas')
    old = 1+(m+2)*(2*(m+1)*N+2).bit_length()
    # necessary bound from degree >= N^m, Y^2 >= 2*degree+2
    lower = (b*(m//2)*(u-1)).bit_length()
    return (b*y-1).bit_length(), ell, r, u, (b*old-1).bit_length(), lower


def main():
    print('p l m g T C H ranks(1..p) Wr')
    for p in (2, 3, 5, 7):
        for ell, g, T in [(0, p, 2*p), (0, 2*p, 4*p), (1, p*p, p*p),
                          (1, p*p, 2*p*p), (2, 8, 16)]:
            grid(p, ell, g, T)
    print('p T columns ranks(1..p) critical')
    for p in (3, 5, 7, 11, 13):
        for T in (2*p-2, 2*p-1, 2*p):
            b = list(simplex((1, p), T))
            ranks = list(prefix_ranks(p, (1, p), p, b))
            check(ranks[2] == min(len(b), 3*p)-int(T == 2*p-1), 'triple')
            if p > 3 and T == 2*p-1:
                check(ranks[3] == len(b), 'four centres')
            print(p, T, len(b), ','.join(map(str, ranks)))
    print('p D M columns rank')
    for p, D in product((2, 3, 5, 7), (1, 2)):
        for M in (D, D+1):
            print(p, D, M, *aux(p, D, M))
    print('g free(T,C-,R-,C,R) capped(T,C-,R-,C,R)')
    for g in range(1, 26):
        results = []
        for cap, T in [(False, (4*g+2)//3), (True, (7*g+4)//5)]:
            c0, r0 = binary(g, T-1, cap)
            c, r = binary(g, T, cap)
            check(r0 == c0 and r < c, 'binary')
            results.append(','.join(map(str, [T, c0, r0, c, r])))
        print(g, *results)
    print('t E l r u stock_dyadic necessary_at_tuple global_lower')
    for t in (0, 1, 2, 3, 5, 11, 15, 41, 42):
        start = max(6, ((t+2)*11799-6900)//3200+1)
        best = min(cutoff(t, ell) for ell in range(start, start+9))
        low = min(cutoff(t, ell)[-1] for ell in range(start, start+9))
        ell = start+9
        # Uniform tail bound uses r >= 2 and N > 80*m.
        check((2**35*25*48*(2**ell+1)*2**(ell-1)*(ell+6)).bit_length() >= low, 'tail')
        print(t, *best, low)
    # log 2 via the atanh series, and rational auxiliary budget.
    lo = sum(F(2, (2*j+1)*3**(2*j+1)) for j in range(8))
    hi = lo+F(2*9, 8*17*3**17)
    check(F(69, 100) < lo < hi < F(694, 1000), 'log')
    check(F(79, 100)**3 < F(1, 2) < F(4, 5)**3, 'cube')
    check(5**3 < 2**7, 'log five')
    check(sum(F(1, i) for i in range(1, 65))-6*hi-F(1, 128) > F(57, 100), 'harmonic')
    mu = F(57, 100)/hi-1/(64*lo)-F(2, 256)
    # upper bound for two excesses and the three signs after skipping +1
    cost = F(3)+F(5, 10000)-mu+F(2, 5)/lo+(7-2*F(79, 100)/hi)/4
    check(2**64 > 10000 and 4*5 < 256**64//10000, 'rounding')
    check(4*64+97 < 375 and 375*512 == 3000*64, 'chart ratio')
    check(mu > F(79, 100) and cost < 4, 'auxiliary cost')
    print('mu_lower', mu, 'cost_upper', cost, 'slack', 4-cost)


if __name__ == '__main__':
    main()
