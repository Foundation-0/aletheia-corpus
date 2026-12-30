"""Exhaustive exact search: weight<=4 group-algebra codes over every group of order 25..27.

For each group K (all 9 isomorphism types of order 25, 26, 27) and every B in F_2[K] of
weight 1..4 containing the identity (WLOG by translation), compute the right-multiplication
kernel code ker(x -> x*B) and the transposed kernel ker(x -> x*B^*), B^* = {b^-1}.
Report every B whose kernels BOTH have dimension >= 6 and minimum distance >= 12.
Integer/bitmask arithmetic only.
"""
import itertools, sys

def cyclic(n):
    return list(range(n)), (lambda a, b: (a + b) % n), 0
def product(G1, G2):
    e1, m1, i1 = G1; e2, m2, i2 = G2
    els = [(a, b) for a in e1 for b in e2]
    return els, (lambda x, y: (m1(x[0], y[0]), m2(x[1], y[1]))), (i1, i2)
def dihedral(n):
    els = [(i, j) for i in range(n) for j in range(2)]
    return els, (lambda x, y: ((x[0] + (y[0] if x[1] == 0 else -y[0])) % n, (x[1] + y[1]) % 2)), (0, 0)
def heisenberg3():
    els = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]
    return els, (lambda x, y: ((x[0]+y[0]) % 3, (x[1]+y[1]) % 3, (x[2]+y[2]+x[0]*y[1]) % 3)), (0, 0, 0)
def c9_semi_c3():
    els = [(a, b) for a in range(9) for b in range(3)]
    return els, (lambda x, y: ((x[0] + pow(4, x[1], 9) * y[0]) % 9, (x[1] + y[1]) % 3)), (0, 0)

GROUPS = {
    "C25": cyclic(25), "C5xC5": product(cyclic(5), cyclic(5)),
    "C26": cyclic(26), "D13": dihedral(13),
    "C27": cyclic(27), "C9xC3": product(cyclic(9), cyclic(3)),
    "C3^3": product(product(cyclic(3), cyclic(3)), cyclic(3)),
    "Heis3": heisenberg3(), "C9:C3": c9_semi_c3(),
}

def tables(G):
    els, mul, e = G
    idx = {g: i for i, g in enumerate(els)}
    n = len(els)
    M = [[idx[mul(a, b)] for b in els] for a in els]
    one = idx[e]
    inv = [next(j for j in range(n) if M[i][j] == one) for i in range(n)]
    return n, M, one, inv

def check_group(n, M, one, inv):
    # associativity + identity + inverses (exact group axioms)
    for a in range(n):
        if M[a][one] != a or M[one][a] != a or M[a][inv[a]] != one:
            return False
        for b in range(n):
            for c in range(n):
                if M[M[a][b]][c] != M[a][M[b][c]]:
                    return False
    return True

def kernel_basis(rows, n):
    # rows: list of n-bit ints, each row = one linear functional (x . row) over F_2.
    # Return a basis (bitmasks over coordinates) of {x : x . row = 0 for all rows}.
    piv = {}
    for r in rows:
        for c in range(n):
            if not (r >> c) & 1:
                continue
            if c in piv:
                r ^= piv[c]
            else:
                # reduce existing pivots by r? keep echelon simple: store and eliminate later
                piv[c] = r
                break
    # full reduction
    cols = sorted(piv)
    for c in cols:
        for d in cols:
            if d != c and (piv[d] >> c) & 1:
                piv[d] ^= piv[c]
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = 1 << f
        for c in cols:
            if (piv[c] >> f) & 1:
                v |= 1 << c
        basis.append(v)
    return basis

def min_weight(basis, bound):
    """Return the minimum weight of a nonzero codeword, stopping early below bound."""
    best = None
    k = len(basis)
    # Gray-code enumeration
    w = 0
    for i in range(1, 1 << k):
        bit = (i & -i).bit_length() - 1
        w ^= basis[bit]
        pc = bin(w).count("1")
        if best is None or pc < best:
            best = pc
            if best < bound:
                return best
    return best

def right_mult_rows(n, M, B):
    # (x*B)(g) = sum_{b in B} x(g b^-1); functional for output coordinate g has support {g b^-1}.
    return None

def search(name, G, maxw=4, need_k=6, need_d=12):
    n, M, one, inv = tables(G)
    if not check_group(n, M, one, inv):
        raise ValueError(f"{name}: not a group")
    hits, tested, dimhits = [], 0, 0
    others = [g for g in range(n) if g != one]
    for w in range(1, maxw + 1):
        for rest in itertools.combinations(others, w - 1):
            B = (one,) + rest
            tested += 1
            # right multiplication x -> x*B : output coord g = sum_b x(g * b^-1)
            rowsR = []
            for g in range(n):
                r = 0
                for b in B:
                    r ^= 1 << M[g][inv[b]]
                rowsR.append(r)
            kb = kernel_basis(rowsR, n)
            if len(kb) < need_k:
                continue
            dimhits += 1
            d1 = min_weight(kb, need_d)
            if d1 < need_d:
                continue
            Bs = tuple(inv[b] for b in B)
            rowsT = []
            for g in range(n):
                r = 0
                for b in Bs:
                    r ^= 1 << M[g][inv[b]]
                rowsT.append(r)
            kt = kernel_basis(rowsT, n)
            if len(kt) < need_k:
                continue
            d2 = min_weight(kt, need_d)
            if d2 >= need_d:
                hits.append((B, len(kb), d1, len(kt), d2))
    return n, tested, dimhits, hits

if __name__ == "__main__":
    total = 0
    for name, G in GROUPS.items():
        n, tested, dimhits, hits = search(name, G)
        total += tested
        print(f"{name:7s} order={n} tested={tested} dim>=6={dimhits} hits(dim>=6,d>=12 both sides)={len(hits)}")
        for h in hits[:5]:
            print("   HIT", h)
    print("total_tested", total)
