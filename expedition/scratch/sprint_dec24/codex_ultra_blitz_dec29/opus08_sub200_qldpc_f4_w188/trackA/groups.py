#!/usr/bin/env python3
"""Finite group library (orders ORD_LO..ORD_HI) as verified Cayley tables.

Families: split metacyclic C_m x|_r C_n; non-split metacyclic; homocyclic A x|_M C_n with
M in GL(r, Z_q) (covers wreath products, Frobenius groups, Heisenberg groups ...);
permutation/matrix groups (S4, A4, A5, SL(2,3), GL(2,3), ...); direct products.
Every table is checked: closure, identity, inverses, associativity (full), non-abelian.
Dedup by a strong isomorphism invariant (multiset of (order(g), |C_G(g)|, #sqrt(g),
#cube-roots(g))) plus |Z|, |G'|.  Writes groups/<name>.tbl and groups/index.json.
"""
import sys, os, json, itertools
from math import gcd

ORD_LO = int(os.environ.get("ORD_LO", "36"))
ORD_HI = int(os.environ.get("ORD_HI", "100"))
OUT = os.environ.get("GROUP_DIR", "groups")


def table_from(elems, mul):
    idx = {e: i for i, e in enumerate(elems)}
    T = [[idx[mul(a, b)] for b in elems] for a in elems]
    return T


def closure(gens, mul, ident, cap=200):
    elems = [ident]
    seen = {ident}
    frontier = [ident]
    while frontier:
        nf = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in seen:
                    seen.add(y); elems.append(y); nf.append(y)
                    if len(elems) > cap:
                        return None
        frontier = nf
    return elems


def check_group(T):
    m = len(T)
    if any(T[0][j] != j or T[j][0] != j for j in range(m)):
        return "identity"
    for i in range(m):
        if sorted(T[i]) != list(range(m)):
            return "latin"
    for a in range(m):
        Ta = T[a]
        for b in range(m):
            ab = Ta[b]
            Tab = T[ab]
            Tb = T[b]
            for c in range(m):
                if Tab[c] != Ta[Tb[c]]:
                    return "assoc"
    return None


def invariant(T):
    m = len(T)
    orders = []
    for g in range(m):
        o, x = 1, g
        while x != 0:
            x = T[x][g]; o += 1
        orders.append(o)
    cent = [sum(1 for h in range(m) if T[g][h] == T[h][g]) for g in range(m)]
    sq = [0] * m
    cu = [0] * m
    for h in range(m):
        sq[T[h][h]] += 1
        cu[T[T[h][h]][h]] += 1
    Z = sum(1 for c in cent if c == m)
    # derived subgroup size
    inv = [T[g].index(0) for g in range(m)]
    comms = {T[T[inv[a]][inv[b]]][T[a][b]] for a in range(m) for b in range(m)}
    D = set(comms)
    fr = list(D)
    while fr:
        nf = []
        for x in fr:
            for y in list(D):
                z = T[x][y]
                if z not in D:
                    D.add(z); nf.append(z)
        fr = nf
    prof = sorted(zip(orders, cent, sq, cu))
    return (m, Z, len(D), tuple(prof))


GROUPS = []   # (name, T)


def add(name, T):
    GROUPS.append((name, T))


def metacyclic_split(m, n, r):
    mul = lambda a, b: ((a[0] + pow(r, a[1], m) * b[0]) % m, (a[1] + b[1]) % n)
    elems = [(i, j) for j in range(n) for i in range(m)]
    return table_from(elems, mul)


def metacyclic_nonsplit(m, n, r, s):
    # x^m=1, y^n=x^s, y x y^-1 = x^r ; elements x^i y^j, 0<=j<n
    def mul(a, b):
        i = (a[0] + pow(r, a[1], m) * b[0]) % m
        j = a[1] + b[1]
        if j >= n:
            j -= n
            i = (i + s) % m
        return (i, j)
    elems = [(i, j) for j in range(n) for i in range(m)]
    return table_from(elems, mul)


def matpow_apply(M, j, v, q):
    for _ in range(j):
        v = tuple(sum(M[a][b] * v[b] for b in range(len(v))) % q for a in range(len(v)))
    return v


def mat_mul(A, B, q):
    r = len(A)
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(r)) % q for j in range(r)) for i in range(r))


def mat_order(M, q, cap=64):
    r = len(M)
    I = tuple(tuple(int(i == j) for j in range(r)) for i in range(r))
    P = M
    for o in range(1, cap + 1):
        if P == I:
            return o
        P = mat_mul(P, M, q)
    return None


def semidirect_homocyclic(q, r, M, n):
    # A = Z_q^r, C_n acts by M (M^n = I)
    pw = [tuple(tuple(int(i == j) for j in range(r)) for i in range(r))]
    for _ in range(n):
        pw.append(mat_mul(pw[-1], M, q))
    def act(j, v):
        P = pw[j]
        return tuple(sum(P[a][b] * v[b] for b in range(r)) % q for a in range(r))
    def mul(a, b):
        v = act(a[1], b[0])
        return (tuple((x + y) % q for x, y in zip(a[0], v)), (a[1] + b[1]) % n)
    vecs = list(itertools.product(range(q), repeat=r))
    elems = [(v, j) for j in range(n) for v in vecs]
    return table_from(elems, mul)


def direct(T1, T2):
    m1, m2 = len(T1), len(T2)
    return [[T1[a // m2][b // m2] * m2 + T2[a % m2][b % m2] for b in range(m1 * m2)] for a in range(m1 * m2)]


def cyclic(c):
    return [[(a + b) % c for b in range(c)] for a in range(c)]


def perm_group(gens, deg):
    ident = tuple(range(deg))
    mul = lambda p, q: tuple(p[q[i]] for i in range(deg))   # (p*q)(i) = p(q(i))
    el = closure(gens, mul, ident, cap=2000)
    return table_from(el, mul)


def matgroup(gens, p):
    r = len(gens[0])
    I = tuple(tuple(int(i == j) for j in range(r)) for i in range(r))
    el = closure(gens, lambda A, B: mat_mul(A, B, p), I, cap=2000)
    return table_from(el, lambda A, B: mat_mul(A, B, p))


def build():
    small = {}   # small non-abelian building blocks (any order) for products
    # --- split metacyclic (all orders up to ORD_HI) ---
    for m in range(3, ORD_HI + 1):
        for n in range(2, ORD_HI // m + 1):
            for r in range(2, m):
                if gcd(r, m) != 1 or pow(r, n, m) != 1:
                    continue
                T = metacyclic_split(m, n, r)
                nm = f"C{m}x|{r}C{n}"
                if ORD_LO <= m * n <= ORD_HI:
                    add(nm, T)
                if m * n <= 50:
                    small[nm] = T
    # --- non-split metacyclic ---
    for m in range(3, ORD_HI + 1):
        for n in range(2, ORD_HI // m + 1):
            for r in range(1, m):
                if gcd(r, m) != 1 or pow(r, n, m) != 1:
                    continue
                for s in range(1, m):
                    if (s * (r - 1)) % m != 0:
                        continue
                    if r == 1:
                        continue   # abelian
                    T = metacyclic_nonsplit(m, n, r, s)
                    if check_group(T) is not None:
                        continue
                    nm = f"NSmeta({m},{n},{r},{s})"
                    if ORD_LO <= m * n <= ORD_HI:
                        add(nm, T)
                    if m * n <= 50:
                        small[nm] = T
    # --- homocyclic semidirect A x|_M C_n ---
    for (q, r) in [(2, 2), (2, 3), (2, 4), (3, 2), (4, 2), (5, 2), (3, 3), (7, 2)]:
        A = q ** r
        if A > ORD_HI:
            continue
        mats = {}
        for ent in itertools.product(range(q), repeat=r * r):
            M = tuple(tuple(ent[i * r:(i + 1) * r]) for i in range(r))
            o = mat_order(M, q, cap=ORD_HI // A + 1)
            if o is None or o == 1:
                continue
            # conjugacy-class invariant of <M>: fixed-vector counts of M^i, i=1..o
            vecs = list(itertools.product(range(q), repeat=r))
            fx = []
            P = M
            for i in range(1, o + 1):
                fx.append(sum(1 for v in vecs if tuple(sum(P[a][b] * v[b] for b in range(r)) % q for a in range(r)) == v))
                P = mat_mul(P, M, q)
            key = (o, tuple(sorted(fx)), tuple(fx))
            lst = mats.setdefault(o, {}).setdefault(key, [])
            if len(lst) < 2:
                lst.append(M)
        for n in range(2, ORD_HI // A + 1):
            if A * n < min(ORD_LO, 24):
                continue
            cnt = 0
            for o, byk in sorted(mats.items()):
                if n % o != 0:
                    continue
                for M in [M for lst in byk.values() for M in lst]:
                    T = semidirect_homocyclic(q, r, M, n)
                    nm = f"Z{q}^{r}x|C{n}[{''.join(str(x) for row in M for x in row)}]"
                    if ORD_LO <= A * n <= ORD_HI:
                        add(nm, T)
                    if A * n <= 50:
                        small[nm] = T
                    cnt += 1
    # --- permutation / matrix groups ---
    S4 = perm_group([(1, 0, 2, 3), (1, 2, 3, 0)], 4)
    A4 = perm_group([(1, 2, 0, 3), (1, 0, 3, 2)], 4)
    A5 = perm_group([(1, 2, 0, 3, 4), (1, 2, 3, 4, 0)], 5)
    SL23 = matgroup([((1, 1), (0, 1)), ((0, 1), (2, 0))], 3)
    GL23 = matgroup([((1, 1), (0, 1)), ((0, 1), (2, 0)), ((2, 0), (0, 1))], 3)
    S3 = perm_group([(1, 0, 2), (1, 2, 0)], 3)
    D4 = metacyclic_split(4, 2, 3)
    Q8 = metacyclic_nonsplit(4, 2, 3, 2)
    D5 = metacyclic_split(5, 2, 4)
    D6 = metacyclic_split(6, 2, 5)
    Dic3 = metacyclic_nonsplit(6, 2, 5, 3)
    C7C3 = metacyclic_split(7, 3, 2)
    for nm, T in [("S4", S4), ("A4", A4), ("SL(2,3)", SL23), ("GL(2,3)", GL23), ("S3", S3),
                  ("D4", D4), ("Q8", Q8), ("D5", D5), ("D6", D6), ("Dic3", Dic3), ("C7x|C3", C7C3)]:
        small[nm] = T
    if ORD_LO <= 60 <= ORD_HI:
        add("A5", A5)
    for nm, T in [("S4", S4), ("A4", A4), ("SL(2,3)", SL23), ("GL(2,3)", GL23)]:
        if ORD_LO <= len(T) <= ORD_HI:
            add(nm, T)
    # --- direct products: small non-abelian x abelian, and non-abelian x non-abelian ---
    abel = {f"C{c}": cyclic(c) for c in range(2, 51)}
    abel["C2xC2"] = direct(cyclic(2), cyclic(2))
    abel["C2xC4"] = direct(cyclic(2), cyclic(4))
    abel["C3xC3"] = direct(cyclic(3), cyclic(3))
    abel["C2xC2xC2"] = direct(abel["C2xC2"], cyclic(2))
    abel["C2xC6"] = direct(cyclic(2), cyclic(6))
    for (n1, T1) in small.items():
        for (n2, T2) in abel.items():
            if ORD_LO <= len(T1) * len(T2) <= ORD_HI:
                add(f"({n1})x{n2}", direct(T1, T2))
    keys = sorted(small)
    for i, n1 in enumerate(keys):
        for n2 in keys[i:]:
            T1, T2 = small[n1], small[n2]
            if ORD_LO <= len(T1) * len(T2) <= ORD_HI:
                add(f"({n1})x({n2})", direct(T1, T2))


def main():
    build()
    os.makedirs(OUT, exist_ok=True)
    seen = {}
    index = []
    nbad = 0
    for name, T in GROUPS:
        m = len(T)
        # non-abelian?
        if all(T[a][b] == T[b][a] for a in range(m) for b in range(a + 1, m)):
            continue
        inv = invariant(T)
        if inv in seen:
            continue
        err = check_group(T)
        if err:
            nbad += 1
            continue
        seen[inv] = name
        fn = f"g{len(index):04d}_o{m}.tbl"
        with open(os.path.join(OUT, fn), "w") as f:
            f.write(f"{m}\n")
            for row in T:
                f.write(" ".join(map(str, row)) + "\n")
        index.append({"file": fn, "name": name, "order": m, "center": inv[1], "derived": inv[2]})
    json.dump(index, open(os.path.join(OUT, "index.json"), "w"), indent=0)
    from collections import Counter
    c = Counter(g["order"] for g in index)
    print("unique non-abelian groups:", len(index), "bad:", nbad, "candidates built:", len(GROUPS))
    print(sorted(c.items()))


if __name__ == "__main__":
    main()
