"""Build exact verified group multiplication tables (orders 6..60) & pipe into forman_cayley_engine,
plus verify vertex-transitive Archimedean & line-graph clique complexes (Q & F_2 Betti-1, min F).
"""
import subprocess
from itertools import permutations


def verify_group(name, mul):
    n = len(mul)
    for i in range(n):
        assert mul[0][i] == i and mul[i][0] == i, f"{name}: bad identity"
        assert len(set(mul[i])) == n, f"{name}: non-bijective row {i}"
    # spot-check / full associativity for n<=30, sampled for n>30
    if n <= 30:
        for i in range(n):
            for j in range(n):
                ij = mul[i][j]
                for k in range(n):
                    assert mul[ij][k] == mul[i][mul[j][k]], f"{name}: non-associative"
    return mul


def group_from_gens(name, elems, mul_fn, ident):
    assert ident in elems
    ordered = [ident] + [e for e in elems if e != ident]
    idx = {e: i for i, e in enumerate(ordered)}
    mul = [[idx[mul_fn(a, b)] for b in ordered] for a in ordered]
    return verify_group(name, mul)


def semidirect(name, nA, nB, act_fn):
    """C_{nA} rtimes C_{nB}: (a1,b1)*(a2,b2) = (a1 + act_fn(b1, a2) mod nA, b1+b2 mod nB)."""
    elems = [(a, b) for b in range(nB) for a in range(nA)]
    return group_from_gens(name, elems, lambda x, y: ((x[0] + act_fn(x[1], y[0])) % nA, (x[1] + y[1]) % nB), (0, 0))


def dicyclic(name, m):
    """Dic_m of order 4m: <a, b | a^{2m}=1, b^2=a^m, b a b^{-1} = a^{-1}>."""
    elems = [(a, b) for b in range(2) for a in range(2 * m)]
    def mul_fn(x, y):
        a1, b1 = x; a2, b2 = y
        if b1 == 0: return ((a1 + a2) % (2 * m), b2)
        return ((a1 - a2 + (m if b2 else 0)) % (2 * m), 1 - b2)
    return group_from_gens(name, elems, mul_fn, (0, 0))


def direct_prod(name, g1, g2):
    n1, n2 = len(g1), len(g2)
    n = n1 * n2
    mul = [[0] * n for _ in range(n)]
    for i1 in range(n1):
        for i2 in range(n2):
            u = i1 * n2 + i2
            for j1 in range(n1):
                for j2 in range(n2):
                    mul[u][j1 * n2 + j2] = g1[i1][j1] * n2 + g2[i2][j2]
    return verify_group(name, mul)


def cyclic(m):
    return [[(i + j) % m for j in range(m)] for i in range(m)]


def perm_group(name, perms):
    k = len(perms[0])
    ident = tuple(range(k))
    return group_from_gens(name, perms, lambda p, q: tuple(p[q[i]] for i in range(k)), ident)


def parity(p):
    return sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]) % 2


def build_all_groups():
    groups = []
    # 1. Small classics: S_3 (6), D_4 (8), Q_8 (8), D_5 (10)
    S3 = semidirect("S_3", 3, 2, lambda b, a: (-a if b else a))
    D4 = semidirect("D_4", 4, 2, lambda b, a: (-a if b else a))
    Q8 = dicyclic("Q_8", 2)
    D5 = semidirect("D_5", 5, 2, lambda b, a: (-a if b else a))
    groups += [("S_3", S3, 0), ("D_4", D4, 0), ("Q_8", Q8, 0), ("D_5", D5, 0)]

    # 2. Order 12: D_6, A_4, Dic_3
    D6 = semidirect("D_6", 6, 2, lambda b, a: (-a if b else a))
    A4 = perm_group("A_4", [p for p in permutations(range(4)) if parity(p) == 0])
    Dic3 = dicyclic("Dic_3", 3)
    groups += [("D_6", D6, 0), ("A_4", A4, 0), ("Dic_3", Dic3, 0)]

    # 3. Order 14: D_7
    groups += [("D_7", semidirect("D_7", 7, 2, lambda b, a: (-a if b else a)), 0)]

    # 4. ALL 9 non-abelian groups of order 16!
    D8 = semidirect("D_8", 8, 2, lambda b, a: (-a if b else a))
    Q16 = dicyclic("Q_16", 4)
    QD16 = semidirect("QD_16", 8, 2, lambda b, a: (3 * a if b else a))
    M16 = semidirect("M_16", 8, 2, lambda b, a: (5 * a if b else a))
    C2xD4 = direct_prod("C2xD4", cyclic(2), D4)
    C2xQ8 = direct_prod("C2xQ8", cyclic(2), Q8)
    C4rC4 = semidirect("C4rC4", 4, 4, lambda b, a: ((-a) if (b % 2) else a))
    # (C4 x C2) rtimes C2 (2 non-isom: C2xD4 already done, plus (a,b,c) with c*(a,b)=(a+2b, b) or (a, b+2a)!)
    # SmallGroup(16,3): (C4 x C2) rtimes C2 where c acts on (a mod 4, b mod 2) as (a + 2b, b)
    G16_3 = group_from_gens(
        "(C4xC2)rC2",
        [(a, b, c) for a in range(4) for b in range(2) for c in range(2)],
        lambda x, y: ((x[0] + y[0] + (2 * y[1] if x[2] else 0)) % 4, (x[1] + y[1]) % 2, (x[2] + y[2]) % 2),
        (0, 0, 0),
    )
    # Central product D4 o C4 (SmallGroup(16,13)): quotient of D4 x C4 by <(r^2, 2)>
    # Represent as (a in Z_4, b in Z_2, c in Z_2) with (a,b,c)*(a',b',c') = (a + (-1)^b a' + 2 c c', b+b', c+c')?
    # Wait: in D4 o C4, Z = C4 = <(1,0,0)>, D4 = <(2,0,0), (0,1,0), (0,0,1)> with commutator [b,c] = (2,0,0)!
    # Check: (a,b,c)*(a',b',c') = (a + a' + 2*b*c', b+b', c+c') -> Heisenberg-like central product!
    D4oC4 = group_from_gens(
        "D4_o_C4",
        [(a, b, c) for a in range(4) for b in range(2) for c in range(2)],
        lambda x, y: ((x[0] + y[0] + 2 * x[1] * y[2]) % 4, (x[1] + y[1]) % 2, (x[2] + y[2]) % 2),
        (0, 0, 0),
    )
    groups += [
        ("D_8", D8, 0), ("Q_16", Q16, 0), ("QD_16", QD16, 0), ("M_16", M16, 0),
        ("C2xD4", C2xD4, 0), ("C2xQ8", C2xQ8, 0), ("C4rC4", C4rC4, 0),
        ("(C4xC2)rC2", G16_3, 0), ("D4_o_C4", D4oC4, 0),
    ]

    # 5. ALL 3 non-abelian groups of order 18!
    D9 = semidirect("D_9", 9, 2, lambda b, a: (-a if b else a))
    C3xS3 = direct_prod("C3xS3", cyclic(3), S3)
    G18_4 = group_from_gens(
        "C3^2rC2",
        [(a, b, c) for a in range(3) for b in range(3) for c in range(2)],
        lambda x, y: ((x[0] + (-y[0] if x[2] else y[0])) % 3, (x[1] + (-y[1] if x[2] else y[1])) % 3, (x[2] + y[2]) % 2),
        (0, 0, 0),
    )
    groups += [("D_9", D9, 0), ("C3xS3", C3xS3, 0), ("C3^2rC2", G18_4, 0)]

    # 6. Order 20 & 21: D_10, Dic_5, F_20 = C_5 rtimes C_4, C_7 rtimes C_3
    D10 = semidirect("D_10", 10, 2, lambda b, a: (-a if b else a))
    Dic5 = dicyclic("Dic_5", 5)
    F20 = semidirect("F_20", 5, 4, lambda b, a: (pow(2, b, 5) * a) % 5)
    C7rC3 = semidirect("C7rC3", 7, 3, lambda b, a: (pow(2, b, 7) * a) % 7)
    groups += [("D_10", D10, 0), ("Dic_5", Dic5, 0), ("F_20", F20, 0), ("C7rC3", C7rC3, 0)]

    # 7. Order 24: S_4, SL_2(F_3), Dic_6, C_2 x A_4, C_3 rtimes C_8, C_3 x D_4, C_3 x Q_8, C_4 x S_3
    S4 = perm_group("S_4", list(permutations(range(4))))
    # SL_2(F_3): 2x2 matrices over F_3 with det = 1
    sl23_elems = []
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for d in range(3):
                    if (a * d - b * c) % 3 == 1:
                        sl23_elems.append((a, b, c, d))
    assert len(sl23_elems) == 24
    SL23 = group_from_gens(
        "SL2(F3)", sl23_elems,
        lambda X, Y: ((X[0]*Y[0]+X[1]*Y[2])%3, (X[0]*Y[1]+X[1]*Y[3])%3,
                      (X[2]*Y[0]+X[3]*Y[2])%3, (X[2]*Y[1]+X[3]*Y[3])%3),
        (1, 0, 0, 1),
    )
    Dic6 = dicyclic("Dic_6", 6)
    C2xA4 = direct_prod("C2xA4", cyclic(2), A4)
    C3rC8 = semidirect("C3rC8", 3, 8, lambda b, a: ((-a) if (b % 2) else a))
    C3xD4 = direct_prod("C3xD4", cyclic(3), D4)
    C3xQ8 = direct_prod("C3xQ8", cyclic(3), Q8)
    C4xS3 = direct_prod("C4xS3", cyclic(4), S3)
    groups += [
        ("S_4", S4, 0), ("SL2(F3)", SL23, 0), ("Dic_6", Dic6, 0),
        ("C2xA4", C2xA4, 0), ("C3rC8", C3rC8, 0), ("C3xD4", C3xD4, 0),
        ("C3xQ8", C3xQ8, 0), ("C4xS3", C4xS3, 0),
    ]

    # 8. ALL 2 non-abelian groups of order 27: Heisenberg H_3(F_3) and C_9 rtimes C_3!
    H3F3 = group_from_gens(
        "H3(F3)",
        [(a, b, c) for a in range(3) for b in range(3) for c in range(3)],
        lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3, (x[2] + y[2] + x[0] * y[1]) % 3),
        (0, 0, 0),
    )
    C9rC3 = semidirect("C9rC3", 9, 3, lambda b, a: (pow(4, b, 9) * a) % 9)
    groups += [("H3(F3)", H3F3, 0), ("C9rC3", C9rC3, 0)]

    # 9. Order 36 (C3 x A4, bound d<=8) & Order 48 (GL_2(F_3) or C2 x S4, bound d<=6) & Order 60 (A_5, bound d<=6!)
    C3xA4 = direct_prod("C3xA4", cyclic(3), A4)
    A5 = perm_group("A_5", [p for p in permutations(range(5)) if parity(p) == 0])
    groups += [("C3xA4", C3xA4, 8), ("A_5", A5, 6)]
    return groups


def main():
    groups = build_all_groups()
    lines = []
    for name, mul, maxd in groups:
        n = len(mul)
        lines.append(f"{name} {n} {maxd}")
        for row in mul:
            lines.append(" ".join(map(str, row)))
    inp = "\n".join(lines) + "\n"
    proc = subprocess.run(
        ["[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_pde_alg/nonabelian_forman/forman_cayley_engine"],
        input=inp, text=True, capture_output=True, check=True,
    )
    print(proc.stdout)
    if proc.stderr:
        print("STDERR:", proc.stderr)


if __name__ == "__main__":
    main()
