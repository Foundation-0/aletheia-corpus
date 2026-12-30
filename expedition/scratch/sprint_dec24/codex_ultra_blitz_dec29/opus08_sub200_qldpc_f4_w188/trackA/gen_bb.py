#!/usr/bin/env python3
"""Write BB (bivariate bicycle) codes in qdist 'code' format. Terms: ('x',p) or ('y',p) or ('1',0)."""
import sys
def bb(l, m, A, B, path):
    n2 = l * m
    def idx(i, j): return (i % l) * m + (j % m)
    def mono(t, i, j):
        v, p = t
        return idx(i + p, j) if v == 'x' else idx(i, j + p) if v == 'y' else idx(i, j)
    # matrix of poly P acting: column (i,j) -> rows mono(i,j); H row r has 1 at columns c with P[r][c]=1
    def mat(P):
        M = [[0] * n2 for _ in range(n2)]
        for i in range(l):
            for j in range(m):
                c = idx(i, j)
                for t in P:
                    M[mono(t, i, j)][c] ^= 1
        return M
    MA, MB = mat(A), mat(B)
    HX = [[c for c in range(n2) if MA[r][c]] + [n2 + c for c in range(n2) if MB[r][c]] for r in range(n2)]
    HZ = [[c for c in range(n2) if MB[c][r]] + [n2 + c for c in range(n2) if MA[c][r]] for r in range(n2)]
    with open(path, 'w') as f:
        f.write(f"{2*n2} {n2} {n2}\n")
        for row in HX + HZ:
            f.write(f"{len(row)} " + " ".join(map(str, row)) + "\n")
X = lambda p: ('x', p); Y = lambda p: ('y', p); ONE = ('1', 0)
bb(6, 6, [X(3), Y(1), Y(2)], [Y(3), X(1), X(2)], 'bb_72_12_6.txt')
bb(15, 3, [X(9), Y(1), Y(2)], [ONE, X(2), X(7)], 'bb_90_8_10.txt')
bb(9, 6, [X(3), Y(1), Y(2)], [Y(3), X(1), X(2)], 'bb_108_8_10.txt')
bb(12, 6, [X(3), Y(1), Y(2)], [Y(3), X(1), X(2)], 'bb_144_12_12.txt')
bb(12, 12, [X(3), Y(2), Y(7)], [Y(3), X(1), X(2)], 'bb_288_12_18.txt')
