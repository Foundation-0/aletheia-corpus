from collections import Counter

def snf_exact(mat):
    A = [r[:] for r in mat]
    n, m, diag = len(A), len(A[0]), []
    for k in range(min(n, m)):
        while True:
            bi = bj = -1; best = None
            for i in range(k, n):
                for j in range(k, m):
                    if A[i][j] and (best is None or abs(A[i][j]) < best): best, bi, bj = abs(A[i][j]), i, j
            if bi == -1: return diag
            if bi != k: A[k], A[bi] = A[bi], A[k]
            if bj != k:
                for i in range(k, n): A[i][k], A[i][bj] = A[i][bj], A[i][k]
            if A[k][k] < 0: A[k] = [(-x if j >= k else x) for j, x in enumerate(A[k])]
            piv, ch = A[k][k], False
            for i in range(k+1, n):
                if A[i][k]:
                    q = A[i][k] // piv
                    for j in range(k, m): A[i][j] -= q * A[k][j]
                    if A[i][k]: ch = True
            if ch: continue
            for j in range(k+1, m):
                if A[k][j]:
                    q = A[k][j] // piv
                    for i in range(k, n): A[i][j] -= q * A[i][k]
                    if A[k][j]: ch = True
            if ch: continue
            bad = next((i for i in range(k+1, n) if any(A[i][j] % piv for j in range(k+1, m))), -1)
            if bad != -1:
                for j in range(k, m): A[k][j] += A[bad][j]
                continue
            diag.append(piv); break
    return diag

def check_graph(name, adj, ts):
    l, d = len(adj), sum(adj[0])
    LH = [[(d if i==j else -adj[i][j]) for j in range(l)] for i in range(l)]
    tau_H = 1
    for x in snf_exact([r[:-1] for r in LH[:-1]]): tau_H *= x
    snf_N_all = snf_exact([[adj[i][j]+(i==j) for j in range(l)] for i in range(l)])
    snf_N, null_N = [x for x in snf_N_all if x != 1], l - len(snf_N_all)
    for t in ts:
        V = l * t
        M = [[(d+1)*t-1 if u==v else (-1 if (u//t==v//t or adj[u//t][v//t]) else 0)
              for v in range(V)] for u in range(V)]
        s_full = sorted(snf_exact(M))
        B = [[0]*(2*l) for _ in range(2*l)]
        for i in range(l):
            B[i][i], B[l+i][l+i], B[l+i][i] = (d+1)*t, t*d, -1
            for j in range(l):
                if adj[i][j]: B[l+i][j], B[l+i][l+j] = -1, -t
        s_pred = sorted([(d+1)*t]*(l*(t-2)) + snf_exact(B))
        assert s_full == s_pred, f"Block theorem mismatch on {name} t={t}"
        tau_obs = 1
        for x in s_full: tau_obs *= x
        assert tau_obs == tau_H * ((d+1)**(l*(t-1))) * (t**(l*t - 2))
        if name.startswith("C_"):
            dK = [x for x in snf_exact([r[:-1] for r in M[:-1]]) if x > 1]
            if l % 3 != 0: exp = sorted([3] + [3*t]*(l*(t-2)) + [3*t*t]*(l-2) + [3*l*t*t])
            else: exp = sorted([3*t]*(l*(t-2)+4) + [3*t*t]*(l-4) + [l*t*t])
            assert sorted(dK) == exp, f"Mod-3 law mismatch on {name}[K_{t}]"
    dK_last = [x for x in snf_exact([r[:-1] for r in M[:-1]]) if x > 1]
    print(f"{name:9s} (l={l:2d},d={d},null(I+A)={null_N},SNF(I+A)={snf_N}): t={ts} BLOCK+TAU EXACT; t={ts[-1]} K={sorted(Counter(dK_last).items())}")

cyc = lambda l: [[1 if (i-j)%l in (1,l-1) else 0 for j in range(l)] for i in range(l)]
Q3 = [[1 if bin(i^j).count('1')==1 else 0 for j in range(8)] for i in range(8)]
K44 = [[1 if (i<4)!=(j<4) else 0 for j in range(8)] for i in range(8)]
pet = [[0]*10 for _ in range(10)]
for i in range(5):
    for u,v in [(i,(i+1)%5),(i,5+i),(5+i,5+(i+2)%5)]: pet[u][v] = pet[v][u] = 1
for l in range(4, 10): check_graph(f"C_{l}", cyc(l), (2, 3, 4))
check_graph("K_4,4", K44, (2, 3, 4))
check_graph("Q_3", Q3, (2, 3))
check_graph("Petersen", pet, (2, 3))
print("PASS MIRACLE W4-2")
