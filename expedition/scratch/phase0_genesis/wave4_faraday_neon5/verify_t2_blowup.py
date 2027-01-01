from collections import Counter

def snf_exact(mat):
    A = [row[:] for row in mat]
    n, m = len(A), len(A[0])
    diag = []
    for k in range(min(n, m)):
        while True:
            bi = bj = -1; best = None
            for i in range(k, n):
                row = A[i]
                for j in range(k, m):
                    v = abs(row[j])
                    if v > 0 and (best is None or v < best):
                        best = v; bi = i; bj = j
            if bi == -1: return diag
            if bi != k: A[k], A[bi] = A[bi], A[k]
            if bj != k:
                for i in range(k, n): A[i][k], A[i][bj] = A[i][bj], A[i][k]
            if A[k][k] < 0:
                A[k] = [(-x if j >= k else x) for j, x in enumerate(A[k])]
            piv = A[k][k]; changed = False
            for i in range(k+1, n):
                if A[i][k] != 0:
                    q = A[i][k] // piv
                    if q:
                        rk, ri = A[k], A[i]
                        for j in range(k, m): ri[j] -= q * rk[j]
                    if A[i][k] != 0: changed = True
            if changed: continue
            for j in range(k+1, m):
                if A[k][j] != 0:
                    q = A[k][j] // piv
                    if q:
                        for i in range(k, n): A[i][j] -= q * A[i][k]
                    if A[k][j] != 0: changed = True
            if changed: continue
            bad_i = -1
            for i in range(k+1, n):
                row = A[i]
                for j in range(k+1, m):
                    if row[j] % piv != 0: bad_i = i; break
                if bad_i != -1: break
            if bad_i != -1:
                for j in range(k, m): A[k][j] += A[bad_i][j]
                continue
            diag.append(piv); break
    return diag

def check_blowup(name, adj):
    l = len(adj)
    d = sum(adj[0])
    # Compute K(H) and SNF(I + A(H))
    LH = [[-adj[i][j] for j in range(l)] for i in range(l)]
    for i in range(l): LH[i][i] = d
    KH = [x for x in snf_exact([r[:-1] for r in LH[:-1]]) if x > 1]
    IA = [[adj[i][j] + (1 if i==j else 0) for j in range(l)] for i in range(l)]
    snf_IA = snf_exact(IA)
    null_IA = l - len(snf_IA)
    snf_IA_full = snf_IA + [0]*null_IA
    print(f"\n=== {name} (l={l}, d={d}) | K(H)={KH} | SNF(I+A)={[x for x in snf_IA_full if x!=1]} ===")
    for t in [2, 3, 4, 5]:
        if l * t > 45: continue
        # Build L(H[K_t]) = (d+1)t I - J_t \otimes (I + A(H))
        V = l * t
        M = [[0]*V for _ in range(V)]
        for i in range(l):
            for j in range(l):
                if i == j or adj[i][j]:
                    for a in range(t):
                        for b in range(t):
                            M[i*t+a][j*t+b] = -1
        for u in range(V): M[u][u] = (d+1)*t - 1
        dK = [x for x in snf_exact([r[:-1] for r in M[:-1]]) if x > 1]
        # Compute tau ratio check!
        tau_H = 1
        for x in KH: tau_H *= x
        tau_exp = tau_H * ((d+1)**(l*(t-1))) * (t**(l*t - 2))
        tau_obs = 1
        for x in dK: tau_obs *= x
        cnt = sorted(Counter(dK).items())
        # Count factors NOT divisible by t^2 vs divisible by t^2? Actually just print!
        print(f"  t={t}: rk={len(dK)} tau_ok={tau_obs==tau_exp} SNF={cnt}")

# 1. C_6 (nullity 2 in I+A), C_5 (det 3), C_4 (det 3)
def cycle(l): return [[1 if (i-j)%l in (1, l-1) else 0 for j in range(l)] for i in range(l)]
# 2. Prism P_n = C_n x K_2
def prism(n):
    V = 2*n; A = [[0]*V for _ in range(V)]
    for i in range(n):
        for u,v in [(i,(i+1)%n),(n+i,n+(i+1)%n),(i,n+i)]: A[u][v]=A[v][u]=1
    return A
# 3. Petersen GP(5,2)
def petersen():
    V = 10; A = [[0]*V for _ in range(V)]
    for i in range(5):
        for u,v in [(i,(i+1)%5),(i,5+i),(5+i,5+(i+2)%5)]: A[u][v]=A[v][u]=1
    return A
# 4. K_{m,m}
def Kmm(m):
    V = 2*m; A = [[0]*V for _ in range(V)]
    for i in range(m):
        for j in range(m): A[i][m+j]=A[m+j][i]=1
    return A
# 5. Circulant C_n(1,2)
def circ12(n):
    return [[1 if (i-j)%n in (1,2,n-1,n-2) else 0 for j in range(n)] for i in range(n)]
# 6. Cube Q_3
def Q3():
    return [[1 if bin(i^j).count('1')==1 else 0 for j in range(8)] for i in range(8)]
# 7. Mobius M_4, M_5, M_6
def mobius(n):
    V = 2*n; A = [[0]*V for _ in range(V)]
    for i in range(V): A[i][(i+1)%V] = A[(i+1)%V][i] = 1
    for i in range(n): A[i][i+n] = A[i+n][i] = 1
    return A

check_blowup("C_5", cycle(5))
check_blowup("C_6", cycle(6))
check_blowup("P_3", prism(3))
check_blowup("P_4", prism(4))
check_blowup("Q_3", Q3())
check_blowup("M_4", mobius(4))
check_blowup("M_5", mobius(5))
check_blowup("K_3,3", Kmm(3))
check_blowup("K_4,4", Kmm(4))
check_blowup("Petersen", petersen())
check_blowup("C_7(1,2)", circ12(7))
check_blowup("C_8(1,2)", circ12(8))
