import math

def snf_exact(mat):
    # Exact arbitrary-precision integer SNF on n x m matrix
    A = [row[:] for row in mat]
    n = len(A)
    m = len(A[0])
    diag = []
    lim = min(n, m)
    for k in range(lim):
        while True:
            bi = bj = -1
            best = None
            for i in range(k, n):
                row = A[i]
                for j in range(k, m):
                    v = abs(row[j])
                    if v > 0 and (best is None or v < best):
                        best = v; bi = i; bj = j
            if bi == -1:
                return diag
            if bi != k:
                A[k], A[bi] = A[bi], A[k]
            if bj != k:
                for i in range(k, n):
                    A[i][k], A[i][bj] = A[i][bj], A[i][k]
            if A[k][k] < 0:
                A[k] = [(-x if j >= k else x) for j, x in enumerate(A[k])]
            piv = A[k][k]
            changed = False
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    q = A[i][k] // piv
                    if q != 0:
                        rk_row = A[k]
                        ri_row = A[i]
                        for j in range(k, m):
                            ri_row[j] -= q * rk_row[j]
                    if A[i][k] != 0:
                        changed = True
            if changed:
                continue
            for j in range(k + 1, m):
                if A[k][j] != 0:
                    q = A[k][j] // piv
                    if q != 0:
                        for i in range(k, n):
                            A[i][j] -= q * A[i][k]
                    if A[k][j] != 0:
                        changed = True
            if changed:
                continue
            bad_i = -1
            for i in range(k + 1, n):
                row = A[i]
                for j in range(k + 1, m):
                    if row[j] % piv != 0:
                        bad_i = i
                        break
                if bad_i != -1:
                    break
            if bad_i != -1:
                for j in range(k, m):
                    A[k][j] += A[bad_i][j]
                continue
            diag.append(piv)
            break
    return diag

def mobius_L_signed(n, flip_type):
    # flip_type: 'none', 'rim', 'spoke', '2rim_adj', '2spoke_adj', 'all_spokes'
    V = 2 * n
    M = [[0]*V for _ in range(V)]
    edges = []
    for i in range(V):
        edges.append((i, (i+1)%V, 'rim', i))
    for i in range(n):
        edges.append((i, i+n, 'spoke', i))
    for u, v, kind, idx in edges:
        M[u][u] += 1; M[v][v] += 1
        s = -1
        if flip_type == 'rim' and kind == 'rim' and idx == 0: s = 1
        elif flip_type == 'spoke' and kind == 'spoke' and idx == 0: s = 1
        elif flip_type == 'all_spokes' and kind == 'spoke': s = 1
        M[u][v] += s; M[v][u] += s
    return M

print("=== MOBIUS LADDERS M_n (n=3..27): EXACT BIG-INT SNF OF L_-rim AND L_-spoke ===")
for n in range(3, 28):
    d_rim = [x for x in snf_exact(mobius_L_signed(n, 'rim')) if x > 1]
    d_spk = [x for x in snf_exact(mobius_L_signed(n, 'spoke')) if x > 1]
    # Check prediction!
    # Odd n: prefix = [3^{v3(n)}] if 3|n else []
    # n == 2 mod 4: prefix = [2, 2]
    # n == 0 mod 4: rim prefix = [2], spoke prefix = [4]
    def pred(n, kind):
        if n % 2 == 1:
            p = 1
            t = n
            while t % 3 == 0: p *= 3; t //= 3
            return [p] if p > 1 else []
        elif n % 4 == 2:
            return [2, 2]
        else:
            return [2] if kind == 'rim' else [4]
    ok_r = (d_rim[:-1] == pred(n, 'rim'))
    ok_s = (d_spk[:-1] == pred(n, 'spoke'))
    print(f"n={n:2d} (mod4={n%4}, mod3={n%3}): rim={d_rim[:-1]} (top={d_rim[-1]}) ok={ok_r} | spk={d_spk[:-1]} (top={d_spk[-1]}) ok={ok_s}")

print("\n=== ALSO CHECK M_n WITH ALL SPOKES FLIPPED (Q_spoke = L_rim + Q_spoke) ===")
for n in range(3, 19):
    d_all = [x for x in snf_exact(mobius_L_signed(n, 'all_spokes')) if x > 1]
    print(f"n={n:2d}: all_spokes={d_all}")

print("\n=== CHECK C_l[K_t] K(G) UP TO l=12, t=5 ===")
for l in [3, 4, 5, 6, 7, 8, 9, 10, 12]:
    for t in [2, 3, 4]:
        V = l * t
        M = [[0]*V for _ in range(V)]
        for i in range(l):
            for a in range(t):
                u = i*t + a
                for j in [i, (i+1)%l, (i-1)%l]:
                    for b in range(t):
                        v = j*t + b
                        if u != v:
                            M[u][u] += 1; M[u][v] -= 1
        # reduced Laplacian
        R = [row[:-1] for row in M[:-1]]
        d = [x for x in snf_exact(R) if x > 1]
        # compact summary
        from collections import Counter
        cnt = sorted(Counter(d).items())
        print(f"C_{l:2d}[K_{t}]: {cnt}")
