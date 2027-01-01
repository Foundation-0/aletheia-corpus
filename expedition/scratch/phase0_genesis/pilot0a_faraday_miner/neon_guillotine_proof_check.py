"""Verification & proof-discovery script for Faraday Pilot 0A Miracles 1, 2, 3."""
import math
import random
from collections import Counter


def rot(x, j):
    j %= len(x)
    return x[-j:] + x[:-j]


def step_m1(x):
    d = len(x)
    return tuple(
        min(x[(i + 1) % d], x[(i + 2) % d]) + max(x[(i - 1) % d] - x[i], 0)
        for i in range(d)
    )


def jac_m1(x):
    """Exact piecewise-linear Jacobian matrix A(x) of T at x (d x d, entries in {-1,0,1,2})."""
    d = len(x)
    A = [[0] * d for _ in range(d)]
    for i in range(d):
        # min(x_{i+1}, x_{i+2})
        i1, i2 = (i + 1) % d, (i + 2) % d
        if x[i1] <= x[i2]:
            A[i][i1] += 1
        else:
            A[i][i2] += 1
        # max(x_{i-1} - x_i, 0)
        im1 = (i - 1) % d
        if x[im1] > x[i]:
            A[i][im1] += 1
            A[i][i] -= 1
    return A


def mat_mul(A, B):
    d = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(d)) for j in range(d)] for i in range(d)]


def perm_mat(d, shift):
    # Matrix of rot(x, shift): (R^shift x)_i = x_{(i - shift) mod d}
    M = [[0] * d for _ in range(d)]
    for i in range(d):
        M[i][(i - shift) % d] = 1
    return M


def probe_m1_jacobian_and_break():
    print("=== M1: PIECEWISE-LINEAR JACOBIAN & ADVERSARIAL BREAK HUNT ===")
    rng = random.Random(314159)
    for d in [4, 5, 6, 7, 8, 9, 10, 11, 13]:
        lo, hi = (d + 2) // 3, d // 2
        jac_is_perm = 0
        jac_not_perm = 0
        ties_at_cycle = 0
        tested = 0
        for tr in range(40):
            # Generic irrational floats (so NO accidental ties x_i == x_j unless FORCED by dynamics!)
            x = tuple(rng.uniform(-100.0, 100.0) for _ in range(d))
            cur = x
            buf = [cur]
            hit = None
            for t in range(1, 20000):
                cur = step_m1(cur)
                buf.append(cur)
                if t >= hi:
                    for k in range(lo, hi + 1):
                        prev = buf[t - k]
                        if max(abs(a - b) for a, b in zip(cur, rot(prev, k))) < 1e-10:
                            hit = ('A', k, t - k)
                            break
                        if max(abs(a - b) for a, b in zip(cur, rot(prev, -2 * k))) < 1e-10:
                            hit = ('B', k, t - k)
                            break
                if hit:
                    break
            if not hit:
                print(f"  !!! UNCONVERGED d={d} tr={tr} after 20k steps! cur={[round(v,4) for v in cur[:6]]}")
                continue
            tested += 1
            mode, k, u_time = hit
            y = buf[u_time]
            # Count exact ties on the cycle!
            # Check how many indices satisfy x_i == x_{i+1} (within 1e-10) on the cycle!
            n_adj_eq = sum(1 for i in range(d) if abs(y[i] - y[(i + 1) % d]) < 1e-9)
            n_min_mult = sum(1 for v in y if abs(v - min(y)) < 1e-9)
            if n_adj_eq > 0:
                ties_at_cycle += 1
            # Perturb y slightly in generic direction eps*g and measure directional derivative (T^k(y+eps*g) - T^k(y))/eps!
            eps = 1e-6
            # Actually check if T^k(y + eps*g) == rot(y + eps*g, shift) for a random perturbation g!
            shift = k if mode == 'A' else -2 * k
            g = tuple(rng.uniform(-1.0, 1.0) for _ in range(d))
            yp = tuple(yi + eps * gi for yi, gi in zip(y, g))
            z = yp
            for _ in range(k):
                z = step_m1(z)
            err_pert = max(abs(a - b) for a, b in zip(z, rot(yp, shift)))
            if err_pert < 1e-11:
                jac_is_perm += 1
            else:
                jac_not_perm += 1
                if jac_not_perm == 1 and d in (5, 7, 8):
                    print(f"    [d={d} {mode} k={k}] LOCAL PERTURBATION ESCAPES! err={err_pert:.2e}, "
                          f"n_adj_eq={n_adj_eq}, n_min_mult={n_min_mult}, y={[round(v - min(y), 3) for v in y]}")
        print(f"  d={d:2d}: tested={tested}/40, ties_at_cycle={ties_at_cycle}, "
              f"pert_stays_in_rot={jac_is_perm}, pert_escapes={jac_not_perm}")

    # INSPECT ONE IRRATIONAL RECURRENT STATE IN FULL DETAIL (d = 5, 7, 8)!
    print("\n  Full structure of irrational recurrent states (shifted so min=0):")
    for d in [5, 7, 8]:
        rng2 = random.Random(99 + d)
        x = tuple(rng2.uniform(0.0, 100.0) for _ in range(d))
        cur = x
        for _ in range(5000):
            cur = step_m1(cur)
        mn = min(cur)
        y0 = tuple(v - mn for v in cur)
        y1 = step_m1(y0)
        y2 = step_m1(y1)
        y3 = step_m1(y2)
        print(f"  d={d}:")
        for idx, st in enumerate([y0, y1, y2, y3]):
            print(f"    t={idx}: {[round(v, 4) for v in st]}")


def probe_m2_a0_case():
    print("\n=== M2: CHECKING A_0 = 1 INITIAL DELAY & UNIQUENESS BOUND ===")
    # For L=4..11, check the max transient among ALL words with x_0 == 0 (A_0 = 1) vs x_0 != 0 (A_0 = 0)!
    for L in range(4, 11):
        n = 3 ** L
        succ = [0] * n
        deg = [0] * n
        for i in range(n):
            s = 0
            p = 1
            for pos in range(L):
                x = (i // p) % 3
                y = (i % 3) if pos == L - 1 else (i // (p * 3)) % 3
                s += p * ((1 + (x == 0) - (y == 2) + (pos == 0)) % 3)
                p *= 3
            succ[i] = s
            deg[s] += 1
        q = [i for i in range(n) if deg[i] == 0]
        for u in q:
            v = succ[u]
            deg[v] -= 1
            if deg[v] == 0:
                q.append(v)
        dist = [0] * n
        for u in reversed(q):
            dist[u] = 1 + dist[succ[u]]
        max_by_x0 = [0, 0, 0]
        seed_by_x0 = [0, 0, 0]
        for u in range(n):
            c0 = u % 3
            if dist[u] > max_by_x0[c0]:
                max_by_x0[c0] = dist[u]
                seed_by_x0[c0] = u
        def fmt(u):
            return ''.join(str((u // (3 ** k)) % 3) for k in range(L))
        print(f"  L={L:2d} (formula={(L-1)**2+1:3d}): "
              f"x0=0 max={max_by_x0[0]:3d} ({fmt(seed_by_x0[0])}) | "
              f"x0=1 max={max_by_x0[1]:3d} ({fmt(seed_by_x0[1])}) | "
              f"x0=2 max={max_by_x0[2]:3d} ({fmt(seed_by_x0[2])})")


def probe_m3_exact_mechanism():
    print("\n=== M3: EXACT MECHANISM OF E(F) == E(G) ===")
    F, G = 0xf4f690f4, 0xf4f6d0f4
    # First check: On ALL cycles of F and G for L=6..14, what is the EXACT sublanguage of:
    #   (a) weight-changing cycles,
    #   (b) constant-weight cycles of G that DO contain 01110,
    #   (c) constant-weight cycles of F that DO contain 01110!
    for L in [6, 7, 8, 9, 10, 12, 13, 14]:
        m = 1 << L
        for name, rule in [("F", F), ("G", G)]:
            nxt = [0] * m
            indeg = [0] * m
            for x in range(m):
                z = x | (x << L)
                y = 0
                for j in range(L):
                    if (rule >> ((z >> j) & 31)) & 1:
                        y |= 1 << j
                nxt[x] = y
                indeg[y] += 1
            q = [x for x in range(m) if indeg[x] == 0]
            for u in q:
                v = nxt[u]
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
            vis = [False] * m
            wt_forb_111 = True
            wt_forb_000 = True
            const_14_is_pure_shift = 0
            const_14_not_shift = 0
            wt_all_2step_shift = Counter()
            for x in range(m):
                if indeg[x] == 0 or vis[x]:
                    continue
                cyc = []
                c = x
                while not vis[c]:
                    vis[c] = True
                    cyc.append(c)
                    c = nxt[c]
                wts = {bin(s).count("1") for s in cyc}
                has14 = any(any((((s | (s << L)) >> j) & 31) == 14 for j in range(L)) for s in cyc)
                if len(wts) > 1:
                    for s in cyc:
                        z = s | (s << L)
                        for j in range(L):
                            if ((z >> j) & 7) == 7:
                                wt_forb_111 = False
                            if ((z >> j) & 7) == 0:
                                wt_forb_000 = False
                    # Check if y = R^{-2} x? No, check F^2(x) vs R^shift(x)!
                    x0 = cyc[0]
                    x2 = cyc[2 % len(cyc)]
                    sh = [s for s in range(L) if (((x0 | (x0 << L)) >> s) & (m - 1)) == x2]
                    wt_all_2step_shift[tuple(sh)] += 1
                elif has14:
                    # Check if every step is pure R^{-2} shift!
                    pure = all((((s | (s << L)) >> 2) & (m - 1)) == nxt[s] for s in cyc)
                    if pure:
                        const_14_is_pure_shift += 1
                    else:
                        const_14_not_shift += 1
            if L in (6, 8, 10, 12, 13, 14):
                print(f"  L={L:2d} {name}: wt_forb_111={wt_forb_111}, wt_forb_000={wt_forb_000}, "
                      f"const14(shift={const_14_is_pure_shift}, nonshift={const_14_not_shift}), "
                      f"wt_2step_leftshifts={dict(list(wt_all_2step_shift.items())[:3])}")


if __name__ == "__main__":
    probe_m1_jacobian_and_break()
    probe_m2_a0_case()
    probe_m3_exact_mechanism()
