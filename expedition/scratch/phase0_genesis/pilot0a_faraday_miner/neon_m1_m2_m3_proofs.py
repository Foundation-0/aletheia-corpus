"""Final proof-verification script for Miracles 1, 2, 3."""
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


def check_m3_shift_conjecture():
    print("=== M3 CONJECTURE CHECK: G-cycles with 01110 == R^-2? F-cycles with 01110 == R^-4? ===")
    F, G = 0xf4f690f4, 0xf4f6d0f4
    for L in range(4, 17):
        m = 1 << L
        res = {}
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
            c14_tot, c14_R2, c14_R4, c14_other = 0, 0, 0, 0
            other_ex = None
            for x in range(m):
                if indeg[x] == 0 or vis[x]:
                    continue
                cyc = []
                c = x
                while not vis[c]:
                    vis[c] = True
                    cyc.append(c)
                    c = nxt[c]
                has14 = any(any((((s | (s << L)) >> j) & 31) == 14 for j in range(L)) for s in cyc)
                if has14:
                    c14_tot += 1
                    is_r2 = all((((s | (s << L)) >> (2 % L)) & (m - 1)) == nxt[s] for s in cyc)
                    is_r4 = all((((s | (s << L)) >> (4 % L)) & (m - 1)) == nxt[s] for s in cyc)
                    if is_r2:
                        c14_R2 += 1
                    elif is_r4:
                        c14_R4 += 1
                    else:
                        c14_other += 1
                        other_ex = cyc
            res[name] = (c14_tot, c14_R2, c14_R4, c14_other, other_ex)
        f_tot, f_r2, f_r4, f_oth, f_ex = res["F"]
        g_tot, g_r2, g_r4, g_oth, g_ex = res["G"]
        if f_oth > 0 or g_oth > 0 or L in (6, 7, 8, 9, 10, 12, 13, 14, 15, 16):
            print(f"  L={L:2d}: F(tot={f_tot:3d}, R^-2={f_r2:2d}, R^-4={f_r4:3d}, oth={f_oth}) | "
                  f"G(tot={g_tot:4d}, R^-2={g_r2:4d}, R^-4={g_r4:2d}, oth={g_oth})")
            if f_ex:
                print("    F other example:", " -> ".join(f"{s:0{L}b}"[::-1] for s in f_ex[:4]))
            if g_ex:
                print("    G other example:", " -> ".join(f"{s:0{L}b}"[::-1] for s in g_ex[:4]))


def check_m1_exact_laws():
    print("\n=== M1: EXACT SELECTOR FOR (mode, k) & ANTI-CONJECTURE HUNT ===")
    # Check what quantity selects k and mode A vs B on a recurrent cycle!
    # Hypothesis: Look at the average number of steps the minimum (or a marked zero) moves left per tick,
    # OR count the exact number of sites with x_i <= x_{i+1} (u-active vs v-active)!
    # Wait: compute the exact distribution of (mode, k) AND check the speed of min-level & mean(v)/mean(x-min)
    # on recurrent cycles for d = 5..14!
    rng = random.Random(20270101)
    for d in [5, 7, 8, 9, 10, 11, 12]:
        lo, hi = (d + 2) // 3, d // 2
        stats = {}
        for _ in range(120):
            x = tuple(rng.randint(0, 50) for _ in range(d))
            hist = {}
            cur = x
            while cur not in hist and len(hist) < 50000:
                hist[cur] = len(hist)
                cur = step_m1(cur)
            if cur not in hist:
                continue
            per = len(hist) - hist[cur]
            mn = min(cur)
            cur = tuple(v - mn for v in cur)
            cyc = [cur]
            z = step_m1(cur)
            while z != cur:
                cyc.append(z)
                z = step_m1(z)
            # Find MINIMAL k >= 1 with T^k y = R^k y or T^k y = R^{-2k} y or ANY R^s y!
            any_rot = []
            for k in range(1, per + 1):
                yk = cyc[k % per]
                for s in range(d):
                    if yk == rot(cur, s):
                        any_rot.append((k, s))
                        break
                if any_rot:
                    break
            k_min, s_min = any_rot[0]
            # Check if k_min is in [lo, hi] and s_min in {k_min % d, (-2*k_min) % d}!
            is_A = (s_min == k_min % d)
            is_B = (s_min == (-2 * k_min) % d)
            # Also check avg number of zeros per state on cycle, and avg sum(v)/sum(x)!
            avg_z = sum(st.count(0) for st in cyc) / per
            tot_x = sum(cur)
            avg_v_frac = (sum(sum(max(st[i] - st[(i + 1) % d], 0) for i in range(d)) for st in cyc) / (per * tot_x)) if tot_x > 0 else 0
            key = (k_min, s_min, is_A, is_B)
            if key not in stats:
                stats[key] = [0, avg_z, avg_z, avg_v_frac, avg_v_frac]
            st_e = stats[key]
            st_e[0] += 1
            st_e[1] = min(st_e[1], avg_z)
            st_e[2] = max(st_e[2], avg_z)
            st_e[3] = min(st_e[3], avg_v_frac)
            st_e[4] = max(st_e[4], avg_v_frac)
        print(f"  d={d:2d} (band [{lo},{hi}]):")
        for (k_min, s_min, is_A, is_B), (cnt, zmin, zmax, vmin, vmax) in sorted(stats.items()):
            tag = "A&B" if (is_A and is_B) else ("A" if is_A else ("B" if is_B else "OTHER!!!"))
            print(f"    min_rot (k={k_min:2d}, R^{s_min:2d}) [{tag:8s}]: cnt={cnt:3d}, avg#0=[{zmin:.2f},{zmax:.2f}], v/x=[{vmin:.3f},{vmax:.3f}]")

    # CRITICAL TEST: Can we build a state with "OTHER!!!" min_rot at d=10, 12, 14 (like our speed -1 vector!)?
    print("\n  Testing our EXPLICIT speed-(-1) family x = (100+c_0, c_0, 100+c_1, c_1, ...) at d=6, 8, 10, 12:")
    for d in [6, 8, 10, 12]:
        m = d // 2
        cs = [i * i + i for i in range(m)]
        x = []
        for c in cs:
            x.extend([100 + c, c])
        x = tuple(x)
        tx = step_m1(x)
        is_rm1 = (tx == rot(x, -1))
        # Check which k in [ceil(d/3), floor(d/2)] satisfies A or B!
        lo, hi = (d + 2) // 3, d // 2
        y = x
        hits = []
        for k in range(1, hi + 1):
            y = step_m1(y)
            if k >= lo:
                if y == rot(x, k):
                    hits.append(('A', k))
                if y == rot(x, -2 * k):
                    hits.append(('B', k))
        print(f"    d={d:2d}: T(x)==R^-1(x)? {is_rm1}, exact period={d}, band_hits={hits}")

    # WAIT A SECOND!! CHECK WHETHER A SPEED (-1) SOLUTION EXISTS WITH VARYING L2 NORM OR WHETHER
    # WE CAN MIX SPEED (-1) WITH SPEED (+1) OR (-2) AT LARGER d (d=14, 15, 16, 17, 18, 20, 22, 24)!
    # Test 500 random starts at d = 14, 15, 16, 18, 20 checking if ANY orbit violates (A) or (B) in [ceil(d/3), floor(d/2)]!
    print("\n  Mass stress test at d=14, 15, 16, 18, 20 (60 starts each, mixed huge ints + dense clusters):")
    for d in [14, 15, 16, 18, 20]:
        lo, hi = (d + 2) // 3, d // 2
        ok, fail, timeout = 0, 0, 0
        for tr in range(60):
            if tr < 20:
                x = tuple(rng.randint(0, 100000) for _ in range(d))
            elif tr < 40:
                # Near speed-(-1) perturbed!
                x = tuple((1000 if i % 2 == 0 else 0) + rng.randint(0, 50) for i in range(d))
            else:
                # Sparse multi-height clusters
                x = tuple(rng.choice([0, 0, 1, 2, 5, 13, 100]) for _ in range(d))
            hist = {}
            cur = x
            for t in range(100000):
                if cur in hist:
                    break
                hist[cur] = t
                cur = step_m1(cur)
            if cur not in hist:
                timeout += 1
                continue
            y = cur
            hit = False
            for k in range(1, hi + 1):
                y = step_m1(y)
                if k >= lo and (y == rot(cur, k) or y == rot(cur, -2 * k)):
                    hit = True
                    break
            if hit:
                ok += 1
            else:
                fail += 1
                print(f"    !!! COUNTEREXAMPLE M1 d={d} tr={tr}: cur={cur}, per={len(hist)-hist[cur]}")
        print(f"    d={d:2d}: ok={ok}, fail={fail}, timeout={timeout}")


if __name__ == "__main__":
    check_m3_shift_conjecture()
    check_m1_exact_laws()
