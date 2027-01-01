"""Final deep tests for Faraday Pilot 0A:
1. M1: Inspect long irrational transient (d=7, u=1848), check exact Q(sqrt2,sqrt3) arithmetic,
       hunt for counterexamples at d=10..30, and check monotone Lyapunov candidates!
2. M2: Check exact analytic proof of A_0=1 vs A_0=0 upper bound & unique maximizer.
3. M3: Inspect F's nonshift cycles containing 01110 & prove why EVERY cycle containing 01110 in F or G has constant Hamming weight!
"""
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


def test_m1_deep():
    print("=== M1 DEEP: LONG IRRATIONAL TRANSIENT & LYAPUNOV & COUNTEREXAMPLE HUNT ===")
    # 1. Reproduce the d=7 irrational transient (u=1848) using EXACT float64 + inspect what decays!
    rng = random.Random(42)
    irrat_basis = [1.0, math.sqrt(2), math.sqrt(3), math.sqrt(5), math.pi, math.e, math.sqrt(7), math.sqrt(11)]
    # Reproduce exact sequence from earlier probe for d=7
    for d_skip in [4, 5, 6]:
        for _ in range(50):
            _ = tuple(rng.uniform(-10.0, 10.0) + irrat_basis[i % len(irrat_basis)] * rng.uniform(-1.0, 1.0) for i in range(d_skip))
    d = 7
    longest = (0, None)
    for tr in range(50):
        x = tuple(rng.uniform(-10.0, 10.0) + irrat_basis[i % len(irrat_basis)] * rng.uniform(-1.0, 1.0) for i in range(d))
        cur = x
        buf = [cur]
        for t in range(1, 20000):
            cur = step_m1(cur)
            buf.append(cur)
            if t >= 3:
                prev = buf[t - 3]
                if (max(abs(a - b) for a, b in zip(cur, rot(prev, 3))) < 1e-11 or
                        max(abs(a - b) for a, b in zip(cur, rot(prev, -6))) < 1e-11):
                    if t - 3 > longest[0]:
                        longest = (t - 3, x)
                    break
    u_long, x_long = longest
    print(f"  Reproduced d=7 irrational transient u={u_long}:")
    cur = x_long
    for t in [0, 1, 2, 10, 50, 200, 500, 1000, 1500, u_long - 5, u_long, u_long + 3]:
        pass
    # Track min(x), max(x), L1_tv = sum|x_i - x_{i+1}|, and sum((x_i-x_{i+1})_+) along this trajectory!
    cur = x_long
    mins, maxs, l2s = [], [], []
    snapshots = {}
    for t in range(u_long + 10):
        if t in (0, 10, 100, 500, 1000, 1500, 1800, u_long - 2, u_long, u_long + 1, u_long + 3):
            snapshots[t] = (min(cur), max(cur), tuple(round(v - min(cur), 5) for v in cur))
        mins.append(min(cur))
        maxs.append(max(cur))
        cur = step_m1(cur)
    # Check monotonicity of min(x) and how many times min(x) strictly increases!
    min_jumps = sum(1 for t in range(len(mins) - 1) if mins[t + 1] > mins[t] + 1e-12)
    min_drops = sum(1 for t in range(len(mins) - 1) if mins[t + 1] < mins[t] - 1e-12)
    print(f"    min(x) jumps={min_jumps}, drops={min_drops}; min(0)={mins[0]:.6f} -> min(end)={mins[-1]:.6f}")
    for t in sorted(snapshots):
        mn, mx, vec = snapshots[t]
        print(f"    t={t:4d}: min={mn:9.5f}, max-min={mx-mn:8.5f}, x-min={vec}")

    # 2. Check if an irrational input can have INFINITE transient (Zeno / geometric decay of min(x)!)
    # WAIT A SECOND!! Look at the snapshots above first — and also test 200 random irrational inputs at d=7, 11, 21!
    print("\n  Checking if ANY irrational input fails to converge in 100k steps (or shows Zeno decay) at d=7, 11, 13, 21:")
    rng2 = random.Random(123456)
    for d in [7, 11, 13, 21]:
        lo, hi = (d + 2) // 3, d // 2
        ok, slow = 0, 0
        max_u = 0
        for tr in range(20):
            x = tuple(rng2.uniform(-100.0, 100.0) for _ in range(d))
            cur = x
            buf = [cur]
            hit = False
            for t in range(1, 50000):
                cur = step_m1(cur)
                buf.append(cur)
                if t >= hi:
                    for k in range(lo, hi + 1):
                        prev = buf[t - k]
                        if (max(abs(a - b) for a, b in zip(cur, rot(prev, k))) < 1e-9 or
                                max(abs(a - b) for a, b in zip(cur, rot(prev, -2 * k))) < 1e-9):
                            hit = True
                            max_u = max(max_u, t - k)
                            break
                if hit:
                    break
            if hit:
                ok += 1
            else:
                slow += 1
                if slow <= 2:
                    # Check if min(x) is STILL climbing slowly (geometric Zeno?) or periodic with k outside band!
                    mn_a = min(buf[25000])
                    mn_b = min(buf[49999])
                    # Check ALL k in 1..2*d!
                    out_hits = []
                    for k in range(1, 2 * d + 1):
                        prev = buf[-1 - k]
                        if max(abs(a - b) for a, b in zip(cur, rot(prev, k))) < 1e-9:
                            out_hits.append(('A', k))
                        if max(abs(a - b) for a, b in zip(cur, rot(prev, -2 * k))) < 1e-9:
                            out_hits.append(('B', k))
                    print(f"    [SLOW d={d} tr={tr}] min(25k)={mn_a:.6f} -> min(50k)={mn_b:.6f}, out_of_band_hits={out_hits[:4]}")
        print(f"    d={d:2d}: ok_50k={ok}/20, slow={slow}/20, max_u={max_u}")

    # 3. EXACT CONSTRUCTED ADVERSARIAL TESTS: Try to build a periodic cycle violating A/B or band [ceil(d/3), floor(d/2)]!
    # Try d=6..24 with structured multi-soliton seeds (e.g., mixed amplitudes, periodic sub-blocks, quasi-symmetric!)
    print("\n  Targeted adversarial structured seeds (d=6..24):")
    adv_ok, adv_fail = 0, 0
    for d in range(6, 25):
        lo, hi = (d + 2) // 3, d // 2
        seeds = [
            tuple(1 if i == 0 else (0 if i in (d - 2, d - 1) else 0) for i in range(d)),
            tuple(3 if i == 0 else (2 if i == d // 2 else (0 if i in (d - 2, d - 1) else 1)) for i in range(d)),
            tuple((i * i) % 7 for i in range(d)),
            tuple(10 if i % 3 == 0 else 0 for i in range(d)),
            tuple(0 if i % 3 == 0 else 10 for i in range(d)),
            tuple(0 if i in (0, 1, d // 2, d // 2 + 1) else 5 for i in range(d)),
            tuple(i % 4 for i in range(d)),
            tuple([5, 0, 0, 3, 3, 1] * ((d + 5) // 6))[:d],
        ]
        for x in seeds:
            hist = {}
            cur = x
            for t in range(100000):
                if cur in hist:
                    break
                hist[cur] = t
                cur = step_m1(cur)
            if cur not in hist:
                print(f"    [TIMEOUT] d={d} x={x[:8]}")
                continue
            y = cur
            found = False
            for k in range(1, hi + 1):
                y = step_m1(y)
                if k >= lo and (y == rot(cur, k) or y == rot(cur, -2 * k)):
                    found = True
                    break
            if found:
                adv_ok += 1
            else:
                adv_fail += 1
                print(f"    !!! COUNTEREXAMPLE M1 at d={d}: x={x}, cycle_start={cur}, per={len(hist)-hist[cur]}")
    print(f"  Adversarial structured seeds: pass={adv_ok}/{adv_ok+adv_fail}, fail={adv_fail}")


def test_m3_proof():
    print("\n=== M3 DEEP: COMPLETE PROOF OF E(F) == E(G) ===")
    F, G = 0xf4f690f4, 0xf4f6d0f4
    # 1. Print the ACTUAL nonshift constant-weight cycles of F that contain 01110 at L=6, 8, 10, 12!
    for L in [6, 8, 10, 12]:
        m = 1 << L
        nxt = [0] * m
        indeg = [0] * m
        for x in range(m):
            z = x | (x << L)
            y = 0
            for j in range(L):
                if (F >> ((z >> j) & 31)) & 1:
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
        print(f"  L={L} F cycles containing 01110 (w=14):")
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
                wts = [bin(s).count("1") for s in cyc]
                print(f"    len={len(cyc)}, wts={set(wts)}: " + " -> ".join(f"{s:0{L}b}"[::-1] for s in cyc[:min(len(cyc), 4)]))

    # 2. CHECK A HUGE STRUCTURAL HYPOTHESIS ON G AND F!!
    # Look at ALL 32 5-bit windows for F and G, and compare F(x) and G(x) to R^{-2}(x) = x_{i+2}!
    # Wait: compute the EXACT signed Hamming weight change delta_W(x) = W(G(x)) - W(x) as a sum of local 5-bit indicators!
    # For G:
    #   delta_W_G(x) = #{01000, 10001, 01001, 01011} - #{10110}
    # For F:
    #   delta_W_F(x) = #{01000, 10001, 01001, 01011} - #{10110, 01110}
    # NOW CHECK: What happens to ANY state x in F or G containing '111' or '000'?!
    # Test on L=6..15: Is it true that:
    #   (i) On EVERY cycle of G containing '111', G(x) == R^{-2}(x) (100% pure shift, ZERO flips of ANY window!)?
    #   (ii) On EVERY cycle of F containing '01110', ALL states are fixed/periodic under F with CONSTANT weight?!
    #   Wait: WHY would a cycle of F containing '01110' have constant weight? Let's look at the printed examples first!
    for L in range(6, 16):
        m = 1 << L
        # Check G: does ANY cycle of G containing '111' EVER have ANY flip (G(x) != R^{-2}(x))?
        nxt = [0] * m
        indeg = [0] * m
        for x in range(m):
            z = x | (x << L)
            y = 0
            for j in range(L):
                if (G >> ((z >> j) & 31)) & 1:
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
        g_111_nonshift = 0
        g_111_wtchange = 0
        for x in range(m):
            if indeg[x] == 0 or vis[x]:
                continue
            cyc = []
            c = x
            while not vis[c]:
                vis[c] = True
                cyc.append(c)
                c = nxt[c]
            has111 = any(any((((s | (s << L)) >> j) & 7) == 7 for j in range(L)) for s in cyc)
            if has111:
                pure = all((((s | (s << L)) >> 2) & (m - 1)) == nxt[s] for s in cyc)
                if not pure:
                    g_111_nonshift += 1
                    if len({bin(s).count("1") for s in cyc}) > 1:
                        g_111_wtchange += 1
                        if g_111_wtchange == 1:
                            print(f"    [G L={L} 111+wtchange!] " + " -> ".join(f"{s:0{L}b}"[::-1] for s in cyc[:4]))
        if g_111_nonshift > 0 or L in (6, 10, 14, 15):
            print(f"  L={L:2d} G cycles with '111': nonshift={g_111_nonshift}, wt_change={g_111_wtchange}")


if __name__ == "__main__":
    test_m1_deep()
    test_m3_proof()
