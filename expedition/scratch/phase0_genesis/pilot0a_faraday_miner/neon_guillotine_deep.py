"""Deep analytic dissection of Faraday Pilot 0A Miracles 1, 2, 3."""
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


def decomp_m1(x):
    d = len(x)
    u = tuple(min(x[i], x[(i + 1) % d]) for i in range(d))
    v = tuple(max(x[i] - x[(i + 1) % d], 0) for i in range(d))
    return u, v


def dissect_m1():
    print("=== DEEP DISSECTION MIRACLE 1 ===")
    # 1. Inspect Mode B cycles AND Mode A cycles at d=5,7,8,9,10,11!
    for d in [5, 7, 8, 9, 10, 11]:
        rng = random.Random(777 + d)
        found_A, found_B = None, None
        for _ in range(300):
            x = tuple(rng.randint(0, 15) for _ in range(d))
            hist = {}
            cur = x
            while cur not in hist and len(hist) < 30000:
                hist[cur] = len(hist)
                cur = step_m1(cur)
            if cur not in hist:
                continue
            per = len(hist) - hist[cur]
            # Subtract min so min == 0
            mn = min(cur)
            cur = tuple(v - mn for v in cur)
            # Check A and B in band [ceil(d/3), floor(d/2)]
            lo, hi = (d + 2) // 3, d // 2
            y = cur
            hitA, hitB = None, None
            for k in range(1, hi + 1):
                y = step_m1(y)
                if k >= lo:
                    if y == rot(cur, k) and hitA is None:
                        hitA = k
                    if y == rot(cur, -2 * k) and hitB is None:
                        hitB = k
            # Prefer non-trivial varying L2 norm!
            cyc = [cur]
            z = step_m1(cur)
            while z != cur:
                cyc.append(z)
                z = step_m1(z)
            l2s = {sum(v * v for v in s) for s in cyc}
            if hitA is not None and hitB is None and len(l2s) > 1 and found_A is None:
                found_A = (cur, per, hitA, cyc)
            if hitB is not None and hitA is None and len(l2s) > 1 and found_B is None:
                found_B = (cur, per, hitB, cyc)
            if found_A and found_B:
                break
        print(f"\n  d={d} (band [{(d+2)//3}, {d//2}]):")
        for tag, item in [("PURE-A", found_A), ("PURE-B", found_B)]:
            if not item:
                print(f"    {tag}: none found in 300 samples")
                continue
            cur, per, k, cyc = item
            # Check zero pattern AND level sets!
            # Compute binary threshold projections I_c(x) = [x_i >= c] for every distinct value c > 0!
            vals = sorted(set(cur))
            print(f"    {tag} k={k}, per={per}, distinct_vals={vals[:8]}")
            print(f"      y0 = {cur}")
            print(f"      y1 = {cyc[1 % per]}")
            if per > 2:
                print(f"      y2 = {cyc[2 % per]}")
            # CRITICAL CHECK: DOES T COMMUTE WITH THRESHOLDING [x_i >= c]?!
            # Wait: check whether step_m1(threshold(y, c)) == threshold(step_m1(y), c) ON THE CYCLE!!
            comm_all = True
            for c in vals[1:]:
                th0 = tuple(1 if v >= c else 0 for v in cur)
                th1 = tuple(1 if v >= c else 0 for v in cyc[1 % per])
                if step_m1(th0) != th1:
                    comm_all = False
            # Also check u, v on cycle: does u simply shift? Or what happens to max(u) and min(v)?
            u0, v0 = decomp_m1(cur)
            u1, v1 = decomp_m1(cyc[1 % per])
            print(f"      u0={u0} -> u1={u1} (u1==R^-1 u0? {u1==rot(u0,-1)}, u1==R^-2 u0? {u1==rot(u0,-2)})")
            print(f"      v0={v0} -> v1={v1} (v1==R^+1 v0? {v1==rot(v0,1)})")
            print(f"      threshold_commutes_on_cycle={comm_all}")

    # 2. CHECK IRRATIONAL / LARGE-d STRESS TEST (d = 13, 15, 17, 19, 23, 25):
    # Can we find ANY irrational or adversarial input that FAILS or has unbounded transient?
    print("\n  Stress-testing irrational & adversarial inputs at d=11, 13, 15, 17, 19:")
    rng = random.Random(2027)
    for d in [11, 13, 15, 17, 19]:
        lo, hi = (d + 2) // 3, d // 2
        ok_cnt = 0
        fail_cnt = 0
        max_u = 0
        k_hist = Counter()
        for tr in range(25):
            # Mix of irrational uniform floats and structured adversarial starts
            if tr == 0:
                x = tuple([math.sqrt(2)] + [1.0] * (d - 3) + [0.0, 0.0])
            elif tr == 1:
                x = tuple(math.sin(i * 1.6180339887 + 0.1) for i in range(d))
            else:
                x = tuple(rng.uniform(-100.0, 100.0) for _ in range(d))
            cur = x
            buf = [cur]
            found = None
            for t in range(1, 30000):
                cur = step_m1(cur)
                buf.append(cur)
                if t >= hi:
                    for k in range(lo, hi + 1):
                        prev = buf[t - k]
                        if max(abs(a - b) for a, b in zip(cur, rot(prev, k))) < 1e-10:
                            found = ('A', k, t - k)
                            break
                        if max(abs(a - b) for a, b in zip(cur, rot(prev, -2 * k))) < 1e-10:
                            found = ('B', k, t - k)
                            break
                if found:
                    break
            if found:
                ok_cnt += 1
                k_hist[(found[0], found[1])] += 1
                max_u = max(max_u, found[2])
            else:
                fail_cnt += 1
        print(f"    d={d:2d} (band [{lo},{hi}]): pass={ok_cnt}/25, fail_30k={fail_cnt}/25, max_u={max_u}, hits={dict(k_hist)}")


def dissect_m2():
    print("\n=== DEEP DISSECTION MIRACLE 2 (Delay-Line Binary Recurrence) ===")
    # Extract the exact binary bit-stream d_t = [x_1(t) == 2] for the worst word at L=6,7,8!
    for L in [6, 7, 8]:
        w = tuple([1] + [2] * (L // 2) + [0] * (L - 1 - L // 2))
        cur = w
        lag = 2 * (L - 1)
        seq_d = []
        seq_b = []
        seq_e = []
        for t in range((L - 1) ** 2 + 5):
            seq_b.append(1 if cur[0] == 2 else 0)
            seq_d.append(1 if cur[1] == 2 else 0)
            nxt = tuple((1 + (cur[i] == 0) - (cur[(i + 1) % L] == 2) + (i == 0)) % 3 for i in range(L))
            seq_e.append(1 if nxt[L - 1] == 0 else 0)
            cur = nxt
        print(f"  L={L} (lag=2(L-1)={lag}, worst={(L-1)**2+1}):")
        for lap in range((L - 1) // 2 + 2):
            s = lap * lag
            chunk_d = ''.join(map(str, seq_d[s:s + lag]))
            chunk_e = ''.join(map(str, seq_e[s:s + lag]))
            print(f"    lap {lap} (t={s:2d}..{s+lag-1:2d}): d={chunk_d} | e={chunk_e}")


def dissect_m3():
    print("\n=== DEEP DISSECTION MIRACLE 3 (Why E(F) == E(G)!) ===")
    F, G = 0xf4f690f4, 0xf4f6d0f4
    # Inspect ALL windows of ALL states on weight-changing cycles for L=6..14!
    for L in [6, 7, 8, 9, 10, 11, 12]:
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
            core = [x for x in range(m) if indeg[x] > 0]
            vis = set()
            wt_wins = set()
            wt_3wins = set()
            wt_cycles = 0
            wt_max_per = 0
            has_111 = 0
            has_000 = 0
            has_01110 = 0
            # Check what happens under R^2 (shift left by 2): compute y XOR R^{-2}(x) on wt-changing cycles!
            flip_wins = Counter()
            for x in core:
                if x in vis:
                    continue
                cyc = []
                c = x
                while c not in vis:
                    vis.add(c)
                    cyc.append(c)
                    c = nxt[c]
                wts = {bin(s).count("1") for s in cyc}
                if len(wts) > 1:
                    wt_cycles += 1
                    wt_max_per = max(wt_max_per, len(cyc))
                    for s in cyc:
                        z = s | (s << L)
                        for j in range(L):
                            w5 = (z >> j) & 31
                            w3 = (z >> j) & 7
                            wt_wins.add(w5)
                            wt_3wins.add(w3)
                            if w3 == 7:
                                has_111 += 1
                            if w3 == 0:
                                has_000 += 1
                            if w5 == 14:
                                has_01110 += 1
                            # Check if bit j flipped relative to x_{j+2}
                            out_bit = (rule >> w5) & 1
                            x2 = (w5 >> 2) & 1
                            if out_bit != x2:
                                flip_wins[f"{w5:05b}"[::-1]] += 1
            if name == "F":
                print(f"  L={L:2d} F: wt_cycs={wt_cycles:2d}, max_per={wt_max_per:2d}, has_111={has_111}, has_000={has_000}, has_01110={has_01110}, flips={dict(flip_wins)}")
            else:
                print(f"  L={L:2d} G: wt_cycs={wt_cycles:2d}, max_per={wt_max_per:2d}, has_111={has_111}, has_000={has_000}, has_01110={has_01110}, flips={dict(flip_wins)}")


if __name__ == "__main__":
    dissect_m1()
    dissect_m2()
    dissect_m3()
