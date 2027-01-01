"""Neon Phase-0 Cross-Family Guillotine Probe for Faraday Pilot 0A (Miracles 1, 2, 3)."""
import math
import random
from fractions import Fraction as Q
from collections import Counter


# =============================================================================
# MIRACLE 1: (Tx)_i = min(x_{i+1}, x_{i+2}) + max(x_{i-1} - x_i, 0)
# =============================================================================
def rot(x, j):
    j %= len(x)
    return x[-j:] + x[:-j]


def step_m1(x):
    d = len(x)
    return tuple(
        min(x[(i + 1) % d], x[(i + 2) % d]) + max(x[(i - 1) % d] - x[i], 0)
        for i in range(d)
    )


def analyze_m1():
    print("=== MIRACLE 1: Signed Nonlinear Flow T(x)_i = min(x_{i+1}, x_{i+2}) + (x_{i-1} - x_i)_+ ===")
    # 1. Inspect ACTUAL recurrent attractors on d=4..9!
    for d in range(4, 10):
        # Sample 300 random integer starts (wide range + adversarial)
        rng = random.Random(100 + d)
        seen_types = Counter()
        for trial in range(200):
            if trial == 0:
                # Adversarial: positive spike + negative double-hole
                x = tuple([2] + [1] * (d - 3) + [0, 0])
            elif trial == 1:
                # Adversarial: multiple levels with large spread
                x = tuple(rng.randint(-1000, 1000) for _ in range(d))
            elif trial == 2:
                # Adversarial: nearly constant with 1 huge peak and 1 huge trough
                x = tuple([1000000] + [0] * (d - 2) + [-1000000])
            else:
                x = tuple(rng.randint(-20, 20) for _ in range(d))
            # Run until cycle
            hist = {}
            cur = x
            t = 0
            while cur not in hist and t < 50000:
                hist[cur] = t
                cur = step_m1(cur)
                t += 1
            if cur not in hist:
                print(f"  [TIMEOUT d={d}] trial={trial} x={x[:8]}")
                continue
            per = t - hist[cur]
            # Check exact rotation law!
            y = cur
            hits = []
            for k in range(1, d + 1):
                y = step_m1(y)
                if y == rot(cur, k):
                    hits.append(('A', k))
                if y == rot(cur, -2 * k):
                    hits.append(('B', k))
            # Check whether y is ALWAYS <= 2 distinct values or multi-valued!
            n_distinct = len(set(cur))
            # Check min(cur) and max(cur) along cycle!
            cyc = [cur]
            z = step_m1(cur)
            while z != cur:
                cyc.append(z)
                z = step_m1(z)
            min_vals = {min(s) for s in cyc}
            max_vals = {max(s) for s in cyc}
            # Check if ANY k in [ceil(d/3), floor(d/2)] matches A or B
            lo = (d + 2) // 3
            hi = d // 2
            in_band = [h for h in hits if lo <= h[1] <= hi]
            seen_types[(bool(in_band), n_distinct <= 2, len(min_vals) == 1, len(max_vals) == 1)] += 1
            if not in_band:
                print(f"  !!! BROKEN M1 at d={d}: x={x}, cur={cur}, per={per}, hits={hits[:6]}")
        print(f"  d={d}: (in_band, <=2_vals, const_min, const_max) -> {dict(seen_types)}")

    # 2. INSPECT CONCRETE RECURRENT CYCLES with >= 3 distinct values AND with varying L2 norm!
    print("\n  Inspecting concrete recurrent cycles with varying L2 norm (d=5, 7, 8):")
    for d, x0 in [
        (5, (0, 1, 1, 1, 1)),
        (5, (2, 1, 0, 0, 3)),
        (7, (0, 1, 1, 1, 1, 1, 1)),
        (7, (3, 0, 2, 0, 1, 4, 0)),
        (8, (5, 0, 2, 1, 4, 0, 3, 1)),
    ]:
        hist = {}
        cur = x0
        while cur not in hist:
            hist[cur] = len(hist)
            cur = step_m1(cur)
        per = len(hist) - hist[cur]
        # Print first min(per, 8) states of cycle and check A/B shift
        cyc = [cur]
        z = step_m1(cur)
        while z != cur:
            cyc.append(z)
            z = step_m1(z)
        lo, hi = (d + 2) // 3, d // 2
        witnesses = []
        for k in range(1, d + 1):
            yk = cyc[k % per]
            if yk == rot(cur, k):
                witnesses.append(f"A(k={k})")
            if yk == rot(cur, -2 * k):
                witnesses.append(f"B(k={k})")
        print(f"    d={d} x0={x0} -> transient={hist[cur]}, per={per}, witnesses={witnesses[:6]}")
        for idx in range(min(per, 6)):
            print(f"      t={idx}: {cyc[idx]}  L2={sum(v*v for v in cyc[idx])}")

    # 3. IRRATIONAL / REAL-VALUED FLOATING-POINT + EXACT QUADRATIC-FIELD Q(sqrt(2), sqrt(3)) TEST!
    # Wait: T is piecewise linear with integer coeffs (0, 1, -1)! So on Q(sqrt(2), sqrt(3), sqrt(5)),
    # exact arithmetic is (a + b*sqrt(2) + c*sqrt(3) + e*sqrt(5)) with exact float/high-precision comparison!
    print("\n  Testing IRRATIONAL inputs in R^d (d=4..12, using algebraic irrationals & float64):")
    rng = random.Random(42)
    irrat_basis = [1.0, math.sqrt(2), math.sqrt(3), math.sqrt(5), math.pi, math.e, math.sqrt(7), math.sqrt(11)]
    for d in [4, 5, 6, 7, 8, 9, 10, 12]:
        n_pass, n_fail, max_trans = 0, 0, 0
        for tr in range(50):
            # Generic real vector with incommensurable entries!
            x = tuple(rng.uniform(-10.0, 10.0) + irrat_basis[i % len(irrat_basis)] * rng.uniform(-1.0, 1.0) for i in range(d))
            cur = x
            ok = False
            lo, hi = (d + 2) // 3, d // 2
            # Run up to 20000 steps checking if T^k y ≈ rot(y, k) or rot(y, -2k)
            buf = [cur]
            for step_i in range(1, 20000):
                cur = step_m1(cur)
                buf.append(cur)
                if step_i >= hi:
                    y0 = buf[step_i - hi]
                    # Check all k in [lo, hi] against y0? Better: check cur against buf[step_i - k]!
                    for k in range(lo, hi + 1):
                        prev = buf[step_i - k]
                        errA = max(abs(a - b) for a, b in zip(cur, rot(prev, k)))
                        errB = max(abs(a - b) for a, b in zip(cur, rot(prev, -2 * k)))
                        if errA < 1e-11 or errB < 1e-11:
                            ok = True
                            max_trans = max(max_trans, step_i - k)
                            break
                if ok:
                    break
            if ok:
                n_pass += 1
            else:
                n_fail += 1
                # Print residual after 20000 steps!
                best_err = 1e9
                for k in range(lo, hi + 1):
                    prev = buf[-1 - k]
                    best_err = min(best_err, max(abs(a - b) for a, b in zip(cur, rot(prev, k))),
                                   max(abs(a - b) for a, b in zip(cur, rot(prev, -2 * k))))
                if n_fail <= 3:
                    print(f"    !!! IRRATIONAL FAIL/SLOW d={d} tr={tr}: after 20k steps best_err={best_err:.4e}, state={[round(v,4) for v in cur[:6]]}")
        print(f"  d={d:2d} irrational (50 starts): pass={n_pass}/50, fail_20k={n_fail}/50, max_trans={max_trans}")


# =============================================================================
# MIRACLE 2: Ternary ring f(x,y) = 1 + [x=0] - [y=2], T_i = (f(x_i,x_{i+1}) + [i=0]) mod 3
# =============================================================================
def step_m2(w):
    L = len(w)
    return tuple((1 + (w[i] == 0) - (w[(i + 1) % L] == 2) + (i == 0)) % 3 for i in range(L))


def analyze_m2():
    print("\n=== MIRACLE 2: Ternary Ring with 1-Site Defect ===")
    # Trace the unique worst word for L=6, 7, 8 to see the exact mechanism of (L-1)^2 + 1!
    for L in [6, 7, 8]:
        w = tuple([1] + [2] * (L // 2) + [0] * (L - 1 - L // 2))
        seen = {}
        cur = w
        traj = []
        while cur not in seen:
            seen[cur] = len(traj)
            traj.append(cur)
            cur = step_m2(cur)
        trans = seen[cur]
        per = len(traj) - trans
        print(f"  L={L} worst={''.join(map(str, w))}: trans={trans} (formula={(L-1)**2+1}), per={per}")
        # Print at lap boundaries t = 0, 1, and every 2*(L-1) steps!
        lag = 2 * (L - 1)
        for lap in range(trans // lag + 2):
            t = lap * lag
            if t < len(traj):
                # Count total A+B pulses in interior
                s = traj[t]
                print(f"    lap {lap} (t={t:2d}): {''.join(map(str, s))}  #0={s.count(0)} #2={s.count(2)}")
        # Print last 3 steps before entry into cycle!
        for t in range(max(0, trans - 2), min(len(traj), trans + 2)):
            print(f"    t={t:2d} {'[ENTRY]' if t == trans else ''}: {''.join(map(str, traj[t]))}")


# =============================================================================
# MIRACLE 3: Binary 5-input rules F=0xf4f690f4 vs G=0xf4f6d0f4 (differ ONLY at w=14 = 01110)
# =============================================================================
def decode_rule(rule):
    bits = [(rule >> w) & 1 for w in range(32)]
    return bits


def step_m3(x, n, rule):
    z = x | (x << n)
    y = 0
    for j in range(n):
        if (rule >> ((z >> j) & 31)) & 1:
            y |= 1 << j
    return y


def analyze_m3():
    print("\n=== MIRACLE 3: Binary 5-Input Rules F=0xf4f690f4 vs G=0xf4f6d0f4 ===")
    F, G = 0xf4f690f4, 0xf4f6d0f4
    bF, bG = decode_rule(F), decode_rule(G)
    # Print truth table of F compared to identity/shifts!
    for shift in range(5):
        diffs = [w for w in range(32) if bF[w] != ((w >> shift) & 1)]
        print(f"  F vs bit[{shift}] (x_{{i+{shift}}}): {len(diffs)} diffs -> {[f'{w:05b}'[::-1] for w in diffs[:10]]}")
    # Check ALL 32 windows (writing x_i x_{i+1} x_{i+2} x_{i+3} x_{i+4} as string of bits 0..4)
    # Wait: in miracle_3.c, w = sum_{j=0}^4 2^j x_{i+j}, so LSB is x_i, bit 1 is x_{i+1}, ..., bit 4 is x_{i+4}!
    print("  F(x0,x1,x2,x3,x4) vs x2 (center shift right-2):")
    for w in range(32):
        x0, x1, x2, x3, x4 = [(w >> j) & 1 for j in range(5)]
        if bF[w] != x2 or bG[w] != x2:
            print(f"    w={w:2d} ({x0}{x1}{x2}{x3}{x4}): x2={x2} -> F={bF[w]}, G={bG[w]}")

    # Inspect actual weight-changing cycles AND weight-preserving cycles of F and G for L=6..12!
    for L in [6, 7, 8, 9, 10, 12]:
        m = 1 << L
        for name, rule in [("F", F), ("G", G)]:
            nxt = [step_m3(x, L, rule) for x in range(m)]
            indeg = [0] * m
            for y in nxt:
                indeg[y] += 1
            q = [x for x in range(m) if indeg[x] == 0]
            for u in q:
                v = nxt[u]
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
            core = [x for x in range(m) if indeg[x] > 0]
            # Check which core states contain 01110 (= w=14)
            def has_01110(x):
                z = x | (x << L)
                return any(((z >> j) & 31) == 14 for j in range(L))
            wt_changing_cycles = []
            vis = set()
            has14_on_wt_cyc = 0
            has14_on_const_cyc = 0
            for x in core:
                if x in vis:
                    continue
                cyc = []
                cur = x
                while cur not in vis:
                    vis.add(cur)
                    cyc.append(cur)
                    cur = nxt[cur]
                wts = {bin(s).count("1") for s in cyc}
                c14 = any(has_01110(s) for s in cyc)
                if len(wts) > 1:
                    wt_changing_cycles.append(cyc)
                    if c14:
                        has14_on_wt_cyc += 1
                else:
                    if c14:
                        has14_on_const_cyc += 1
            print(f"  L={L:2d} {name}: core={len(core):4d}, wt_changing_cycles={len(wt_changing_cycles):2d}, "
                  f"has_01110_on_wt_cyc={has14_on_wt_cyc}, has_01110_on_const_cyc={has14_on_const_cyc}")
            if name == "F" and L in (6, 7, 8, 9):
                for cyc in wt_changing_cycles[:2]:
                    print(f"      sample wt-changing cycle (len={len(cyc)}): " +
                          " -> ".join(f"{s:0{L}b}"[::-1] for s in cyc[:min(len(cyc), 6)]))


if __name__ == "__main__":
    analyze_m1()
    analyze_m2()
    analyze_m3()
