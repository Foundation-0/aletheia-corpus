import math, random

# ==========================================================================
# DEEP PROBE & SELF-GUILLOTINE OF TERRITORY 3 AND TERRITORY 1 ROUND-1 HITS
# ==========================================================================

def med3(a, b, c):
    return a + b + c - min(a, b, c) - max(a, b, c)

def sgn(x):
    if x > 1e-12: return 1.0
    if x < -1e-12: return -1.0
    return 0.0

def test_real_map(name, fn, n_trials=400, max_t=1000, scale=100.0):
    rng = random.Random(20270101)
    pers = {}
    max_tr = 0
    fails = 0
    non_int = 0
    zero_cyc = 0
    ex = None
    for k in range(n_trials):
        # Mix normal irrationals, huge scales, tiny scales, all-positive, all-negative
        if k < n_trials // 4:
            s = scale
        elif k < n_trials // 2:
            s = 0.01
        elif k < 3 * n_trials // 4:
            s = 10000.0
        else:
            s = 1.0
        x2 = rng.uniform(-s, s) + 1e-7 * math.pi
        x1 = rng.uniform(-s, s) + 1e-7 * math.e
        x0 = rng.uniform(-s, s) + 1e-7 * math.sqrt(2)
        if k % 17 == 0:
            x2, x1, x0 = abs(x2), abs(x1), abs(x0)
        elif k % 17 == 1:
            x2, x1, x0 = -abs(x2), -abs(x1), -abs(x0)
        hist = [x2, x1, x0]
        a, b, c = x2, x1, x0
        found = -1
        for t in range(max_t):
            nxt = fn(c, b, a)
            if not math.isfinite(nxt) or abs(nxt) > 1e12:
                break
            a, b, c = b, c, nxt
            hist.append(nxt)
            # check recent period up to t+1
            tol = 1e-7 * max(1.0, abs(a), abs(b), abs(c))
            for j in range(len(hist) - 3):
                if abs(hist[j] - a) < tol and abs(hist[j+1] - b) < tol and abs(hist[j+2] - c) < tol:
                    found = (len(hist) - 3) - j
                    tr = j
                    cyc = hist[j:len(hist)-3]
                    break
            if found > 0:
                break
        if found < 0:
            fails += 1
        else:
            pers[found] = pers.get(found, 0) + 1
            if tr > max_tr: max_tr = tr
            if max(abs(v) for v in cyc) < 1e-6: zero_cyc += 1
            if any(abs(v - round(v)) > 1e-4 for v in cyc): non_int += 1
            if ex is None:
                ex = (round(x2,3), round(x1,3), round(x0,3), tr, found, [round(v,4) for v in cyc[:12]])
    print(f"[{name}] fails={fails}/{n_trials} zero={zero_cyc} non_int={non_int} maxT={max_tr} pers={dict(sorted(pers.items())[:12])}")
    if ex:
        print(f"   ex: init=({ex[0]},{ex[1]},{ex[2]}) tr={ex[3]} P={ex[4]} cyc={ex[5]}")

print("=== TERRITORY 3A CANDIDATES (400 multi-scale real trials up to 1e4!) ===")
# 1. Homogeneous NONINV P=11: x_{t+1} = (x_{t-2}>0) ? x_t - x_{t-1} : x_{t-1} - x_{t-2}
test_real_map("3A_hom_P11", lambda x0,x1,x2: (x0-x1) if x2>0 else (x1-x2))
# 2. Homogeneous NONINV P=24 (maxT=0!): x_{t+1} = (x_t>x_{t-1}) ? -x_{t-2} : x_t - x_{t-1} + x_{t-2}
test_real_map("3A_hom_P24_T0", lambda x0,x1,x2: (-x2) if x0>x1 else (x0-x1+x2))
# 3. Homogeneous INV P=18: x_{t+1} = (x_{t-2}>0) ? x_{t-1}-x_{t-2} : x_t-x_{t-2}
test_real_map("3A_hom_P18_inv", lambda x0,x1,x2: (x1-x2) if x2>0 else (x0-x2))
# 4. Homogeneous NONINV P=16: x_{t+1} = (x_{t-2}>0) ? x_{t-1}+x_{t-2} : -x_t-x_{t-1}-x_{t-2}
test_real_map("3A_hom_P16", lambda x0,x1,x2: (x1+x2) if x2>0 else (-x0-x1-x2))
# 5. Inhomog NONINV P=30: x_{t+1} = (x_t>0) ? 1-x_t-x_{t-1} : -x_{t-2}
test_real_map("3A_inh_P30", lambda x0,x1,x2: (1-x0-x1) if x0>0 else (-x2))
# 6. Inhomog NONINV P=24: x_{t+1} = (x_t>0) ? 1+x_t-x_{t-1}-x_{t-2} : -x_t
test_real_map("3A_inh_P24_a", lambda x0,x1,x2: (1+x0-x1-x2) if x0>0 else (-x0))
# 7. Inhomog NONINV P=24: x_{t+1} = (x_t>x_{t-1}) ? 1-x_{t-1} : -x_t+x_{t-1}-x_{t-2}
test_real_map("3A_inh_P24_b", lambda x0,x1,x2: (1-x1) if x0>x1 else (-x0+x1-x2))
# 8. Inhomog NONINV P=15: x_{t+1} = (x_t>x_{t-1}) ? 1+x_{t-2} : x_t-x_{t-1}
test_real_map("3A_inh_P15", lambda x0,x1,x2: (1+x2) if x0>x1 else (x0-x1))
# 9. Homogeneous mult-3 periods (15..150!): x_{t+1} = (x_t>x_{t-1}) ? x_{t-1}-x_{t-2} : x_{t-2}
test_real_map("3A_hom_mult3", lambda x0,x1,x2: (x1-x2) if x0>x1 else (x2))
# 10. Homogeneous P in {4,36,44,52}: x_{t+1} = (x_t>0) ? x_t-x_{t-1}+x_{t-2} : -x_t+x_{t-1}-x_{t-2}
test_real_map("3A_hom_P4_36_44_52", lambda x0,x1,x2: (x0-x1+x2) if x0>0 else (-x0+x1-x2))
# 11. Homogeneous P in {3,21}: x_{t+1} = (x_t>0) ? x_{t-2} : -x_{t-2}
test_real_map("3A_hom_P3_21", lambda x0,x1,x2: x2 if x0>0 else -x2)

print("\n=== TERRITORY 3B MEDIAN+SIGN CANDIDATES ===")
# 1. -med + sgn(x_t - x_{t-1}) -> P=18?
test_real_map("3B_med_P18", lambda x0,x1,x2: -med3(x0,x1,x2) + sgn(x0-x1))
# 2. x_t - med + sgn(x_t - x_{t-1}) -> P=13?
test_real_map("3B_med_P13", lambda x0,x1,x2: x0 - med3(x0,x1,x2) + sgn(x0-x1))
# 3. x_t - med + sgn(x_t - x_{t-2}) -> P=7?
test_real_map("3B_med_P7", lambda x0,x1,x2: x0 - med3(x0,x1,x2) + sgn(x0-x2))
# 4. med - x_t - sgn(x_t - x_{t-2}) -> P=22?
test_real_map("3B_med_P22", lambda x0,x1,x2: med3(x0,x1,x2) - x0 - sgn(x0-x2))
# 5. med - x_{t-1} - sgn(x_t - x_{t-2}) -> P=16?
test_real_map("3B_med_P16", lambda x0,x1,x2: med3(x0,x1,x2) - x1 - sgn(x0-x2))
# 6. -med + x_{t-2} - sgn(x_t) -> P=[42,42,...,249]
test_real_map("3B_med_var", lambda x0,x1,x2: -med3(x0,x1,x2) + x2 - sgn(x0))

print("\n=== TERRITORY 1A TOURNAMENT CANDIDATES (n=4..14 & GENERAL GRAPHS!) ===")
def step_t1a_v12_e01_m1(adj, s):
    # adj[i][j] in {-1, 0, +1}, adj[i][j] = -adj[j][i]
    # v=12: sgn_sum = sum_j adj[i][j] * (2*s[j]-1)  (out1-out0 - (in1-in0))
    # wait in C: dir=1 means i->j, so adj[i][j]=+1, adj[j][i]=-1.
    # sgn_sum[i] = sum_j adj[i][j] * (2*s[j]-1). ns[i] = 1 if sgn_sum>0 else (0 if sgn_sum<0 else s[i])
    # e=0x1, m=1: flip edge (i,j) iff ns[i]==0 and ns[j]==0!
    n = len(s)
    ns = [0]*n
    for i in range(n):
        tot = 0
        for j in range(n):
            if adj[i][j] != 0:
                tot += adj[i][j] * (2*s[j] - 1)
        ns[i] = 1 if tot > 0 else (0 if tot < 0 else s[i])
    nadj = [row[:] for row in adj]
    for i in range(n):
        for j in range(i+1, n):
            if nadj[i][j] != 0 and ns[i] == 0 and ns[j] == 0:
                nadj[i][j] = -nadj[i][j]
                nadj[j][i] = -nadj[j][i]
    return nadj, ns

def test_t1a_rule(name, step_fn, n_list, trials=60):
    rng = random.Random(12345)
    print(f"--- {name} ---")
    for n in n_list:
        pers = {}
        max_tr = 0
        for k in range(trials):
            adj = [[0]*n for _ in range(n)]
            for i in range(n):
                for j in range(i+1, n):
                    d = 1 if rng.random() < 0.5 else -1
                    adj[i][j] = d; adj[j][i] = -d
            s = [rng.randint(0,1) for _ in range(n)]
            seen = {}
            t = 0
            while t < 500:
                key = (tuple(s), tuple(adj[i][j] for i in range(n) for j in range(i+1, n)))
                if key in seen:
                    p = t - seen[key]
                    tr = seen[key]
                    pers[p] = pers.get(p, 0) + 1
                    if tr > max_tr: max_tr = tr
                    break
                seen[key] = t
                adj, s = step_fn(adj, s)
                t += 1
            else:
                pers[-1] = pers.get(-1, 0) + 1
        print(f"  K_{n:2d}: maxT={max_tr:3d} pers={dict(sorted(pers.items()))}")

test_t1a_rule("v12_e01_m1 (skew-maj + flip 0->0)", step_t1a_v12_e01_m1, [4,5,6,7,8,9,10,11,12,14], trials=50)

def step_t1a_v10_e0b_m0(adj, s):
    n = len(s)
    ns = [0]*n
    for i in range(n):
        indeg = sum(1 for j in range(n) if adj[i][j] == -1)
        outdeg = sum(1 for j in range(n) if adj[i][j] == 1)
        ns[i] = 1 if indeg > outdeg else (0 if indeg < outdeg else s[i])
    nadj = [row[:] for row in adj]
    for i in range(n):
        for j in range(i+1, n):
            if nadj[i][j] != 0:
                tail_s = s[i] if nadj[i][j] == 1 else s[j]
                head_s = s[j] if nadj[i][j] == 1 else s[i]
                if not (tail_s == 1 and head_s == 0): # e=0xb
                    nadj[i][j] = -nadj[i][j]
                    nadj[j][i] = -nadj[j][i]
    return nadj, ns

test_t1a_rule("v10_e0b_m0 (score-maj + flip unless 1->0)", step_t1a_v10_e0b_m0, [4,5,6,7,8,9,10], trials=50)
