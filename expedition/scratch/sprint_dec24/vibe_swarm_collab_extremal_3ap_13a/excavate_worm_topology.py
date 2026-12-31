"""Try alternative worm topologies and ultra-fine local search."""
from fractions import Fraction as Q
from itertools import combinations
from excavate_worm_search import n, h, cr, A, TRIPLES, seg, add, diff, norm
import time

def compute_obstruction_general(vertices, verbose=False):
    """Compute A*v for an arbitrary polygonal worm (list of vertices)."""
    w = vertices
    pts = set()
    for i,j,k,u,r,s,den in TRIPLES:
        def term(idx, wt, x):
            ni = n[idx]
            return (100*wt*(ni[0]*x[0]+ni[1]*x[1])/den,
                    100*wt*cr(x,ni)/den)
        for x in w:
            ti = term(i,u,x)
            for y in w:
                z = add(ti, term(j,r,y))
                for t in w:
                    point = add(z, term(k,s,t))
                    pts.add(point)
    def half(pts_list):
        z = []
        for p in pts_list:
            while len(z)>1 and cr(diff(z[-1],z[-2]),diff(p,z[-2]))<=0:
                z.pop()
            z.append(p)
        return z[:-1]
    ps = sorted(pts)
    H = half(ps) + half(reversed(ps))
    vals = []
    for i,p in enumerate(H):
        z = H[i-1]
        d = cr(z,p)
        if d <= 0: continue
        vals.append(d*d/norm(diff(p,z)))
    if not vals:
        return Q(0), Q(0), len(pts), len(H)
    v_min = min(vals)
    return A*v_min, v_min, len(pts), len(H)

def make_worm_3seg(a,b,c,d):
    """Standard 3-segment worm from prover_worm.py."""
    w = [(Q(0),Q(0))]
    for s in (seg(a,c), seg(10000000-a-b,0), seg(b,d)):
        w.append(add(w[-1],s))
    return w

def make_worm_2seg(L1, t1, L2, t2):
    """2-segment worm: two segments with lengths L1,L2 (×10^-7) and angle params t1,t2 (×10^-6)."""
    w = [(Q(0),Q(0))]
    w.append(add(w[-1], seg(L1, t1)))
    w.append(add(w[-1], seg(L2, t2)))
    return w

def make_worm_4seg(segs):
    """4-segment worm from list of (L, t) pairs."""
    w = [(Q(0),Q(0))]
    for L, t in segs:
        w.append(add(w[-1], seg(L, t)))
    return w

def make_worm_rotated_3seg(a,b,c,d, rot_t):
    """3-segment worm with middle segment at angle rot_t instead of horizontal."""
    w = [(Q(0),Q(0))]
    w.append(add(w[-1], seg(a,c)))
    w.append(add(w[-1], seg(10000000-a-b, rot_t)))
    w.append(add(w[-1], seg(b,d)))
    return w

t0 = time.time()
best = Q(0)
best_desc = ""
count = 0

def try_worm(vertices, desc):
    global best, best_desc, count
    count += 1
    r = compute_obstruction_general(vertices)
    av = r[0]
    if av > best:
        best = av
        best_desc = desc
        print(f"  NEW BEST {desc}: A*v={float(av):.15f} ratio={float(av/A):.10f}")

# Baseline
r = compute_obstruction_general(make_worm_3seg(1147832, 1147832, -681096, -681096))
best = r[0]
best_desc = "astra baseline"
print(f"Baseline: A*v={float(best):.15f} ratio={float(best/A):.10f}")
print()

# 1. Ultra-fine local search around baseline
print("=== Ultra-fine local (±10000 in a, ±10000 in c) ===")
for da in range(-10000, 10001, 2000):
    for dc in range(-10000, 10001, 2000):
        a = 1147832 + da
        c = -681096 + dc
        try_worm(make_worm_3seg(a, a, c, c), f"local a={a} c={c}")

# 2. 2-segment worms (single bend)
print("=== 2-segment worms ===")
for L1 in [1000000, 3000000, 5000000, 7000000, 9000000]:
    L2 = 10000000 - L1
    for t1 in range(-1000000, 1000001, 200000):
        for t2 in range(-1000000, 1000001, 200000):
            try_worm(make_worm_2seg(L1, t1, L2, t2), f"2seg L1={L1} t1={t1} t2={t2}")

# 3. 3-segment with rotated middle
print("=== 3-seg with rotated middle ===")
for rot in [-500000, -250000, 0, 250000, 500000]:
    for a in [500000, 1147832, 2000000]:
        for c in [-800000, -681096, -400000, 0]:
            try_worm(make_worm_rotated_3seg(a, a, c, c, rot), f"rot={rot} a={a} c={c}")

# 4. 4-segment staircase
print("=== 4-segment worms ===")
for L in [2000000, 2500000]:
    for t1 in [-500000, 0, 500000]:
        for t2 in [-500000, 0, 500000]:
            for t3 in [-500000, 0, 500000]:
                for t4 in [-500000, 0, 500000]:
                    segs = [(L,t1),(L,t2),(L,t3),(10000000-3*L,t4)]
                    if segs[-1][0] <= 0: continue
                    try_worm(make_worm_4seg(segs), f"4seg L={L} t={t1},{t2},{t3},{t4}")

# 5. Very fine c scan at fixed a
print("=== Very fine c scan (step 500) ===")
for c in range(-685096, -677096, 500):
    try_worm(make_worm_3seg(1147832, 1147832, c, c), f"fine-c c={c}")

# 6. Very fine a scan at fixed c
print("=== Very fine a scan (step 500) ===")
for a in range(1142832, 1152832, 500):
    try_worm(make_worm_3seg(a, a, -681096, -681096), f"fine-a a={a}")

elapsed = time.time() - t0
print()
print(f"=== DONE ({elapsed:.1f}s, {count} evals) ===")
print(f"Best A*v = {float(best):.15f}")
print(f"Best: {best_desc}")
print(f"Ratio to A = {float(best/A):.15f}")
print(f"Gap = {float(A-best):.15e}")
