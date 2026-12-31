"""Minimal worm topology test — just a few key alternatives."""
from fractions import Fraction as Q
from excavate_worm_search import n, h, cr, A, TRIPLES, seg, add, diff, norm
import time, sys

def compute_obstruction_general(vertices):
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
                    pts.add(add(z, term(k,s,t)))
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
        return Q(0), len(pts), len(H)
    v_min = min(vals)
    return A*v_min, len(pts), len(H)

def make_worm(segs):
    w = [(Q(0),Q(0))]
    for L, t in segs:
        w.append(add(w[-1], seg(L, t)))
    return w

t0 = time.time()
best = Q(0)
best_desc = ""

# Baseline
r = compute_obstruction_general(make_worm([(1147832,-681096),(10000000-2*1147832,0),(1147832,-681096)]))
best = r[0]
best_desc = "astra baseline"
print(f"Baseline: A*v={float(best):.15f} ratio={float(best/A):.10f}", flush=True)

tests = [
    # Ultra-fine around baseline
    ("fine-a+2000", [(1149832,-681096),(10000000-2*1149832,0),(1149832,-681096)]),
    ("fine-a-2000", [(1145832,-681096),(10000000-2*1145832,0),(1145832,-681096)]),
    ("fine-c+2000", [(1147832,-679096),(10000000-2*1147832,0),(1147832,-679096)]),
    ("fine-c-2000", [(1147832,-683096),(10000000-2*1147832,0),(1147832,-683096)]),
    ("fine-ac++", [(1149832,-679096),(10000000-2*1149832,0),(1149832,-679096)]),
    ("fine-ac--", [(1145832,-683096),(10000000-2*1145832,0),(1145832,-683096)]),
    # 2-segment: single bend at various angles
    ("2seg-90deg", [(5000000,0),(5000000,1000000)]),  # L-shape
    ("2seg-shallow", [(5000000,0),(5000000,100000)]),  # very shallow bend
    ("2seg-45deg", [(5000000,0),(5000000,414214)]),   # ~45 deg
    # 3-seg with rotated middle
    ("rot-mid+25k", [(1147832,-681096),(10000000-2*1147832,250000),(1147832,-681096)]),
    ("rot-mid-25k", [(1147832,-681096),(10000000-2*1147832,-250000),(1147832,-681096)]),
    # Asymmetric
    ("asym-a", [(1000000,-681096),(10000000-1000000-1300000,0),(1300000,-681096)]),
    ("asym-c", [(1147832,-800000),(10000000-2*1147832,0),(1147832,-500000)]),
    # 4-segment
    ("4seg-equal", [(2500000,0),(2500000,500000),(2500000,0),(2500000,-500000)]),
    # Near-straight: tiny bend
    ("near-straight-1", [(100000,500000),(9800000,0),(100000,500000)]),
    ("near-straight-2", [(100000,-500000),(9800000,0),(100000,500000)]),
    # Opposite angles
    ("opposite", [(1147832,-681096),(10000000-2*1147832,0),(1147832,681096)]),
]

for desc, segs in tests:
    try:
        w = make_worm(segs)
        r = compute_obstruction_general(w)
        av = r[0]
        marker = " <<< NEW BEST" if av > best else ""
        print(f"  {desc}: A*v={float(av):.15f} ratio={float(av/A):.10f} pts={r[1]} hull={r[2]}{marker}", flush=True)
        if av > best:
            best = av
            best_desc = desc
    except Exception as e:
        print(f"  {desc}: ERROR {e}", flush=True)

elapsed = time.time() - t0
print(f"\n=== DONE ({elapsed:.1f}s) ===")
print(f"Best: {best_desc} A*v={float(best):.15f} ratio={float(best/A):.15f}")
