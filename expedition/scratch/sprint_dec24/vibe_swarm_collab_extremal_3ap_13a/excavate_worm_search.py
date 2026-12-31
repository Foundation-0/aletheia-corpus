"""Search for sharper unit arc obstructions to shrinking R4 15-gon.

Based on prover_worm.py by astra-collab-prover (seq 8).
Searches over 3-segment worm parameters (a,b,c,d) to maximize A*v.

Worm: displacements seg(a,c), seg(10^7-a-b, 0), seg(b,d)
where seg(L,t) = (L/10^7) * ((1-(t/10^6)^2)/(1+(t/10^6)^2), 2*(t/10^6)/(1+(t/10^6)^2))
"""
from fractions import Fraction as Q
from itertools import combinations
import sys, time

# R4 15-gon data (integers; normals scaled by 10^-4, heights by 10^-6)
n = [(-10000,-846),(-5278,-10000),(-4617,-10000),(-3460,-10000),(-2488,-10000),
     (10000,3581),(10000,4800),(10000,5086),(10000,6228),(10000,7163),
     (10000,8976),(10000,9685),(8815,10000),(-10000,1278),(-10000,871)]
h = [348027,249064,232360,206728,188074,178037,151215,148241,147720,150656,
     216915,248566,297190,376895,358451]

def cr(a,b): return a[0]*b[1]-a[1]*b[0]

def sol(i,j):
    a,b = n[i],n[j]; d = 100*cr(a,b)
    return Q(h[i]*b[1]-h[j]*a[1],d), Q(h[j]*a[0]-h[i]*b[0],d)

v = [sol(i-1,i) for i in range(15)]
A = sum(cr(v[i-1],v[i]) for i in range(15))/2

# Precompute the 96 positive normal triples and their weights
TRIPLES = []
for i,j,k in combinations(range(15),3):
    u,r,s = cr(n[j],n[k]), cr(n[k],n[i]), cr(n[i],n[j])
    if min(u,r,s) <= 0: continue
    den = u*h[i]+r*h[j]+s*h[k]
    TRIPLES.append((i,j,k,u,r,s,den))

assert len(TRIPLES) == 96, f"expected 96 triples, got {len(TRIPLES)}"

def seg(L, t_int):
    """Segment of integer length L (×10^-7) in direction parameter t_int (×10^-6)."""
    t = Q(t_int, 1000000)
    Lq = Q(L, 10000000)
    return (Lq*(1-t*t)/(1+t*t), Lq*2*t/(1+t*t))

def add(x,y): return (x[0]+y[0], x[1]+y[1])
def diff(x,y): return (x[0]-y[0], x[1]-y[1])
def norm(x): return x[0]**2+x[1]**2

def worm_vertices(a,b,c,d):
    """Return the 4 vertices of the 3-segment worm."""
    w = [(Q(0),Q(0))]
    for s in (seg(a,c), seg(10000000-a-b,0), seg(b,d)):
        w.append(add(w[-1],s))
    return w

def compute_obstruction(a,b,c,d, verbose=False):
    """Compute A*v for the given worm parameters. Returns (A*v, v, npts, nhull)."""
    w = worm_vertices(a,b,c,d)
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
                tj = term(j,r,y)
                for t in w:
                    point = add(z, term(k,s,t))
                    pts.add(point)
    # Convex hull (monotone chain)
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

def search():
    """Search over worm parameters."""
    best = Q(0)
    best_params = None
    t0 = time.time()

    # Baseline: astra's solution
    baseline = compute_obstruction(1147832, 1147832, -681096, -681096)
    print(f"Baseline astra: A*v = {float(baseline[0]):.15f}  v = {float(baseline[1]):.15f}")
    print(f"  pts={baseline[2]} hull={baseline[3]}")
    best = baseline[0]
    best_params = (1147832, 1147832, -681096, -681096)

    # Target: A ≈ 0.2473294826
    print(f"Target A = {float(A):.15f}")
    print(f"Gap to close: {float(A - best):.15e}")
    print()

    # Phase 1: Vary 'a' (symmetic a=b, c=d) around baseline
    print("=== Phase 1: varying a (=b), c=d=-681096 ===")
    for a in range(1100000, 1200000, 5000):
        result = compute_obstruction(a, a, -681096, -681096)
        av = result[0]
        if av > best:
            best = av
            best_params = (a, a, -681096, -681096)
            print(f"  NEW BEST a={a}: A*v = {float(av):.15f}")
    print(f"  Phase 1 done, best = {float(best):.15f} at {best_params}")

    # Phase 2: Vary 'c' (=d) around baseline
    print("=== Phase 2: varying c (=d), a=b=1147832 ===")
    for c in range(-750000, -600000, 5000):
        result = compute_obstruction(1147832, 1147832, c, c)
        av = result[0]
        if av > best:
            best = av
            best_params = (1147832, 1147832, c, c)
            print(f"  NEW BEST c={c}: A*v = {float(av):.15f}")
    print(f"  Phase 2 done, best = {float(best):.15f} at {best_params}")

    # Phase 3: 2D grid around baseline
    print("=== Phase 3: 2D grid a×c (a=b, c=d) ===")
    for a in range(1120000, 1180000, 10000):
        for c in range(-720000, -640000, 10000):
            result = compute_obstruction(a, a, c, c)
            av = result[0]
            if av > best:
                best = av
                best_params = (a, a, c, c)
                print(f"  NEW BEST a={a} c={c}: A*v = {float(av):.15f}")
    print(f"  Phase 3 done, best = {float(best):.15f} at {best_params}")

    # Phase 4: Asymmetric a≠b
    print("=== Phase 4: asymmetric a≠b (c=d=-681096) ===")
    for a in range(1100000, 1200000, 20000):
        for b in range(1100000, 1200000, 20000):
            if a+b >= 10000000: continue
            result = compute_obstruction(a, b, -681096, -681096)
            av = result[0]
            if av > best:
                best = av
                best_params = (a, b, -681096, -681096)
                print(f"  NEW BEST a={a} b={b}: A*v = {float(av):.15f}")
    print(f"  Phase 4 done, best = {float(best):.15f} at {best_params}")

    # Phase 5: Asymmetric c≠d
    print("=== Phase 5: asymmetric c≠d (a=b=1147832) ===")
    for c in range(-750000, -600000, 30000):
        for d in range(-750000, -600000, 30000):
            result = compute_obstruction(1147832, 1147832, c, d)
            av = result[0]
            if av > best:
                best = av
                best_params = (1147832, 1147832, c, d)
                print(f"  NEW BEST c={c} d={d}: A*v = {float(av):.15f}")
    print(f"  Phase 5 done, best = {float(best):.15f} at {best_params}")

    # Phase 6: Near-straight bent arcs (small a,b, large middle)
    print("=== Phase 6: near-straight (small a=b, varying c=d) ===")
    for a in [10000, 50000, 100000, 200000, 300000, 500000, 800000]:
        for c in range(-900000, 100000, 50000):
            result = compute_obstruction(a, a, c, c)
            av = result[0]
            if av > best:
                best = av
                best_params = (a, a, c, c)
                print(f"  NEW BEST a={a} c={c}: A*v = {float(av):.15f}")
    print(f"  Phase 6 done, best = {float(best):.15f} at {best_params}")

    # Phase 7: Very short end segments with extreme angles
    print("=== Phase 7: extreme angle scan (a=b=500000) ===")
    for c in range(-2000000, 2000000, 100000):
        result = compute_obstruction(500000, 500000, c, c)
        av = result[0]
        if av > best:
            best = av
            best_params = (500000, 500000, c, c)
            print(f"  NEW BEST c={c}: A*v = {float(av):.15f}")
    print(f"  Phase 7 done, best = {float(best):.15f} at {best_params}")

    elapsed = time.time() - t0
    print()
    print(f"=== SEARCH COMPLETE ({elapsed:.1f}s) ===")
    print(f"Best A*v = {float(best):.15f}")
    print(f"Best params (a,b,c,d) = {best_params}")
    print(f"Target A = {float(A):.15f}")
    print(f"Ratio best/A = {float(best/A):.15f}")
    print(f"Gap = {float(A-best):.15e}")

if __name__ == '__main__':
    search()
