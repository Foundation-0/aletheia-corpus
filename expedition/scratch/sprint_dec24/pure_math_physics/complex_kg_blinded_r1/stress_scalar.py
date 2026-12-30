"""FLOATING-POINT adversarial heuristic only (not part of the proof): alternating maximisation
f <- phase(Tg), g <- phase(Tf) over charge-one functions of the first coordinate,
f = e^{i phi} e^{i a(x)}, with the certified multipliers. Any score above U would refute the claim."""
import gzip, json, sys, cmath, math, random
from fractions import Fraction as Fr
sys.path.insert(0, sys.argv[2])
S = sys.argv[1]
def load(n): return json.load(gzip.open(S+"/cert_"+n+".json.gz"))
random.seed(7)
import independent_recheck as I
def ev(p, x):
    s = 0.0
    for c in reversed(p): s = s*x+c
    return s
for d in (2, 3, 4, 5, 6, 0):
    c = load("complex_%d" % d if d else "complex_gaussian")
    K = c["K"]; lam = c["params"][0]/1e13
    eig = [1.0+lam]+[-x/1e13 for x in c["params"][1:]]
    ps, ns = I.ortho(d, 0, 1, K)
    ps = [[float(t) for t in p] for p in ps]; ns = [float(t) for t in ns]
    n = 1500                        # quantile midpoints of nu
    xs = [(1-(1-(i+.5)/n)**(1/(d-1))) if d else -math.log(1-(i+.5)/n) for i in range(n)]
    B = [[math.sqrt(x)*ev(p, x)/math.sqrt(q) for x in xs] for p, q in zip(ps, ns)]
    U = c["cost"][1]/1e83
    def T(f):
        out = [-lam*z for z in f]
        for e, b in zip(eig, B):
            m = sum(z*y for z, y in zip(f, b))/n*e
            out = [o+m*y for o, y in zip(out, b)]
        return out
    best = 0
    for trial in range(8):
        k = random.uniform(0, 3)
        g = [cmath.exp(1j*(random.choice((-1, 1))*k*math.exp(-x*random.uniform(3, 30)) if trial else 0)) for x in xs]
        for it in range(40):
            h = T(g); f = [z/abs(z) if z else 1 for z in h]
            h = T(f); sc = sum(map(abs, h))/n
            g = [z/abs(z) if z else 1 for z in h]
        best = max(best, sc)
    print("d=%s  best trial score %.9f   certified U %.9f   slack %.2e" % (d or "Gauss", best, U, U-best), flush=True)
