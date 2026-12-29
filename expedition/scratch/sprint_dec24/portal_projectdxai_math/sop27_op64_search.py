#!/usr/bin/env python3
"""Local search (swap moves) minimising margin_j = Phi_U(S;2r) - r*max(0,r-d_cl-j)
over simple rank-r configurations of m=3r points in PG(r-1,p). Exact F_p ints."""
import random, sys, json, importlib.util
spec = importlib.util.spec_from_file_location("pr", sys.argv[1]); pr = importlib.util.module_from_spec(spec); spec.loader.exec_module(pr)
r, p, j, iters, seed = map(int, sys.argv[2:7])
random.seed(seed); pts = pr.proj_points(r, p); m = 3 * r
def score(sub):
    S = [pts[i] for i in sub]; R, b, s = pr.analyse(S, p)
    if R != r: return None
    phi = pr.phi_U(b, R, 2 * r)
    return phi - r * max(0, r - s - j), s, phi, [b[k] for k in range(1, R + 1)]
best = None
for restart in range(1000):
    cur = random.sample(range(len(pts)), m); sc = score(cur)
    if sc is None: continue
    for it in range(iters):
        nxt = cur[:]; out = random.randrange(m)
        cand = random.choice([i for i in range(len(pts)) if i not in cur]); nxt[out] = cand
        s2 = score(nxt)
        if s2 is not None and s2[0] <= sc[0]: cur, sc = nxt, s2
    if best is None or sc[0] < best[0]:
        best = sc + ([pts[i] for i in sorted(cur)],)
        print(json.dumps({"r": r, "p": p, "j": j, "restart": restart, "margin": sc[0], "s": sc[1], "phi": sc[2], "bstar": sc[3]}), flush=True)
    if best[0] < 0 and restart > 3: break
    if restart >= int(sys.argv[7]) : break
print("FINAL", json.dumps({"r": r, "p": p, "j": j, "best": best[:4], "witness": best[4]}))
