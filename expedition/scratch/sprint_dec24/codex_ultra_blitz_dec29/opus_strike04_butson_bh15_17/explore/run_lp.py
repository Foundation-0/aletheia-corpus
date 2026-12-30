import sys, time, pickle, os
import numpy as np
from scipy.optimize import linprog
from cms_lp import classes, zfamily, phi_value, ramanujan, lower_bound

n, q, maxvals = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
strengthen = len(sys.argv) > 4 and sys.argv[4] == "s"
t0 = time.time()
cl = classes(n, q)
zs = zfamily(n, q, maxvals)
ram = ramanujan(q)
print(f"n={n} q={q} classes={len(cl)} zs={len(zs)} t={time.time()-t0:.1f}", flush=True)
cache = f"phi_{n}_{q}_{maxvals}.pkl"
if os.path.exists(cache):
    PHI = pickle.load(open(cache, "rb"))
else:
    PHI = {}
for zi, z in enumerate(zs):
    for ci, c in enumerate(cl):
        if (c, z) not in PHI:
            PHI[(c, z)] = phi_value(c, z, q, ram)
pickle.dump(PHI, open(cache, "wb"))
print(f"phi done t={time.time()-t0:.1f}", flush=True)
A = np.array([[float(PHI[(c, z)]) for c in cl] for z in zs])
lb = np.array([float(lower_bound(z, n, q)) if strengthen else 0.0 for z in zs])
# constraint: 1 + A w >= lb  ->  -A w <= 1 - lb
res = linprog(c=np.zeros(len(cl)), A_ub=-A, b_ub=1 - lb,
              A_eq=np.ones((1, len(cl))), b_eq=[n - 1], bounds=[(0, None)] * len(cl),
              method="highs")
print("status", res.status, res.message)
if res.status == 0:
    w = res.x
    for c, wi in zip(cl, w):
        if wi > 1e-9:
            print(" w", round(wi, 6), c)
