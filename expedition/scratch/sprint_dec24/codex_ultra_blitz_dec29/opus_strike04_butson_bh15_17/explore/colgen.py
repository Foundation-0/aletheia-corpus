"""Column generation for the strengthened CMS LP (floating point, exploration)."""
import sys, time, os, subprocess, pickle
import numpy as np
from scipy.optimize import linprog
from run_lp2 import classes
from cms_lp import zfamily, lower_bound

HERE = os.path.dirname(os.path.abspath(__file__))
n, q = int(sys.argv[1]), int(sys.argv[2])
T = int(sys.argv[3]) if len(sys.argv) > 3 else 300
cl = classes(n, q)
zs = zfamily(n, q, 2)


def table(zlist):
    inp = [f"{n} {q}", str(len(cl))] + [" ".join(map(str, c)) for c in cl]
    inp += [str(len(zlist))] + [" ".join(map(str, z)) for z in zlist]
    out = subprocess.run([os.path.join(HERE, "sep"), "tab"], input="\n".join(inp) + "\n",
                         capture_output=True, text=True, check=True).stdout
    return [list(map(float, l.split())) for l in out.strip().split("\n")]


rows = table(zs)
t0 = time.time()
for it in range(60):
    A = np.array(rows)
    lb = np.array([float(lower_bound(z, n, q)) for z in zs])
    res = linprog(c=np.zeros(len(cl)), A_ub=-A, b_ub=1 - lb, A_eq=np.ones((1, len(cl))),
                  b_eq=[n - 1], bounds=[(0, None)] * len(cl), method="highs")
    print(f"it {it} zs={len(zs)} status={res.status} t={time.time()-t0:.0f}", flush=True)
    if res.status != 0:
        print("INFEASIBLE")
        pickle.dump((cl, zs, rows), open(f"infeas_{n}_{q}.pkl", "wb"))
        break
    supp = [(w, c) for w, c in zip(res.x, cl) if w > 1e-10]
    for w, c in supp:
        print("   w %.6f" % w, c, flush=True)
    inp = [f"{n} {q}", str(len(supp))] + [f"{float(w)!r} " + " ".join(map(str, c)) for w, c in supp]
    p = subprocess.run([os.path.join(HERE, "sep"), "sep", str(T)], input="\n".join(inp) + "\n",
                       capture_output=True, text=True, check=True)
    print("  ", p.stderr.strip(), flush=True)
    new = []
    for line in p.stdout.strip().split("\n"):
        if not line.strip():
            continue
        parts = line.split()
        z = tuple(map(int, parts[1:]))
        if z not in zs:
            new.append(z)
    if not new:
        print("FEASIBLE over all z (no violated constraint)")
        pickle.dump((cl, zs, rows, res.x), open(f"feas_{n}_{q}.pkl", "wb"))
        break
    rows += table(new)
    zs += new
