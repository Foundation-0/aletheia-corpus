import sys, time, os, subprocess, itertools, pickle
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from cms_lp import cyclo, canon_class, zfamily, lower_bound, units

HERE = os.path.dirname(os.path.abspath(__file__))


def residues(q):
    phi = cyclo(q)
    deg = len(phi) - 1
    out = []
    for a in range(q):
        p = [0] * (q)
        p[a] = 1
        for k in range(q - 1, deg - 1, -1):
            if p[k]:
                f = p[k]
                for j in range(deg + 1):
                    p[k - deg + j] -= f * phi[j]
        out.append(tuple(p[:deg]))
    return out


def vanishing_mitm(n, q):
    r = residues(q)
    deg = len(r[0])
    h = q // 2
    A, B = list(range(h)), list(range(h, q))

    def half(idx):
        tab = {}
        def rec(i, left, cur, res):
            if i == len(idx):
                tab.setdefault((tuple(res), n - left), []).append(tuple(cur))
                return
            for v in range(left + 1):
                cur.append(v)
                rec(i + 1, left - v, cur, [res[k] + v * r[idx[i]][k] for k in range(deg)])
                cur.pop()
        rec(0, n, [], [0] * deg)
        return tab
    ta, tb = half(A), half(B)
    out = []
    for (res, used), lst in ta.items():
        key = (tuple(-x for x in res), n - used)
        if key in tb:
            for x in lst:
                for y in tb[key]:
                    out.append(x + y)
    return out


def classes(n, q):
    s = set()
    for c in vanishing_mitm(n, q):
        s.add(canon_class(c, q))
    return sorted(s)


def phi_table(n, q, cl, zs):
    inp = [f"{n} {q}", str(len(cl))] + [" ".join(map(str, c)) for c in cl]
    inp += [str(len(zs))] + [" ".join(map(str, z)) for z in zs]
    out = subprocess.run([os.path.join(HERE, "phi")], input="\n".join(inp) + "\n",
                         capture_output=True, text=True, check=True).stdout
    rows = []
    for line in out.strip().split("\n"):
        rows.append([Fraction(*map(int, e.split("/"))) for e in line.split()])
    return rows


if __name__ == "__main__":
    n, q, maxvals = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    strengthen = "s" in sys.argv[4:]
    t0 = time.time()
    cl = classes(n, q)
    zs = zfamily(n, q, maxvals)
    print(f"n={n} q={q} classes={len(cl)} zs={len(zs)} t={time.time()-t0:.1f}", flush=True)
    rows = phi_table(n, q, cl, zs)
    print(f"phi t={time.time()-t0:.1f}", flush=True)
    pickle.dump((cl, zs, rows), open(f"tab_{n}_{q}_{maxvals}.pkl", "wb"))
    A = np.array([[float(x) for x in r] for r in rows])
    lb = np.array([float(lower_bound(z, n, q)) if strengthen else 0.0 for z in zs])
    res = linprog(c=np.zeros(len(cl)), A_ub=-A, b_ub=1 - lb,
                  A_eq=np.ones((1, len(cl))), b_eq=[n - 1], bounds=[(0, None)] * len(cl),
                  method="highs")
    print("status", res.status, res.message, flush=True)
    if res.status == 0:
        for c, wi in zip(cl, res.x):
            if wi > 1e-9:
                print(" w", round(wi, 6), c)
