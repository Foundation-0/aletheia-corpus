"""Produce exact certificates for all t+b = 14 mixed cells, R in {1,2,3}.
Writes certificates/K_t_b_R.json (exact integers / fractions as strings)."""
import sys, os, json, math
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)


def job(cell):
    t, b, R, use_del = cell
    import certify
    X = 3 ** t * 2 ** b
    out = {"t": t, "b": b, "R": R, "X": X, "certificates": []}
    try:
        if R == 1:
            import lp_r1, lp_r1_del
            mu, y, cols = lp_r1.solve(t, b)
            target = math.ceil(mu * X - 1e-9)
            c = certify.certify("R1LINE", t, b, 1, y, target=target)
            out["certificates"].append(c)
            M = c["M_lower"]
            if use_del:
                pending = {}
                Mt = M
                while True:
                    obj, yd, _ = lp_r1_del.check(t, b, Mt)
                    if obj <= 1e-7:
                        break
                    pending[Mt] = yd
                    Mt += 1
                todo = list(range(M, Mt))
                while todo:
                    yd = pending[todo[-1]]
                    got = None
                    for k in range(len(todo)):
                        got = certify.certify_r1del(t, b, yd, todo[k:])
                        if got:
                            out["certificates"].append(got); todo = todo[:k]; break
                    if got is None:
                        out["del_error"] = "uncertified %s" % todo
                        Mt = todo[0]
                        break
                out["M_lower"] = Mt
            else:
                out["M_lower"] = M
        else:
            import lp_gx
            obj, y, cols, m = lp_gx.solve(t, b, R, Fcap=5)
            target = math.ceil(obj * X - 1e-9)
            c = certify.certify_rgx(t, b, R, y, target=target)
            out["certificates"].append(c)
            out["M_lower"] = c["M_lower"] if c else None
    except Exception as e:
        out["error"] = repr(e)
    path = os.path.join(ROOT, "certificates", "K_%d_%d_%d.json" % (t, b, R))
    with open(path, "w") as f:
        json.dump(out, f, indent=1, sort_keys=True)
    return (t, b, R, out.get("M_lower"), out.get("error"), out.get("del_error"))


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    cells = []
    for R in (1, 2, 3):
        for t in range(1, n):
            b = n - t
            cells.append((t, b, R, R == 1))
    cells.sort(key=lambda c: (c[2] != 1, -c[0]))
    with Pool(14) as p:
        for r in p.imap_unordered(job, cells):
            print(r, flush=True)
