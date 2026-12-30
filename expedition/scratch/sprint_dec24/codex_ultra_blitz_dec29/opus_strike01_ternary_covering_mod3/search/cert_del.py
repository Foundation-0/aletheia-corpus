import sys, os, json, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certify, lp_r1, lp_r1_del
def run(t, b, verbose=True):
    X = 3 ** t * 2 ** b
    mu, y, cols = lp_r1.solve(t, b)
    M0 = math.ceil(mu * X - 1e-9)
    certs = []
    M = M0
    pending = []
    while True:
        obj, yd, _ = lp_r1_del.check(t, b, M)
        if obj <= 1e-7:
            break
        pending.append((M, yd))
        M += 1
    # cover M0..M-1 with as few certificates as possible: try last y for all
    todo = list(range(M0, M))
    certs = []
    while todo:
        # use certificate from the largest remaining M
        Mc, yd = [p for p in pending if p[0] == todo[-1]][0]
        c = None
        for k in range(len(todo)):
            c = certify.certify_r1del(t, b, yd, todo[k:])
            if c:
                certs.append(c); todo = todo[:k]; break
        if c is None:
            raise RuntimeError("could not certify %s" % todo)
    return M0, M, certs
if __name__ == "__main__":
    t, b = map(int, sys.argv[1:3])
    M0, M, certs = run(t, b)
    print(t, b, "R1LINE ceil", M0, "-> Delsarte lower bound", M, "certs", [c["excluded"] for c in certs])
