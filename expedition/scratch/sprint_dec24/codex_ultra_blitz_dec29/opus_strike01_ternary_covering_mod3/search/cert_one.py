import sys, os, json, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certify
def run(t, b, R, Fcap=5):
    X = 3 ** t * 2 ** b
    if R == 1:
        import lp_r1
        mu, y, cols = lp_r1.solve(t, b)
        target = math.ceil(mu * X - 1e-9)
        c = certify.certify("R1LINE", t, b, 1, y, target=target)
    else:
        import lp_gx
        obj, y, cols, m = lp_gx.solve(t, b, R, Fcap=Fcap)
        target = math.ceil(obj * X - 1e-9)
        c = certify.certify_rgx(t, b, R, y, target=target)
    return c, target
if __name__ == "__main__":
    t, b, R = map(int, sys.argv[1:4])
    c, target = run(t, b, R)
    print(json.dumps({k: c[k] for k in ("model", "t", "b", "R", "bound", "M_lower", "Fver")} if c else None), "target", target)
