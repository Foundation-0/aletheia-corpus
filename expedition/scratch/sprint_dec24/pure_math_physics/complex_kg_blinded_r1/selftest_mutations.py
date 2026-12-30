"""Negative controls for independent_recheck.py: every mutant must be rejected by a named mathematical test."""
import copy, io, contextlib, sys
from fractions import Fraction as F
from multiprocessing import get_context
sys.path.insert(0, sys.argv[2]); snap = sys.argv[1]; sys.argv = ["x", snap]
import independent_recheck as I
def quad(d, p, w):
    U, m = I.radial(d, 2048, 6, p, w); I.quad_forms(d, 6, p, m)
def cx(kind):
    c = I.load("complex_3"); p, w = c["params"][:], c["weights"][:]
    if kind == "base": pass
    if kind == "weights*(1-1e-5)": w = [x*99999//100000 for x in w]
    if kind == "a1 sign": p[1] = -p[1]
    if kind == "a1+1%": p[1] = p[1]*101//100
    if kind == "lambda=0.2": p[0] = 2*10**12
    if kind == "reversed weights": w = w[::-1]
    quad(3, p, w)
def cap(kind):
    c = I.load("complex_3"); b, k = c["barrier"][:], c["cap"]
    if kind == "cap-2e-9": k -= 2
    if kind == "v1 sign": b[0] = -b[0]
    if kind == "drop v56 tail": b = b[:20]+[0]*36
    I.ceiling(3, b, k)
def re(kind):
    c = copy.deepcopy(I.load("real_10")); q = c["dual"]
    if kind == "tail 0.60->0.59": q["tail"] = 59*10**7
    if kind == "slack*0.98": q["slack"] = q["slack"]*98//100
    if kind == "s+10%": q["s"] = q["s"]*11//10
    if kind == "h1 43->30": q["rows"][0][4] = 30
    if kind == "eps .38->.45": q["eps"] = 45*10**7
    if kind == "Q+1": c["result"]["Q"] += 1
    I.real_case(10, c)
def rg(kind):
    c = copy.deepcopy(I.load("real_gaussian"))
    if kind == "gain": c["params"]["gain"] = [2, 10**7]
    I.real_gaussian(c)
def bm(kind):
    c = I.load("benchmarks")
    if kind == "Davie root+20": c["roots"]["Davie"] += 20
    if kind == "shift5 end": c["enclosures"]["shift5"] = [x+1 for x in c["enclosures"]["shift5"]]
    I.benchmarks(c)
J = [(cx, k) for k in ("base", "weights*(1-1e-5)", "a1 sign", "a1+1%", "lambda=0.2", "reversed weights")] + \
    [(cap, k) for k in ("base", "cap-2e-9", "v1 sign", "drop v56 tail")] + \
    [(re, k) for k in ("base", "tail 0.60->0.59", "slack*0.98", "s+10%", "h1 43->30", "eps .38->.45", "Q+1")] + \
    [(rg, k) for k in ("base", "gain")] + [(bm, k) for k in ("base", "Davie root+20", "shift5 end")]
def run(t):
    f, k = t; o = io.StringIO()
    with contextlib.redirect_stdout(o):
        try: f(k); r = "ACCEPTED"
        except SystemExit: r = "rejected"
    return f.__name__, k, r, o.getvalue().strip()
if __name__ == "__main__":
    bad = 0
    with get_context("fork").Pool(4) as p:
        for n, k, r, o in p.map(run, J, chunksize=1):
            ok = (r == "ACCEPTED") == (k == "base"); bad += not ok
            print("%-5s %-20s %s %s %s" % (n, k, r, o, "" if ok else "<<< UNEXPECTED"))
    print("unexpected:", bad)
