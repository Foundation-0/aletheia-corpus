"""One-off attack on check_certificate.py: mutate numbers in valid certificates; for every mutant the
checker still accepts, search for an exact concrete counterexample. argv: deliverable dir, seed, seconds."""
import sys, json, glob, random, copy, time
sys.path.insert(0, sys.argv[1])
from fractions import Fraction as Q
import check_certificate as C
from blood_continuum_ir import Block, run_block, step, INF, ProofInvalid
R = random.Random(int(sys.argv[2])); end = time.time() + float(sys.argv[3])
certs = [json.load(open(p)) for p in sorted(glob.glob(sys.argv[1] + "/certificates/*.json"))]
def b(v): return {"inf": INF, "-inf": -INF}.get(v) if v in ("inf", "-inf") else Q(v)
def tweak(s):
    if s in ("inf", "-inf"): return str(R.randint(-3, 3))
    v = Q(s); return str(R.choice([v * Q(R.randint(5, 15), 10), v + Q(R.randint(-4, 4), 10), -v, v * 2, v + 1, v / 2, v * Q(R.randint(97, 103), 100)]))
def sites(c):
    out = []
    for bl in c["program"]["blocks"]:
        for i in bl["insts"]:
            if i[1] in ("const", "input"): out += [(i, k) for k in range(2, len(i))]
    out += [(x, k) for x in c["program"]["pre"]["box"] for k in (0, 1)]
    for s in c["states"].values():
        if s: out += [(x, k) for x in s["box"] for k in (0, 1)]
    for cl in c["claims"]:
        out += [(cl, k) for k in ("lo", "hi", "kappa", "gamma", "level") if k in cl]
        for r in cl.get("P", []): out += [(r, k) for k in range(len(r))]
        if cl.get("at"): out += [(cl["at"], k) for k in range(len(cl["at"]))]
    return out
def pt(box, winv):
    y = []
    for lo, hi in box:
        lo, hi = b(lo), b(hi); lo = lo if lo > -INF else min(hi, 0) - 50; hi = hi if hi < INF else lo + 50
        y.append(lo + (hi - lo) * Q(R.choice([0, 0, 8, 8, R.randint(0, 8)]), 8))
    return [sum(Q(a) * v for a, v in zip(r, y)) for r in winv]
def member(st, x): return all(b(lo) <= sum(Q(a) * v for a, v in zip(w, x)) <= b(hi) for w, (lo, hi) in zip(st["W"], st["box"]))
def qf(P, u, v): return sum(Q(P[i][j]) * u[i] * v[j] for i in range(len(u)) for j in range(len(v)))
def attack(c):
    p = c["program"]; bl = {}
    for j in p["blocks"]:
        k = Block(j["id"], []); k.params, k.insts, k.term = j["params"], j["insts"], j["term"]; bl[k.id] = k
    def feed(k): return [Q(i[2]) + (Q(i[3]) - Q(i[2])) * Q(R.randint(0, 4), 4) for i in k.insts if i[1] == "input"]
    for _ in range(12):
        x, at = pt(p["pre"]["box"], p["pre"]["Winv"]), p["blocks"][0]["id"]
        for _ in range(8):
            if c["states"][at] is None or not member(c["states"][at], x): return "orbit left the state"
            e = run_block(bl[at], x, feed(bl[at]))
            at, x = step(bl[at], e, R.randint(0, 5))
            if at is None: break
    for i, st in c["states"].items():
        if st is None: continue
        for _ in range(12):
            x = pt(st["box"], st["Winv"]); e = run_block(bl[i], x, feed(bl[i])); ch = R.randint(0, 5); to, fx = step(bl[i], e, ch)
            if to and not (c["states"][to] and member(c["states"][to], fx)): return "state not inductive"
            for cl in c["claims"]:
                if cl["block"] != i: continue
                if cl["type"] == "range":
                    v = e[cl["reg"]]
                    if not b(cl["lo"]) <= v <= b(cl["hi"]): return "range claim false"
                if cl["type"] == "quad":
                    y = [Q(v) for v in cl["at"]] if cl.get("at") else pt(st["box"], st["Winv"])
                    fy = step(bl[i], run_block(bl[i], y, feed(bl[i])), ch)[1]
                    u, d = [a - z for a, z in zip(x, y)], [a - z for a, z in zip(fx, fy)]
                    n2 = sum(a * a for a in u); g = Q(cl.get("gamma", 0))
                    if p["kind"] == "flow":
                        if 2 * qf(cl["P"], u, d) > -g * n2: return "flow decrease false"
                    elif qf(cl["P"], d, d) > Q(cl.get("kappa", 1)) * qf(cl["P"], u, u) - g * n2: return "map decrease false"
                    if "level" in cl:
                        r = [R.randint(-9, 9) for _ in u]
                        if any(r):
                            t = Q(int((Q(cl["level"]) / qf(cl["P"], r, r)) ** Q(1, 2) * 10**6), 10**6 + 1)
                            if not member(st, [a + t * z for a, z in zip(y, r)]): return "sublevel leaves state"
    return None
n = acc = 0; bad = []
while time.time() < end:
    i = R.randrange(len(certs)); c = copy.deepcopy(certs[i])
    if i in (9, 10) and R.random() < .8: continue
    for o, k in R.sample(sites(c), R.choice([1, 1, 2, 3])): o[k] = tweak(o[k])
    n += 1; ok, _ = C.verdict(json.dumps(c))
    if ok:
        acc += 1
        try: why = attack(c)
        except (ZeroDivisionError, ProofInvalid) as e: why = "fault " + type(e).__name__
        if why: bad.append((c["program"]["name"], why)); print("UNSOUND", bad[-1]); json.dump(c, open(f"{sys.argv[2]}.bad.json", "w"))
print(f"seed {sys.argv[2]}: mutants {n}, accepted {acc}, concretely refuted after acceptance {len(bad)}")
