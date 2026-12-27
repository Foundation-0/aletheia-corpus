"""Independent checker for blood-continuum-ai certificates. Shares no code with the solver.
Recomputes in exact Fraction arithmetic: program well-formedness and effects, W * Winv = I, init <= X,
F#(X) <= X, every division/trap obligation, and every claim. It never iterates, widens or searches.
Usage: check_certificate.py CERT.json...   (exit status 0 only if every certificate is accepted)"""
import json
import sys
from fractions import Fraction as F
from itertools import combinations, count, product
from pathlib import Path
NARGS = {"const": 1, "neg": 1, "input": 2, "add": 2, "sub": 2, "mul": 2, "div": 2, "le": 2, "lt": 2}
SIGNS = {"neg": [-1], "add": [1, 1], "sub": [1, -1]}
class Reject(Exception): pass
def need(ok, why):
    if not ok:
        raise Reject(why)

def literal(v):
    need(type(v) in (int, str), "expected rational literal")
    return F(v)

def unique(pairs):
    obj = dict(pairs)
    need(len(obj) == len(pairs), "duplicate object key")
    return obj

def ends(lo, hi):                            # None encodes an infinite endpoint, legal only on its own side
    need(lo != "inf" and hi != "-inf", "misplaced infinity")
    return [None if v in ("inf", "-inf") else literal(v) for v in (lo, hi)]

def mat(m, r, c):
    need(type(m) is list and all(type(row) is list for row in m), "expected matrix")
    need([len(row) for row in m] == [c] * r, "bad matrix shape")
    return [[literal(v) for v in row] for row in m]
def dot(u, v): return sum((a * b for a, b in zip(u, v)), F(0))
def is_inverse(a, b): return all(dot(r, c) == (i == j) for i, r in enumerate(a) for j, c in enumerate(zip(*b)))
# A value is (lo, hi, form): endpoints or None, and form = {0: centre, k: coefficient of e_k} or None.
def tight(lo, hi, f):
    if f is not None:
        r = sum(abs(c) for k, c in f.items() if k)
        lo = f[0] - r if lo is None else max(lo, f[0] - r)
        hi = f[0] + r if hi is None else min(hi, f[0] + r)
    return lo, hi, f
def con(c):
    need(type(c) in (F, int), "inexact constant")
    return F(c), F(c), {0: F(c)}
def var(lo, hi, new):
    need(all(v is None or type(v) in (int, F) for v in (lo, hi)), "inexact interval")
    lo, hi = (F(v) if type(v) is int else v for v in (lo, hi))
    if lo is None or hi is None:
        return lo, hi, None
    need(lo <= hi, "empty range")
    return (lo, hi, {0: (lo + hi) / 2, next(new): (hi - lo) / 2}) if lo < hi else con(lo)
def lin(cs, vs):                             # sum of c * v, exact on forms
    terms = [(c, v) for c, v in zip(cs, vs) if c]
    ends = [[v[(c < 0) ^ s] for c, v in terms] for s in (False, True)]
    lo, hi = (None if None in e else dot([c for c, _ in terms], e) for e in ends)
    if any(v[2] is None for _, v in terms):
        return lo, hi, None
    return tight(lo, hi, {k: sum((c * v[2].get(k, 0) for c, v in terms), F(0))
                          for k in {0}.union(*(v[2] for _, v in terms))})
def mul(a, b, new):
    for x, y in ((a, b), (b, a)):
        if x[0] is not None and x[0] == x[1]:
            return lin([x[0]], [y])
    if None in a or None in b:
        return None, None, None              # unbounded factor: top
    ends, p, q = [x * y for x in a[:2] for y in b[:2]], a[2], b[2]
    keys = sorted((set(p) | set(q)) - {0})
    f = {k: p[0] * q.get(k, 0) + q[0] * p.get(k, 0) for k in keys}
    sq = [p.get(k, 0) * q.get(k, 0) for k in keys]                              # e_k^2 in [0, 1]
    f[0], cross = p[0] * q[0] + sum(sq, F(0)) / 2, combinations(keys, 2)         # e_i e_j in [-1, 1]
    f[next(new)] = sum(map(abs, sq)) / F(2) + sum(
        abs(p.get(i, 0) * q.get(j, 0) + p.get(j, 0) * q.get(i, 0)) for i, j in cross)
    return tight(max(min(ends), F(0)) if a is b else min(ends), max(ends), {k: c for k, c in f.items() if c or not k})
def inv(a, new):
    lo, hi, f = a
    need((lo is not None and lo > 0) or (hi is not None and hi < 0), "denominator may vanish")
    if None in a:
        return F(0) if hi is None else 1 / hi, F(0) if lo is None else 1 / lo, None
    s = 1 / max(lo * lo, hi * hi)                                                # 1/x + s x is monotone
    u, w = sorted((1 / lo + s * lo, 1 / hi + s * hi))
    return tight(1 / hi, 1 / lo, {**{k: -s * c for k, c in f.items()}, 0: (u + w) / 2 - s * f[0], next(new): (w - u) / 2})
def edges(t): return t[1:] if t[0] in ("jump", "choice") else t[2:] if t[0] == "branch" else []

def regions(blocks):
    # DFS exit numbers decrease along forward edges in reverse postorder.
    finished, seen = {}, set()
    stack = [(next(iter(blocks)), False)]
    while stack:
        src, leaving = stack.pop()
        if leaving:
            finished[src] = len(finished)
        elif src not in seen:
            seen.add(src)
            stack.append((src, True))
            stack.extend((dst, False) for dst, _ in reversed(edges(blocks[src]["term"])))
    for src, rank in finished.items():
        for dst, _ in edges(blocks[src]["term"]):
            if finished[dst] >= rank:
                need(blocks[src]["loop"] == dst == blocks[dst]["loop"], "undeclared back edge")

def structure(p):                            # SSA, types, arity, targets, effects
    need(set(p) == {"kind", "name", "blocks", "needs", "pre"} and type(p["name"]) is str
         and type(p["blocks"]) is list and p["blocks"] and type(p["needs"]) is list
         and len(set(p["needs"])) == len(p["needs"]), "malformed program")
    blocks = {b["id"]: b for b in p["blocks"]}
    need(len(blocks) == len(p["blocks"]) and p["kind"] in ("map", "flow"), "bad program header")
    for b in blocks.values():
        need(set(b) == {"id", "loop", "term", "params", "insts"} and type(b["id"]) is str and b["id"]
             and (b["loop"] is None or b["loop"] in blocks) and type(b["term"]) is list
             and type(b["insts"]) is list and type(b["params"]) is list
             and all(type(pair) is list and len(pair) == 2 and type(pair[0]) is str and pair[0]
                     for pair in b["params"]), "bad block header")
        ty, t = dict(b["params"]), b["term"]
        need(len(ty) == len(b["params"]) and set(ty.values()) == {"R"} and b["id"] != "pre", "bad block header")
        for inst in b["insts"]:
            dst, op, *args = inst
            need(type(inst) is list and type(dst) is str and dst, "malformed instruction")
            need(NARGS.get(op) == len(args) and dst not in ty, "malformed or repeated instruction")
            need(op in ("const", "input") or all(ty.get(a) == "R" for a in args), "undefined operand")
            if op in ("const", "input"):
                numbers = list(map(literal, args))
                if op == "input":
                    need(numbers[0] <= numbers[1], "empty range")
            ty[dst] = "B" if op in ("le", "lt") else "R"
        need((t[0], len(t)) in (("jump", 2), ("branch", 4), ("ret", 2), ("trap", 1)) or t[0] == "choice", "bad terminator")
        need(t[0] != "choice" or len(t) > 1, "empty choice")
        need(all(type(e) is list and len(e) == 2 and type(e[1]) is list for e in edges(t))
             and (t[0] != "ret" or type(t[1]) is list), "bad argument list")
        need(t[0] != "branch" or ty.get(t[1]) == "B", "branch needs a boolean")
        for args, n in [(a, len(blocks[to]["params"])) for to, a in edges(t)] + [(t[-1], len(t[-1]))] * (t[0] == "ret"):
            need(len(args) == n and all(ty.get(a) == "R" for a in args), "bad edge or return")
    ops = {i[1] for b in blocks.values() for i in b["insts"]} | {b["term"][0] for b in blocks.values()}
    need(set(p["needs"]) == ({"div"} & ops) | {"nondet" for _ in ops & {"input", "choice"}}, "undeclared or unused effect")
    need(p["kind"] == "map" or (len(blocks) == 1 and t[0] == "ret" and len(t[1]) == len(ty) - len(b["insts"])), "bad flow")
    regions(blocks)
    return blocks
def run(b, xs, new):
    env = dict(zip(dict(b["params"]), xs))
    for dst, op, *a in b["insts"]:
        v = [env[x] for x in a] if op not in ("const", "input") else a
        env[dst] = (con(F(a[0])) if op == "const" else var(F(a[0]), F(a[1]), new) if op == "input" else
                    (op == "lt", *v) if op in ("le", "lt") else
                    lin(SIGNS[op], v) if op in SIGNS else mul(v[0], v[1] if op == "mul" else inv(v[1], new), new))
    return env
def assume_le(x, y, strict, vals):           # noise-symbol cuts implied by x <= y; None if impossible
    lo, _, f = lin([1, -1], [x, y])
    if f is None or lo > 0 or (strict and lo == 0):
        return vals if f is None else None   # unbounded operands: no refinement (sound, weaker)
    slack = sum(abs(c) for k, c in f.items() if k) - f[0]
    top = {k: min(F(1), slack / abs(c) - 1) for k, c in f.items() if k and c}    # sign(c) e_k <= top[k]
    return [tight(v[0], v[1], v[2] and {0: v[2][0] + sum(c * (top[k] - 1) / 2 * (1 if f[k] > 0 else -1)
                                                         for k, c in v[2].items() if k in top),
                                        **{k: c * (top.get(k, 1) + 1) / 2 for k, c in v[2].items() if k}}) for v in vals]
def slopes(b, ex, ey, new):                  # r(x) - r(y) = S (x - y); None = no slope
    names = list(dict(b["params"]))
    out = {n: [con(int(n == m)) for m in names] for n in names}
    for dst, op, *a in b["insts"]:
        s = [out.get(v) for v in a]
        z = [i for i, v in enumerate(a) if op == "mul" and ey[v][:2] == (0, 0)]  # f g - 0 g* = (f - 0) g
        out[dst] = ([con(0) for _ in names] if op == "const" else
                    s[z[0]] and [mul(c, ex[a[1 - z[0]]], new) for c in s[z[0]]] if z else
                    None if op in ("input", "le", "lt") or None in s else
                    [lin(SIGNS[op], c) for c in zip(*s)] if op in SIGNS else
                    [lin([1, 1], [mul(q, ex[a[0]], new), mul(p, ey[a[1]], new)]) for p, q in zip(*s)] if op == "mul" else
                    [mul(lin([1, -1], [p, mul(q, ey[dst], new)]), inv(ex[a[1]], new), new) for p, q in zip(*s)])
    return out
def det(m, new):
    return m[0][0] if len(m) == 1 else lin([(-1) ** j for j in range(len(m))], [
        mul(v, det([r[:j] + r[j + 1:] for r in m[1:]], new), new) for j, v in enumerate(m[0])])
def envs(b, st, face=None):                  # evaluate b on a finite cover of its state; face = (index, side)
    axes = []
    for i, ((lo, hi), k) in enumerate(zip(st["box"], st["split"])):
        lo, hi = ((lo, hi)[face[1]],) * 2 if face and face[0] == i else (lo, hi)
        k = 1 if lo is None or hi is None else k
        axes.append([(lo, hi)] if k == 1 else [(lo + (hi - lo) * j / k, lo + (hi - lo) * (j + 1) / k) for j in range(k)])
    for cell in product(*axes):
        new = count(1)
        ys = [var(lo, hi, new) for lo, hi in cell]
        yield run(b, [lin(row, ys) for row in st["Winv"]], new), new             # x = Winv y
def inside(v, box, strict=False):            # range of v within box
    return all(b is None or (a is not None and (a > b if strict else a >= b)) for a, b in (
        (v[0], box[0]), (v[1] if v[1] is None else -v[1], box[1] if box[1] is None else -box[1])))
def check_quad(c, p, b, st):                 # V(e) = e'Pe decreases along the map or flow
    n, flow, star, new = len(b["params"]), p["kind"] == "flow", c.get("at"), count(1)
    need(set(c) <= {"type", "block", "P", "at", "kappa", "gamma", "level", "Pinv"}
         and ("level" in c) == ("Pinv" in c) and ("level" not in c or star is not None)
         and ("at" not in c or type(star) is list), "bad quadratic claim")
    P, kappa, gamma = mat(c["P"], n, n), literal(c.get("kappa", 1)), literal(c.get("gamma", 0))
    need(P == [list(r) for r in zip(*P)] and all(det([[con(v) for v in r[:k]] for r in P[:k]], new)[0] > 0
                                                 for k in range(1, n + 1)), "P not positive definite")
    need(gamma >= 0 and 0 <= kappa <= 1 and (gamma > 0 or (kappa < 1 and not flow)) and not (flow and "kappa" in c), "no strict decrease claimed")
    maps = [b["term"][1]] if flow else [a for to, a in edges(b["term"]) if to == b["id"]]
    need(maps and b["term"][0] != "branch", "needs an unguarded self-loop or a flow")
    need(flow or len(maps) == len(edges(b["term"])), "quadratic map has an exit")
    if star is not None:
        star = mat([star], 1, n)[0]
        fix, mid = run(b, [con(v) for v in star], new), [dot(w, star) for w in st["W"]]
        need(all(fix[a][:2] == ((0, 0) if flow else (v, v)) for m in maps for a, v in zip(m, star)), "not an equilibrium")
        need(all(inside((v, v), bx) for v, bx in zip(mid, st["box"])), "x* outside the state")
    if "level" in c:                         # max |w (x - x*)|^2 over V <= level is level * w Pinv w'
        Pinv, level = mat(c["Pinv"], n, n), literal(c["level"])
        need(is_inverse(P, Pinv) and level > 0 and all(e is None or level * dot(w, [dot(q, w) for q in Pinv]) <= (e - m) ** 2
             for w, m, bx in zip(st["W"], mid, st["box"]) for e in bx), "sublevel set leaves the state")
    for ex, new in envs(b, st):
        sl = slopes(b, ex, ex if star is None else run(b, [con(v) for v in star], new), new)
        for S in ([sl[a] for a in m] for m in maps):
            need(None not in S, "no slope form")
            PS = [[lin(P[i], [r[j] for r in S]) for j in range(n)] for i in range(n)]
            def entry(i, j):                 # flow: -(S'P + PS) - gamma I;  map: kappa P - gamma I - S'PS
                quad = [PS[i][j], PS[j][i]] if flow else [mul(S[k][i], PS[k][j], new) for k in range(n)]
                return lin([1] + [-1] * len(quad), [con((0 if flow else kappa * P[i][j]) - gamma * (i == j))] + quad)
            M = [[entry(i, j) for j in range(n)] for i in range(n)]
            for ix in (ix for k in range(1, n + 1) for ix in combinations(range(n), k)):
                need(inside(det([[M[i][j] for j in ix] for i in ix], new), (F(0), None)), f"matrix inequality fails at minor {ix}")
def check_nagumo(c, p, b, st):               # on every face of {W x in box} the field does not point outward
    need(set(c) == {"type", "block"}, "bad nagumo claim")
    need(p["kind"] == "flow" and "nondet" not in p["needs"], "nagumo needs a deterministic flow")
    for i, s in ((i, s) for i, bx in enumerate(st["box"]) for s in (0, 1) if bx[s] is not None):
        for env, _ in envs(b, st, (i, s)):
            need(inside(lin(st["W"][i], [env[a] for a in b["term"][1]]), ((F(0), None), (None, F(0)))[s]), "field may leave a face")
def check_bound(c, p, b, st):                # range of a register, or of one of its partial derivatives
    need(c["type"] == "range" or (c["type"] == "slope" and b["term"][0] != "branch" and c["param"] in range(len(b["params"]))), "bad claim")
    need(set(c) <= {"type", "block", "reg", "lo", "hi", "strict", "param"}
         and type(c.get("strict", False)) is bool and ("param" not in c if c["type"] == "range" else type(c["param"]) is int)
         and not any(d == c["reg"] and op in ("lt", "le") for d, op, *_ in b["insts"]), "bad bound fields")
    for v, new in envs(b, st):
        r = v[c["reg"]]
        if c["type"] != "range":
            row = slopes(b, v, v, new)[c["reg"]]
            need(row is not None, "no derivative")
            r = row[c["param"]]
        need(inside(r, ends(c.get("lo", "-inf"), c.get("hi", "inf")), c.get("strict")), f"{c['type']} of {c['reg']} fails")
def state(j, n, W=True):
    need(set(j) <= ({"W", "Winv", "box", "split"} if W else {"Winv", "box"})
         and type(j["box"]) is list and all(type(axis) is list for axis in j["box"])
         and type(j.get("split", [])) is list, "bad state fields")
    st = {"W": W and mat(j["W"], n, n), "Winv": mat(j["Winv"], n, n), "split": j.get("split", [1] * n),
          "box": [ends(lo, hi) for lo, hi in j["box"]]}
    need(len(st["box"]) == n == len(st["split"]) and all(type(k) is int and k > 0 for k in st["split"]), "bad state shape")
    need(not W or is_inverse(st["W"], st["Winv"]), "W Winv != I")
    return st
def check(cert):                             # number of claims proved; raises unless every obligation holds
    need(set(cert) == {"program", "claims", "format", "states"} and type(cert["claims"]) is list, "bad certificate")
    p, blocks = cert["program"], structure(cert["program"])
    need(blocks.keys() == cert["states"].keys(), "wrong state keys")
    X = {i: None if s is None else state(s, len(blocks[i]["params"])) for i, s in cert["states"].items()}
    first = p["blocks"][0]                   # the initial set enters through a pseudo-block "pre"
    blocks["pre"] = {"params": first["params"], "insts": [], "term": ["jump", [first["id"], list(dict(first["params"]))]]}
    X["pre"] = state(p["pre"], len(first["params"]), W=False)
    for b, st in ((b, X[i]) for i, b in blocks.items() if X[i] is not None):     # None = claimed unreachable
        need(b["term"][0] != "trap", "trap reachable")
        for env, _ in envs(b, st):           # even a return with no outgoing edge must be defined
            for n, (to, args) in enumerate(edges(b["term"])):
                vals = [env[a] for a in args]
                if b["term"][0] == "branch":
                    strict, x, y = env[b["term"][1]]
                    vals = assume_le(*((y, x, not strict) if n else (x, y, strict)), vals)
                need(vals is None or (X[to] and all(inside(lin(w, vals), bx) for w, bx in zip(X[to]["W"], X[to]["box"]))),
                     f"F#(X) <= X fails at {to}")
    for c in cert["claims"]:
        need(c["block"] != "pre" and X.get(c["block"]) is not None, "bad claim block")
        {"quad": check_quad, "nagumo": check_nagumo}.get(c["type"], check_bound)(c, p, blocks[c["block"]], X[c["block"]])
    return need(cert["format"] == "blood-continuum-cert/1", "unknown format") or len(cert["claims"])
def verdict(text):
    try:
        return True, check(json.loads(text, object_pairs_hook=unique, parse_constant=lambda s: need(False, "nonfinite literal"),
                                      parse_float=lambda s: need(False, "float literal")))
    except Exception as e:                   # fail closed: anything unexpected is a rejection
        return False, f"{e}" if isinstance(e, Reject) else f"malformed certificate ({type(e).__name__})"
if __name__ == "__main__":
    results = [(verdict(Path(path).read_text(encoding="utf-8")), Path(path).name) for path in sys.argv[1:]]
    print("\n".join(f"{'ACCEPT' if ok else 'REJECT'} {name} {info}" for (ok, info), name in results))
    sys.exit(0 if results and all(ok for (ok, _), _ in results) else 1)
