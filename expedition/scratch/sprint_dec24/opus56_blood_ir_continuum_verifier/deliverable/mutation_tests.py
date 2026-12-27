"""Mutation tests: seeded faults in the checker, the solver and the IR pass must all be detected.

Run:  PYTHONDONTWRITEBYTECODE=1 python3 -I -B mutation_tests.py
Every mutant replaces one exact piece of source text (which must occur exactly once) and is run
against the same battery. A mutant counts as killed only by a wrong verdict, a violated sample or a
crash or hang inside the battery; a mutant that fails to load, or dies of a NameError, is reported as invalid
and fails the run. There is no list of excused survivors. Exit 0 = all mutants killed, none invalid.
"""
import json
import multiprocessing
import os
import random
import signal
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))
IR, DOM, CHK, SUITE = "blood_continuum_ir", "abstract_domains", "check_certificate", "verify_continuum_suite"
SLOW = ("T10", "T11")                                      # run last: only survivors get this far
CPU_LIMIT = 30                                             # seconds of CPU per mutant, including each clean baseline


class OutOfTime(BaseException):
    """Raised by the CPU timer, for mutants whose fixed-point iteration no longer terminates."""


def on_timer(signum, frame):
    raise OutOfTime

CHECKER = [
    ("duplicate JSON keys accepted", 'need(len(obj) == len(pairs), "duplicate object key")', 'pass'),
    ("nonfinite JSON tokens accepted", 'parse_constant=lambda s: need(False, "nonfinite literal")', 'parse_constant=str'),
    ("boolean rationals accepted", 'type(v) in (int, str)', 'isinstance(v, (int, str))'),
    ("loop annotations ignored", '    regions(blocks)\n', ''),
    ("empty choice accepted", 'need(t[0] != "choice" or len(t) > 1, "empty choice")', 'pass'),
    ("claim on pseudo-entry", 'c["block"] != "pre" and X.get', 'X.get'),
    ("boolean index accepted", 'else type(c["param"]) is int', 'else isinstance(c["param"], int)'),
    ("strictness flag ignored", 'type(c.get("strict", False)) is bool', 'True'),
    ("extra state ignored", 'need(blocks.keys() == cert["states"].keys(), "wrong state keys")', 'pass'),
    ("need() ignores its condition", "    if not ok:\n        raise Reject(why)", "    if not ok and why is None:\n        raise Reject(why)"),
    ("infinite endpoint accepted on the wrong side", 'need(lo != "inf" and hi != "-inf", "misplaced infinity")', "None"),
    ("matrix shape not checked", "need([len(row) for row in m] == [c] * r, \"bad matrix shape\")", "None"),
    ("inverse checked on the diagonal only", "all(dot(r, c) == (i == j) for i, r in enumerate(a)", "all(i != j or dot(r, c) == 1 for i, r in enumerate(a)"),
    ("form radius drops signs", "r = sum(abs(c) for k, c in f.items() if k)\n        lo", "r = sum(c for k, c in f.items() if k)\n        lo"),
    ("empty input range accepted", '    need(lo <= hi, "empty range")\n', ""),
    ("input modelled by half its radius", "next(new): (hi - lo) / 2}) if lo < hi", "next(new): (hi - lo) / 4}) if lo < hi"),
    ("linear image ignores the sign of c", "ends = [[v[(c < 0) ^ s] for", "ends = [[v[s] for"),
    ("subtraction treated as addition", '"sub": [1, -1]}', '"sub": [1, 1]}'),
    ("negation treated as identity", '"neg": [-1]', '"neg": [1]'),
    ("product drops one linear term", "p[0] * q.get(k, 0) + q[0] * p.get(k, 0)", "p[0] * q.get(k, 0)"),
    ("square terms contribute no radius", "f[next(new)] = sum(map(abs, sq)) / F(2) + sum(", "f[next(new)] = F(0) + sum("),
    ("square terms contribute no centre", "p[0] * q[0] + sum(sq, F(0)) / 2, comb", "p[0] * q[0], comb"),
    ("cross terms omitted", "abs(p.get(i, 0) * q.get(j, 0) + p.get(j, 0) * q.get(i, 0)) for i, j in cross)", "F(0) for i, j in cross)"),
    ("every product treated as a square", "if a is b else min(ends)", "if True else min(ends)"),
    ("product range uses one corner less", "for x in a[:2] for y in b[:2]]", "for x in a[:2] for y in b[:2]][:3]"),
    ("denominator may touch 0 from above", "(lo is not None and lo > 0)", "(lo is not None and lo >= 0)"),
    ("denominator sign not checked", '    need((lo is not None and lo > 0) or (hi is not None and hi < 0), "denominator may vanish")\n', ""),
    ("reciprocal has no linearisation error", "next(new): (w - u) / 2}", "next(new): F(0)}"),
    ("reciprocal remainder not monotone", "s = 1 / max(lo * lo, hi * hi)", "s = 1 / abs(lo * hi)"),
    ("block kinds and ids not checked", 'need(len(blocks) == len(p["blocks"]) and p["kind"] in ("map", "flow"), "bad program header")', "None"),
    ("block header not checked", ' and set(ty.values()) == {"R"} and b["id"] != "pre", "bad block header")', ', "bad block header")'),
    ("reserved block name accepted", ' and b["id"] != "pre", "bad block header")', ', "bad block header")'),
    ("registers may be assigned twice", "== len(args) and dst not in ty,", "== len(args),"),
    ("instruction arity not checked", "need(NARGS.get(op) == len(args) and dst", "need(dst"),
    ("operands not checked", 'need(op in ("const", "input") or all(ty.get(a) == "R" for a in args), "undefined operand")', "None"),
    ("terminator shape not checked", ' or t[0] == "choice", "bad terminator")', ' or True, "bad terminator")'),
    ("branch condition type not checked", 'need(t[0] != "branch" or ty.get(t[1]) == "B", "branch needs a boolean")', "None"),
    ("edge arguments not checked", 'need(len(args) == n and all(ty.get(a) == "R" for a in args), "bad edge or return")', "None"),
    ("edge arity not checked", "need(len(args) == n and all(", "need(all("),
    ("effects not checked", 'need(set(p["needs"]) == ({"div"} & ops) | {"nondet" for _ in ops & {"input", "choice"}}, "undeclared or unused effect")', "None"),
    ("division effect not tracked", '({"div"} & ops) |', "set() |"),
    ("nondeterministic choice not tracked", 'ops & {"input", "choice"}}', 'ops & {"input"}}'),
    ("nondeterministic input not tracked", 'ops & {"input", "choice"}}', 'ops & {"choice"}}'),
    ("flow shape not checked", 'need(p["kind"] == "map" or (len(blocks) == 1 and t[0] == "ret" and len(t[1]) == len(ty) - len(b["insts"])), "bad flow")', "None"),
    ("strict and weak comparisons confused", '(op == "lt", *v)', '(op == "le", *v)'),
    ("guard cut has the wrong sign", "* (1 if f[k] > 0 else -1)", "* (-1 if f[k] > 0 else 1)"),
    ("guard cut too deep", "slack / abs(c) - 1)", "slack / abs(c) - 2)"),
    ("guard recentring dropped", "{0: v[2][0] + sum(c * (top[k] - 1) / 2", "{0: v[2][0] + sum(0 * (top[k] - 1) / 2"),
    ("weak guard at equality called infeasible", "if f is None or lo > 0 or (strict and lo == 0):", "if f is None or lo > 0 or lo == 0:"),
    ("product rule drops a term", "lin([1, 1], [mul(q, ex[a[0]], new)", "lin([0, 1], [mul(q, ex[a[0]], new)"),
    ("product rule uses the same point twice", "mul(p, ey[a[1]], new)]) for p, q", "mul(p, ex[a[1]], new)]) for p, q"),
    ("quotient rule has the wrong sign", "mul(lin([1, -1], [p, mul(q, ey[dst], new)])", "mul(lin([1, 1], [p, mul(q, ey[dst], new)])"),
    ("quotient rule uses the wrong point", "mul(q, ey[dst], new)]), inv(ex[a[1]]", "mul(q, ex[dst], new)]), inv(ex[a[1]]"),
    ("inputs have slope 0", 'if op == "const" else\n                    s[z[0]]', 'if op in ("const", "input") else\n                    s[z[0]]'),
    ("zero factor rule applied to any factor", 'if op == "mul" and ey[v][:2] == (0, 0)]', 'if op == "mul"]'),
    ("determinant without alternating signs", "lin([(-1) ** j for j in range(len(m))]", "lin([1 for j in range(len(m))]"),
    ("last cell of the cover skipped", "* (j + 1) / k) for j in range(k)])", "* (j + 1) / k) for j in range(max(1, k - 1))])"),
    ("cells do not reach their right end", "lo + (hi - lo) * (j + 1) / k)", "lo + (hi - lo) * (2 * j + 1) / (2 * k))"),
    ("cell values not mapped through Winv", '[lin(row, ys) for row in st["Winv"]]', "ys"),
    ("strict bounds treated as weak", "(a > b if strict else a >= b)", "(a >= b)"),
    ("unbounded value fits a finite bound", "b is None or (a is not None and (", "b is None or a is None or (("),
    ("upper bounds not checked", "(v[1] if v[1] is None else -v[1], box[1] if box[1] is None else -box[1])", "(v[0], None)"),
    ("lower bounds not checked", "(v[0], box[0]),", "(v[0], None),"),
    ("P may be asymmetric", "need(P == [list(r) for r in zip(*P)] and all(", "need(all("),
    ("P may be semidefinite", "new)[0] > 0\n", "new)[0] >= 0\n"),
    ("only the diagonal corner of P checked", "for k in range(1, n + 1)), \"P not", "for k in range(1, 2)), \"P not"),
    ("negative gamma accepted", "need(gamma >= 0 and 0 <= kappa", "need(0 <= kappa"),
    ("kappa above 1 accepted", "0 <= kappa <= 1 and", "0 <= kappa and"),
    ("negative kappa accepted", "0 <= kappa <= 1 and", "kappa <= 1 and"),
    ("vacuous decrease accepted for maps", "(gamma > 0 or (kappa < 1 and not flow))", "(gamma > 0 or not flow)"),
    ("vacuous decrease accepted for flows", "(kappa < 1 and not flow))", "(kappa <= 1 and flow) or (kappa < 1 and not flow))"),
    ("kappa on a flow silently ignored", ' and not (flow and "kappa" in c)', ""),
    ("quadratic claim allowed on branches", 'need(maps and b["term"][0] != "branch", ', "need(maps, "),
    ("quadratic claim allowed without a self-loop", 'need(maps and b["term"][0] != "branch", ', 'need(b["term"][0] != "branch", '),
    ("equilibrium not checked", 'need(all(fix[a][:2] == ((0, 0) if flow else (v, v)) for m in maps for a, v in zip(m, star)), "not an equilibrium")', "None"),
    ("equilibrium may lie outside the state", 'need(all(inside((v, v), bx) for v, bx in zip(mid, st["box"])), "x* outside the state")', "None"),
    ("Pinv not checked", "need(is_inverse(P, Pinv) and level > 0", "need(level > 0"),
    ("empty sublevel set accepted", "is_inverse(P, Pinv) and level > 0 and", "is_inverse(P, Pinv) and"),
    ("sublevel set measured too short", "<= (e - m) ** 2", "<= 4 * (e - m) ** 2"),
    ("registers without slope ignored", 'need(None not in S, "no slope form")', "None"),
    ("matrix inequality uses P'P", "[[lin(P[i], [r[j] for r in S]) for j", "[[lin(P[i], P[j]) for j"),
    ("flow derivative counted once", "[PS[i][j], PS[j][i]] if flow", "[PS[i][j]] if flow"),
    ("dissipation term has the wrong sign", "kappa * P[i][j]) - gamma * (i == j)", "kappa * P[i][j]) + gamma * (i == j)"),
    ("only 1x1 minors checked", "for k in range(1, n + 1) for ix in comb", "for k in range(1, 2) for ix in comb"),
    ("minors may be negative", '(F(0), None)), f"matrix inequality', '(F(-9), None)), f"matrix inequality'),
    ("trapping faces allowed for maps", 'need(p["kind"] == "flow" and "nondet"', 'need("nondet"'),
    ("trapping faces allowed with inputs", ' and "nondet" not in p["needs"], "nagumo', ', "nagumo'),
    ("only lower faces checked", "for s in (0, 1) if bx[s] is not None", "for s in (0,) if bx[s] is not None"),
    ("faces require an outward field", "((F(0), None), (None, F(0)))[s]", "((None, F(0)), (F(0), None))[s]"),
    ("unknown claims treated as bounds", 'need(c["type"] == "range" or (c["type"] == "slope" and', 'need(c["type"] != "slope" or (True and'),
    ("parameter index not checked", ' and c["param"] in range(len(b["params"]))), "bad claim")', '), "bad claim")'),
    ("slopes allowed on branches", '(c["type"] == "slope" and b["term"][0] != "branch" and', '(c["type"] == "slope" and'),
    ("claimed bounds not checked", 'need(inside(r, ends(c.get("lo", "-inf"), c.get("hi", "inf")), c.get("strict")), f"', 'need(ends(c.get("lo", "-inf"), c.get("hi", "inf")), f"'),
    ("cell count not checked", ' and all(type(k) is int and k > 0 for k in st["split"]), "bad state shape")', ', "bad state shape")'),
    ("state dimension not checked", 'need(len(st["box"]) == n == len(st["split"]) and', "need("),
    ("basis inverse not checked", 'need(not W or is_inverse(st["W"], st["Winv"]), "W Winv != I")', "None"),
    ("initial set not checked", 'X["pre"] = state(p["pre"], len(first["params"]), W=False)', 'X["pre"] = None'),
    ("traps not checked", 'need(b["term"][0] != "trap", "trap reachable")', "None"),
    ("else arm assumes the then guard", "((y, x, not strict) if n else (x, y, strict))", "((x, y, strict) if n else (x, y, strict))"),
    ("else arm has the wrong strictness", "((y, x, not strict) if n", "((y, x, True) if n"),
    ("dead successor accepted", "vals is None or (X[to] and all(", "vals is None or X[to] is None or (all("),
    ("post-fixed point not checked", 'need(vals is None or (X[to] and all(inside(lin(w, vals), bx) for w, bx in zip(X[to]["W"], X[to]["box"]))),\n                     f"F#(X) <= X fails at {to}")', "pass"),
    ("format tag not checked", 'need(cert["format"] == "blood-continuum-cert/1", "unknown format") or ', ""),
    ("float literals accepted", 'parse_float=lambda s: need(False, "float literal")', "parse_float=float"),
    ("unexpected errors count as acceptance", "return False, f\"{e}\" if", "return not isinstance(e, Reject), f\"{e}\" if"),
]

SOLVER = [
    ("empty split accepted", 'type(k) is not int or k < 1', 'type(k) is not int or k < 0'),
    ("boolean split accepted", 'type(k) is not int or k < 1', 'not isinstance(k, int) or k < 1'),
    ("slope index wraps", 'c["param"] not in range(len(block.params))', 'c["param"] >= len(block.params)'),
    ("kappa ignored on flow", ' or (flow and "kappa" in c)', ''),
    ("integer span uses binary division", 'lo = -INF if lo == -INF else rational(lo)\n            hi = INF if hi == INF else rational(hi)', 'pass'),
    ("interval product uses two corners", "c = [e_mul(p, q) for p in a for q in b]", "c = [e_mul(p, q) for p, q in zip(a, b)]"),
    ("interval square may be negative-free wrongly", "return (max(lo, 0), hi) if a[0] < 0 < a[1]", "return (max(lo, 1), hi) if a[0] < 0 < a[1]"),
    ("denominator containing 0 accepted", "    if a[0] <= 0 <= a[1]:\n", "    if a[0] < 0 < a[1] and False:\n"),
    ("denominator ending at 0 accepted", "    if a[0] <= 0 <= a[1]:\n", "    if a[0] < 0 < a[1]:\n"),
    ("join keeps the old upper end", "def iv_join(a, b): return (min(a[0], b[0]), max(a[1], b[1]))", "def iv_join(a, b): return (min(a[0], b[0]), a[1])"),
    ("inclusion ignores the upper end", "return b[0] <= a[0] and a[1] <= b[1]", "return b[0] <= a[0]"),
    ("lower end rounded inward", "lo = Q((lo.numerator * m) // lo.denominator, m)", "lo = Q((lo.numerator * m) // lo.denominator + 1, m)"),
    ("upper end rounded inward", "hi = Q(-((-hi.numerator * m) // hi.denominator), m)", "hi = Q((hi.numerator * m) // hi.denominator, m)"),
    ("form radius drops signs", "r = sum(abs(v) for v in af[1].values())", "r = sum(v for v in af[1].values())"),
    ("negation keeps the form", "{k: -v for k, v in a[1][1].items()})", "{k: v for k, v in a[1][1].items()})"),
    ("square term of a product dropped", "rad = (up - dn) / 2", "rad = (up - dn) * 0"),
    ("cross terms of a product dropped", "            if s and t:\n", "            if s and t and False:\n"),
    ("product centre shifted", "af = (a0 * b0 + (up + dn) / 2,", "af = (a0 * b0 + (up - dn),"),
    ("reciprocal error symbol dropped", "            if g[0] != g[1]:\n", "            if g[0] != g[1] and False:\n"),
    ("reciprocal remainder not monotone", "p = -1 / max(lo * lo, hi * hi)", "p = -1 / abs(lo * hi)"),
    ("noise symbols reused", "        self.syms += 1\n", "        self.syms = 1\n"),
    ("infeasible strict guard kept", "(strict and d[0][0] >= 0)", "(strict and d[0][0] > 0)"),
    ("weak guard at equality called infeasible", "if d[0][0] > 0 or (strict and d[0][0] >= 0):", "if d[0][0] >= 0:"),
    ("guard cut on the wrong side", "(-1, min(1, -low / c - 1)) if c > 0", "(max(-1, low / c + 1), 1) if c > 0"),
    ("guard refines the wrong operand", "iv = (iv[0], min(iv[1], b[0][1]))", "iv = (max(iv[0], b[0][0]), iv[1])"),
    ("inputs have slope 0", 'out[dst] = zero if op == "const" else None', "out[dst] = zero"),
    ("product rule uses the same point twice", "zip(scale(ex[a], sb), scale(ey[b], sa))", "zip(scale(ex[a], sb), scale(ex[b], sa))"),
    ("quotient rule uses the wrong point", "num = dom.inv(ex[b]), scale(ey[dst], sb)", "num = dom.inv(ex[b]), scale(ex[dst], sb)"),
    ("quotient rule not divided by g", "out[dst] = scale(r, [dom.sub(p, q) for p, q in zip(sa, num)])", "out[dst] = [dom.sub(p, q) for p, q in zip(sa, num)]"),
    ("reachable trap ignored", '        if block.term[0] == "trap":\n            raise', '        if block.term[0] == "trap" and False:\n            raise'),
    ("else arm assumes the then guard", "else dom.assume_le(b, a, not strict, vals))", "else dom.assume_le(a, b, strict, vals))"),
    ("widening jumps to nowhere", "if t >= nh], default=INF)", "if t >= nh], default=oh)"),
    ("narrowing never applied", "        for _ in range(self.cfg.narrow):\n", "        for _ in range(0):\n"),
    ("narrowing kept without re-check", "        except ProofInvalid:\n            self.state = keep\n            return False\n", "        except ProofInvalid:\n            return False\n"),
    ("non-inductive states accepted", "                raise ProofInvalid(f\"not a post-fixed point at {b}\")", "                pass"),
    ("strict claims treated as weak", 'if claim.get("strict") else lo <= iv[0]', 'if False else lo <= iv[0]'),
    ("claimed bounds not checked", "        if not ok:\n            raise ProofInvalid(f\"{claim['type']}", "        if ok is None:\n            raise ProofInvalid(f\"{claim['type']}"),
    ("indefinite P accepted", "[0][0] <= 0 for k in range(1, n + 1)):", "[0][0] <= 0 for k in range(1, 1)):"),
    ("vacuous decrease accepted", "(gamma == 0 and (flow or kappa == 1)):", "(gamma == 0 and flow):"),
    ("wrong equilibrium accepted", "if [fix[a][0] for a in args] != [(v, v) for v in want]:", "if False:"),
    ("matrix inequality not checked", "                        if m[0] < 0:\n", "                        if m[0] < -99:\n"),
    ("only 1x1 minors checked", "for size in range(1, n + 1):", "for size in range(1, 2):"),
    ("flow derivative counted once", "quad = dom.add(PS[i][j], PS[j][i])", "quad = PS[i][j]"),
    ("faces accept an outward field", "if (v[1] > 0) if side else (v[0] < 0):", "if False:"),
    ("sublevel set measured too long", "reach > m * m for m in", "4 * reach > m * m for m in"),
    ("determinant without alternating signs", "dom.sub(out, term) if j % 2 else", "dom.add(out, term) if j % 2 else"),
]

STRUCTURE = [
    ("float literals silently converted", 'type(v) not in (str, int, Q)', 'type(v) not in (str, int, float, Q)'),
    ("reversed precondition accepted", 'rational(a) > rational(b)', 'False'),
    ("empty input accepted", 'if literals[0] > literals[-1]:', 'if False:'),
    ("cross-block operands allowed", 'if v.blk is not self:', 'if False:'),
    ("SSA not checked", "            if dst in types:\n", "            if False:\n"),
    ("operands not checked", 'if op not in ("const", "input") and any(types.get(a) != "R" for a in args):', "if False:"),
    ("effects not checked", "    if used != set(prog.needs):\n", "    if False:\n"),
    ("division carries no effect", 'EFFECT = {"div": "div", "input": "nondet"}', 'EFFECT = {"input": "nondet"}'),
    ("back edges need no loop region", "if not (prog.by_id[t].loop == t and b.loop == t):", "if False:"),
    ("operands swapped when emitting", "(b.name, a.name) if swap else (a.name, b.name)", "(a.name, b.name)"),
    ("else arm follows the then edge", "edges[0 if env[block.term[1]] else 1]", "edges[0]"),
    ("wrong matrix inverse", "a[r] = [x - a[r][c] * y for", "a[r] = [x + a[r][c] * y for"),
]


def load(source):
    """Load the four modules afresh from source text; `source` maps module name to text."""
    for name in (IR, DOM, CHK, SUITE):
        mod = types.ModuleType(name)
        mod.__file__ = os.path.join(HERE, name + ".py")
        sys.modules[name] = mod
        exec(compile(source[name], name + ".py", "exec"), mod.__dict__)
    return sys.modules[SUITE], sys.modules[CHK]


def battery(suite, chk, data, solver):
    """The first check with an unexpected outcome, or None. `data` was produced by the unmutated code."""
    def accepted(tid):
        got, info = chk.verdict(data["true"][tid])
        return None if got and info == data["claims"][tid] else f"{tid} rejected: {info}"
    for tid in (t for t in data["true"] if t not in SLOW and not solver):
        if accepted(tid):
            return accepted(tid)
    if not solver:
        for label, text, why in data["bad"]:
            got, info = chk.verdict(text)
            if got or (why and why not in str(info)):
                return f"{label}: {'accepted' if got else 'other reason: ' + str(info)}"
    try:
        suite.sample_soundness(random.Random(7), 40)
    except suite.ProofInvalid as e:
        return str(e)
    if not solver:
        return next((accepted(t) for t in SLOW if t in data["true"] and accepted(t)), None)
    for label, held in suite.transfer_guards():
        if not held:
            return f"transfer: {label} fails"
    for sid, prog, claims, text in suite.structural_controls():
        if suite.analyze(prog, claims)[0]:
            return f"{sid} accepted ({text})"
    for label, held in suite.solver_guards():
        if not held:
            return f"safety net: {label} fails"
    for fid, prog, claims, cfg, text, witness in suite.controls():
        if not suite.refute(prog, claims, witness):
            return f"{fid} witness no longer refutes"
        for domain in ("affine", "interval"):
            if suite.analyze(prog, claims, cfg, domain)[0]:
                return f"{fid} accepted ({text})"
    for tid, prog, claims, cfg, _ in sorted(suite.theorems(), key=lambda r: r[0] in SLOW):
        for domain in ("affine", "interval"):
            ok, why, cert, _ = suite.analyze(prog, claims, cfg, domain)
            if ok != data["verdict"][tid + domain]:
                return f"{tid} {domain}: {'accepted' if ok else why}"
            if domain == "affine" and json.loads(data["true"][tid]) != json.loads(json.dumps(cert)):
                return f"{tid} certificate differs"
    return None


def reference(source):
    """Expected outcomes and adversarial certificates, all from the unmutated modules."""
    suite, _ = load(source)
    data = {"true": {}, "claims": {}, "bad": [], "verdict": {}}
    certs = {}
    for tid, prog, claims, cfg, _ in suite.theorems():
        for domain in ("affine", "interval"):
            ok, _, cert, _ = suite.analyze(prog, claims, cfg, domain)
            data["verdict"][tid + domain] = ok
            if domain == "affine":
                certs[tid], data["true"][tid], data["claims"][tid] = cert, json.dumps(cert), len(claims)
    data["bad"] = [(label, json.dumps(c), why) for label, c, why in suite.probes(certs)]
    data["bad"] += suite.raw_probes(certs)
    data["bad"] += [(f"{r[0]} forgery", json.dumps(c), "") for r in suite.controls() for c in suite.forge(*r[1:4])]
    data["bad"] += [(f"{r[0]} forgery", json.dumps(c), "") for r in suite.structural_controls() for c in suite.forge(r[1], r[2], None)]
    data["bad"] += [(f"{t} {label}", json.dumps(c), "") for t in certs if t not in SLOW for label, c in suite.tampered(certs[t])]
    return data


def run(job):
    module, old, new = job
    source = dict(SOURCE)
    if old is not None:
        if source[module].count(old) != 1 or old == new:
            return "INVALID: pattern must occur exactly once and change"
        source[module] = source[module].replace(old, new)
    try:
        suite, chk = load(source)
    except Exception as e:                                 # a mutant must at least load
        return f"INVALID: does not load ({type(e).__name__})"
    signal.signal(signal.SIGPROF, on_timer)
    signal.setitimer(signal.ITIMER_PROF, CPU_LIMIT)
    try:
        why = battery(suite, chk, DATA, module != CHK)
    except OutOfTime:
        why = "does not terminate within the CPU limit"
    except Exception as e:
        why = f"crash in the battery ({type(e).__name__})"
    finally:
        signal.setitimer(signal.ITIMER_PROF, 0)
    return f"INVALID: {why}" if why and "NameError" in why else why


def main():
    global SOURCE, DATA
    SOURCE = {}
    for name in (IR, DOM, CHK, SUITE):
        with open(os.path.join(HERE, name + ".py"), encoding="utf-8") as fh:
            SOURCE[name] = fh.read()
    DATA = reference(SOURCE)
    jobs = [("baseline", CHK, None, None), ("baseline", DOM, None, None)]
    jobs += [(label, module, old, new) for module, table in ((CHK, CHECKER), (DOM, SOLVER), (IR, STRUCTURE)) for label, old, new in table]
    workers = max(1, min(4, (os.cpu_count() or 2) // 2))
    with multiprocessing.get_context("fork").Pool(workers) as pool:
        results = pool.map(run, [j[1:] for j in jobs], chunksize=1)
    tally, failed = {}, []
    for (label, module, _, _), why in zip(jobs, results):
        if label == "baseline":
            print(f"baseline {module}: {'clean' if why is None else why}")
            if why is not None:
                failed.append(f"baseline {module}")
            continue
        n = tally.setdefault(module, [0, 0])
        n[1] += 1
        good = why is not None and not why.startswith("INVALID")
        n[0] += good
        if not good:
            failed.append(label)
        print(f"{'killed' if good else 'ALIVE' if why is None else why:7} {module}: {label}{' | ' + why if good else ''}")
    for module, (killed, total) in tally.items():
        print(f"{module}: killed {killed}/{total}")
    print(f"mutants killed: {sum(n[0] for n in tally.values())}/{sum(n[1] for n in tally.values())}, excused: 0")
    print("RESULT", "PASS" if not failed else f"FAIL {failed}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
