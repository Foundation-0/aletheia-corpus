"""CPU verification. Exhaustive basis checks plus a second, eager ledger on real streams."""
import argparse
import ast
import collections
import itertools
import os
import sys
import tempfile
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import symcancel74 as M

need = M.need


def rejects(fn, tag):
    try:
        fn()
    except ValueError:
        return
    raise ValueError(tag)


def algebra(m):
    # Both reductions are Q-linear. A full input basis pins every coefficient.
    for i, j in itertools.product(range(3), repeat=2):
        rows = [[Q((r, k) == (i, j)) for k in range(3)] for r in range(3)]
        expect = tuple(Q(2 if (c + i) % 3 == j else -1, 9) for c in range(3))
        need(m.cyclic(rows) == expect, "C3 matrix")
    for i, j in itertools.product(range(4), range(2)):
        rows = [[Q((r, k) == (i, j)) for k in range(2)] for r in range(4)]
        expected = (1, -1, -1, 1)[i] * (1 if j == 0 else -1)
        need(m.antisym(rows) == Q(expected, 4), "K4 matrix")
        need(m.antisym(rows[2:] + rows[:2]) == -m.antisym(rows), "swap antisymmetry")
    c3_residuals, k4_residuals = [], []
    for j in range(3):
        v = tuple(Q(i == j) for i in range(3))
        c3_residuals.append(m.cyclic([v] * 3))
        need(m.cyclic([v], fixed=True) == tuple(x - Q(1, 3) for x in v), "fixed mapping")
    for j in range(4):
        bias = [Q(i == j) for i in range(4)]
        rows = [[bias[k ^ swap] + bias[k+2] for k in range(2)]
                for swap in (0, 1, 0, 1)]
        k4_residuals.append(m.antisym(rows))
    need(c3_residuals == [(0, 0, 0)] * 3 and k4_residuals == [0] * 4, "bias coefficients")
    for z in range(-20, 21):
        signal = [Q(z + 7, 13), Q(2*z - 11, 5), Q(-z, 17)]
        letters = [Q(13**23 * z, 37), Q(z - 4, 7), Q(3*z + 2, 101)]
        pos = [Q(z + 4, 3), Q(7 - z, 19)]
        rows = [[signal[(k-r) % 3] + letters[k] + Q(z-r, 23)
                 for k in range(3)] for r in range(3)]
        out = m.cyclic(rows)
        need(all(type(v) is Q for v in out) and out == tuple(v - sum(signal)/3 for v in signal),
             "rational C3 signal")
        rows = [[signal[k ^ swap ^ order] + pos[k ^ swap] + letters[k] + Q(order + swap, 11)
                 for k in range(2)] for order in range(2) for swap in range(2)]
        need(type(m.antisym(rows)) is Q and m.antisym(rows) == signal[0] - signal[1], "K4 signal")
    for i, action in enumerate(("BINDING_WRITE", "BINDING_RETRACT", "NONBINDING")):
        need(m.classify([int(k == i) for k in range(3)]) == action, "argmax")
    need(m.classify([1, 1, 1]) == m.WRITE and m.classify([0, 1, 1]) == m.RETRACT, "tie order")
    rejects(lambda: m.cyclic([[1, 2, 3]]), "missing rotations")
    rejects(lambda: m.antisym([[0, 0]] * 3), "missing pair")
    rejects(lambda: m.cyclic([[1, 2]] * 3), "missing letter")
    rejects(lambda: m.antisym([["NaN", 0]] * 4), "nonfinite score")
    return dict(C3_matrix_entries=27, K4_matrix_entries=8, C3_bias_columns=[list(map(str, v))
                for v in c3_residuals], K4_bias_columns=list(map(str, k4_residuals)),
                rational_signal_trials=41, residual="0", field="Q")


def synthetic(m):
    W, R, N = m.ACTIONS
    E = m.Edge
    a = E("Alpha", 0, "Beta", 3, "Alpha named Beta.", "Context one")
    b = E("Alpha", 0, "Gamma", 5, "Alpha named Gamma.", "Context two")
    c = E("Alpha", 0, "Beta", 7, "Cancel Beta.", "Context three")
    d = E("Alpha", 0, "Delta", 9, "Reported Delta.", "Context four")
    u = E("Beta", 1, "East", 4, "Beta named East.", "")
    v = E("Gamma", 1, "West", 6, "Gamma named West.", "")
    w = E("West", 2, "South", 8, "West named South.", "")
    z = E("Wrong", 1, "North", 10, "Wrong named North.", "")
    g = m.Graph([a, u, b, v, c, w, d, z])
    actions = {a: W, b: W, c: R, d: N, u: W, v: W, w: W, z: W}
    q = ("Alpha", (0, 1, 2))
    need(g.find("Alpha", 0, 5) == (a, b) and g.find("Alpha", 1) == (), "key or stop")
    need(g.x["Alpha"] == (a, b, c, d) and g.y["Beta"] == (a, c), "index alignment")
    need(m.candidates(g, q) == (a, u, b, v, c, w, d), "nested reachability")
    need(m.candidates(g, q, 5) == (a, u, b), "prefix candidates")
    need(m.resolve(g, ("Alpha", (0, 1)), actions, 4) == "East", "composition")
    need(m.resolve(g, ("Alpha", (0, 1)), actions, 6) == "West", "chain overwrite")
    need(m.resolve(g, q, actions) == "NONE", "revoked chain")
    need(m.resolve(g, q, actions, 6) == "NONE", "future hop")
    need(m.resolve(g, ("Alpha", ()), actions) == "NONE", "empty query")
    need(m.resolve(g, ("", (0,)), actions) == "NONE", "invalid subject")
    need(m.resolve(g, ("Alpha", (0,)), actions, 2) == "NONE", "future first edge")
    need(m.resolve(g, ("Alpha", (0,)), actions, 3) == "Beta", "exact boundary")
    need(m.resolve(g, q, actions | {c: N}) == "South", "three hops")
    need(m.replay([c, b, a], actions, targeted=True) == "Gamma", "non-targeted holder")
    need(m.replay([a, c], actions, targeted=True) == "NONE", "targeted revoke")
    need(m.replay([d, a], actions) == "Beta", "ignore after write")
    need(m.replay([c, b, a, d], actions) == "NONE", "chronological retract")
    need(m.replay([c, a, b], actions | {b: R, c: W}) == "Beta", "rewrite after cancel")
    rejects(lambda: m.replay([a, u], actions), "mixed keys accepted")
    rejects(lambda: m.replay([a], {a: "unknown"}), "invalid action accepted")
    rejects(lambda: m.Graph([b, a]), "out of order append")
    rejects(lambda: m.Graph([a._replace(t=0)]), "bad offset")
    rejects(lambda: m.candidates(m.Graph([a._replace(t=i+1) for i in range(25)]), q), "overflow")
    need([m.annotated(i) for i in range(4)] == [W, R, N, N], "gold decoding")
    rejects(lambda: m.annotated(-1), "invalid gold")
    for values in itertools.product((W, R, N), repeat=4):
        effects = dict(zip((a, b, c, d), values, strict=True))
        for k in range(5):
            seq = (a, b, c, d)[:k]
            last = next((e for e in reversed(seq) if effects[e] != N), None)
            expected = last.y if last is not None and effects[last] == W else "NONE"
            need(m.replay(reversed(seq), effects) == expected, "exhaustive state replay")
    alt = b._replace(t=a.t)
    tied = {a: W, alt: W}
    need(m.replay([alt, a], tied) == "Beta" and m.replay([a, alt], tied, lambda *_: -1)
         == "Gamma", "hybrid tie")
    need(m.choose(b, a, 0) == m.choose(a, b, 0) == a and m.choose(b, a, 1) == b
         and m.choose(a, b, -1) == b, "pair signs")
    entries = [a.prev, a.text, b.text, "noise"]
    lens = dict(zip(entries, [2, 5, 7, 9], strict=True))
    ops = {s: ("", [], "", 0) for s in entries}
    ops.update({e.text: (e.x, [e.r], e.y, 0) for e in [a, b]})
    small = m.ingest(entries, lens, ops)
    aa, bb = small.edges
    need(aa == a._replace(t=7) and bb == b._replace(t=14, prev=a.text), "offset or provenance")
    need(m.ingest(entries[:2], lens, ops).edges == (aa,), "ingest prefix")
    need(small.prior_proposals == {14} and m.evidence(small, aa)["prev"] == a.prev
         and m.evidence(small, bb)["prev"] == "-", "isolation")
    need(m.evidence(g, u)["prev"] == "-", "empty context")
    rejects(lambda: m.ingest(entries, lens, ops | {b.text: ("Alpha", [], "Beta", 0)}),
            "malformed operand")
    shuffled = m.scramble(small)
    need(shuffled.edges[0].x != "Alpha" and shuffled.edges[0].y != "Beta" and
         shuffled.edges[1].prev == shuffled.edges[0].text and shuffled.prior_proposals == {14}
         and shuffled.edges[0].text == f"{shuffled.edges[0].x} named {shuffled.edges[0].y}.",
         "scramble endpoints or provenance")
    lone = m.scramble(m.Graph([a, u]))
    need(m.resolve(lone, ("Alpha", (0, 1)), dict.fromkeys(lone.edges, W)) == "NONE", "scrambled hit")
    need(m.candidates(m.Graph([a, a._replace(x="Beta", y="Alpha", t=4)]),
                      ("Alpha", (0, 0, 0))) == (a, a._replace(x="Beta", y="Alpha", t=4)), "cycle")
    check_prompts(m, a, b)
    return dict(exhaustive_prefixes=405, masks=True, null_rejected=True, tie_exercised=True)


def check_prompts(m, a, b):
    g = m.Graph([a, b])
    iso = list(m.iso_prompts(g, a))
    need(len(iso) == 3 and list(m.iso_prompts(g, a, True)) == iso[:1], "fixed prompt")
    for r, p in enumerate(iso):
        need(a.prev in p and a.text in p and b.text not in p and b.prev not in p, "cross edge")
        for i, label in enumerate("ABC"):
            option = m.PROMPTS["options"][(i-r) % 3]
            need(f"{label}. {option}" in p, "letter mapping")
    rows = list(m.pair_prompts(g, a, b))
    need(len(set(rows)) == 4 and list(m.pair_prompts(g, b, a)) == rows[2:] + rows[:2], "pair orbit")
    for i, p in enumerate(rows):
        e, f = (a, b) if i < 2 else (b, a)
        need(p.index(e.prev) < p.index(e.text) < p.index(f.prev) < p.index(f.text) and
             "AB"[i % 2] + ". Context: " + e.prev in p and "BA"[i % 2] + ". Context: " + f.prev in p,
             "pair mapping")
    rejects(lambda: list(m.pair_prompts(g, a, b._replace(r=2))), "invalid pair")
    rejects(lambda: list(m.pair_prompts(g, a, a)), "self pair")

def integrity(m):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        manifest, file = root / "SHA256SUMS.txt", root / "demo"
        file.write_text("ok")
        line = m.sha(file) + "  demo\n"
        manifest.write_text(line)
        digest = m.sha(manifest)
        m.check_manifest(root, digest, 1)
        rejects(lambda: m.check_manifest(root, "0"*64, 1), "false manifest")
        rejects(lambda: m.check_manifest(root, digest, 2), "wrong file count")
        file.write_text("different")
        rejects(lambda: m.check_manifest(root, digest, 1), "corrupt tape")
        file.write_text("ok")
        manifest.write_text(line * 2)
        rejects(lambda: m.check_manifest(root, m.sha(manifest), 1), "duplicate manifest")
        # The actual escape test uses an existing fixture outside the temporary root.
        manifest.write_text(m.sha(Path(__file__)) + "  " + str(Path(__file__).resolve()) + "\n")
        rejects(lambda: m.check_manifest(root, m.sha(manifest), 1), "external file")
    return dict(rejections=5)


def oracle_compete(g,q,actions):
    # Simulate perfect precedence and action observations, without using the target.
    decisions = {}
    for group in M.buckets(M.candidates(g,q)).values():
        def priority(e):
            return (actions[e] != M.IGNORE, e.t)
        games = [(a,b,Q(1 if priority(a)>priority(b) else -1))
                 for a,b in itertools.combinations(group,2)]
        winner, _ = M.tournament(group,games)
        for e in group:
            label = M.ACTIONS.index(actions[e])
            row = [Q(int(j==label)) for j in range(3)]
            more = [[Q(int(j==(label+r)%3)) for j in range(3)] for r in (1,2)]
            decisions[e] = M.gated(row,lambda: more,Q(1)) if e==winner else M.IGNORE
    return M.resolve(g,q,decisions)


def oracle(cases):
    import graph70
    groups = collections.defaultdict(collections.Counter)
    answers, misses, prefixes = [], [], []
    for case in cases:
        g, q, row = case.graph, case.query, case.row
        actions = {e: M.annotated(case.gold.get(e.text, 3)) for e in g.edges}
        bfs = M.candidates(g, q)
        old = graph70.Graph()
        for e in g.edges:
            old.add(e)
        need(tuple(graph70.bfs(old, *q)[0]) == bfs, "BFS parity")
        null = M.scramble(g)
        need(tuple(graph70.scramble(old, True).edges()) == null.edges, "null parity")
        for stop in (case.stop, None):
            # Independent eager reference uses numeric archived labels on every proposed edge.
            ledger = {}
            for e in g.edges:
                if stop is None or e.t <= stop:
                    op = case.gold.get(e.text, 3)
                    if op == 0:
                        ledger[e.x, e.r] = e.y
                    elif op == 1:
                        ledger.pop((e.x, e.r), None)
            x, route = q
            for r in route:
                x = ledger.get((x, r), "")
            visible = M.candidates(g, q, stop)
            ans = M.resolve(g, q, {e: actions[e] for e in visible}, stop)
            need(ans == (x or M.NONE), "eager ledger " + case.key)
            if stop is not None:
                prefixes.append((case.key, stop, ans, M.pin(visible)))
        need(ans == row["answer"], "annotated answer " + case.key)
        need(all(case.hit(v["answer"]) == int(v["hit"]) for v in case.rows.values()), "scoring parity")
        scrambled = dict(zip(null.edges, actions.values(), strict=True))
        null_ans = M.resolve(null, q, scrambled)
        need(oracle_compete(g,q,actions) == ans and oracle_compete(null,q,scrambled) == null_ans,
             "gold tournament replay")
        suite = row["suite"]
        names = [suite]
        if suite in M.SHORT:
            names.append("T1-T3")
            if row["condition"] == "edit_stress":
                names.append("edit_stress")
        elif suite == M.OOD:
            names.append("OOD-" + row["length"])
        for name in names:
            groups[name].update(n=1, correct=case.hit(ans), parsed=int(row["query_ok"]),
                                scrambled=case.hit(null_ans), candidates=len(bfs),
                                suppressed=sum(e.t in g.prior_proposals for e in bfs))
        answers.append((case.key, ans, null_ans, M.pin(bfs)))
        if not case.hit(ans):
            misses.append(dict(key=case.key, query_ok=int(row["query_ok"]), answer=ans, target=row["target"]))
    expected = {"T1": (216,216), "T2": (209,216), "T3": (214,216), "T1-T3": (639,648),
                "edit_stress": (213,216), M.DOC: (72,72), M.OOD: (350,360)}
    expected.update({f"OOD-{n}": (h,72) for n,h in zip(M.LENGTHS, (71,70,71,68,70), strict=True)})
    need({k: (v["correct"], v["n"]) for k,v in groups.items()} == expected, "oracle ceiling")
    need([groups[k]["scrambled"] for k in ("T1-T3","edit_stress",M.OOD,M.DOC)] ==
         [1,0,1,0], "oracle null")
    return dict(groups=groups, misses=misses, rows=len(answers), row_sha=M.pin(answers),
                prefix_sha=M.pin(prefixes), prefix_drift=0, annotated_disagreements=0,
                archive_sha256=M.MANIFEST, preregistration70=M.REG70, files=43)


def threshold(m):
    need(all(m.margin(row)==Q(1,7) for row in itertools.permutations([Q(3,7),Q(4,7),-2])), "runner up")
    eps = Q(1,10**70)
    checks = 0
    for c in range(3):
        for gap in (Q(0),Q(1,4),Q(2,3),Q(1),Q(5,2)):
            row = tuple(Q(-7,3) + (gap if k == c else 0) for k in range(3))
            need(m.margin(row) == gap, "top two margin")
            calls = []
            more = [[Q(20 * (k == (c+r+1)%3)) for k in range(3)] for r in (1,2)]
            def rotate():
                calls.append(1)
                return more
            prev = False
            for tau in sorted({Q(0),abs(gap-eps),gap,gap+eps,Q(4)}):
                weak = m.uncertain(row,tau)
                need(weak == (gap <= tau) and (weak or not prev), "gate monotonicity")
                prev = weak
                calls.clear()
                action = m.gated(row,rotate,tau)
                need(len(calls) == int(weak), "lazy fallback")
                need(action == m.ACTIONS[(c+1)%3 if weak else c], "gated verdict")
                shifted = [[x + Q(13**71, r+1) for x in v] for r,v in enumerate([row,*more])]
                need(m.gated(shifted[0],lambda:shifted[1:],tau) == action, "row shift")
                checks += 1
            for perm in itertools.permutations(row):
                need(m.margin(perm) == gap, "label margin")
    digits = "6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186875"
    lo = Q(int(digits),10**len(digits))
    need(m.uncertain([lo,0,0],m.LN2) and not m.uncertain([lo+Q(1,10**len(digits)),0,0],m.LN2), "ln2")
    rejects(lambda:m.uncertain([1,2,3],-1),"negative tau")
    rejects(lambda:m.uncertain([1,2,3],"1"),"string tau")
    rejects(lambda:m.margin([0,1]),"short margin")
    return dict(comparisons=checks, ln2_bracket_digits=len(digits), residual="0")


def edges(m, n):
    return tuple(m.Edge("Alpha",0,chr(66+i),i+1,"Entry "+chr(66+i),"") for i in range(n))


def contest(m):
    a,b,c = edges(m,3)
    ab,bc,ca = (a,b,Q(3)),(b,c,Q(1)),(c,a,Q(2))
    winner, totals = m.tournament([c,b,a],[bc,ca,ab])
    need(winner == c and totals == {a:1,b:-2,c:1}, "time tied cycle")
    need(m.tournament([a,b],[(b,a,Q(-1))])[0] == a, "two-way sign")
    need(m.tournament([a,b],[(a,b,Q(0))])[0] == b, "tie chronology")
    alt = b._replace(t=a.t)
    need(m.tournament([alt,a],[(a,alt,Q(0))])[0] == a,"lexical tie")
    rejects(lambda:m.tournament([a,a],[]),"duplicate competitor")
    rejects(lambda:m.tournament([a,b],[]),"missing pair")
    rejects(lambda:m.tournament([a,b],[ab,ab]),"duplicate pair")
    rejects(lambda:m.tournament([a,b],[bc]),"foreign pair")
    rejects(lambda:m.tournament([a,b],[(a,b,1)]),"nonrational contrast")
    other = b._replace(x="Other")
    rejects(lambda:m.tournament([a,other],[(a,other,Q(1))]),"mixed competitors")
    return dict(cycle=True, ties=True)


def exhaustive(m):
    total = 0
    for n in (2,3,4,5,6):
        items = edges(m,n)
        pairs = list(itertools.combinations(items,2))
        values = (itertools.product((-1,0,1),repeat=len(pairs)) if n <= 4 else
                  [[Q((-1)**i*(i+1),7) for i in range(len(pairs))]])
        for ds in values:
            matrix = {}
            for (a,b),d in zip(pairs,ds,strict=True):
                matrix[a,b],matrix[b,a] = Q(d),-Q(d)
            scores = {a:sum(matrix[a,b] for b in items if b!=a) for a in items}
            ref = max(items,key=lambda e:(scores[e],e.t))
            for perm in itertools.permutations(items):
                games = [(a,b,matrix[a,b]) for a,b in itertools.combinations(perm,2)]
                out, vec = m.tournament(perm,reversed(games))
                need(vec == scores and out == ref, "tournament order")
                total += 1
    need(total == 18504, "tournament coverage")
    return dict(permutations=total, residual="0")


def dispatch(m):
    a,b,c = edges(m,3)
    u = m.Edge("B",1,"D",5,"Next hop","")
    g = m.Graph([a,b,c,u])
    def run(rev, label, weak=False):
        calls = collections.Counter()
        def score(kind, prompts):
            calls[kind] += len(prompts)
            if kind == "K4":
                return [[Q(1 if letter+". Context: -\nEntry: Entry B " in p else 0)
                         for letter in "AB"] for p in prompts]
            rows = []
            for p in prompts:
                target = label if a.text in p else 0
                rows.append([Q(int(letter+". "+m.PROMPTS["options"][target] in p)) for letter in "ABC"])
            return rows
        it = m.evaluate(g,("Alpha",(0,1)),score,Q(int(weak)),rev)
        primary = next(it)
        need(calls == dict(K4=12,ID=2,ROT=4) if weak else calls == dict(K4=12,ID=2), "primary calls")
        need(primary["selected"] == ([5,1] if rev else [1,5]) and
             len(primary["fallback"]) == 2*int(weak), "selected subset")
        need(primary["answer"] == ("D" if label==0 else "NONE") and
             primary["isolated"] == ("B" if label==0 else "NONE"), "competing action")
        controls = list(it)
        need(calls["CONTROL"] == (6 if weak else 10) and
             [r["arm"] for r in controls] == list(m.ARMS[:-1]) and
             all(r["isolated"] == "D" and r["answer"] == "NONE" for r in controls), "controls")
    for rev,label,weak in itertools.product((False,True),range(3),(False,True)):
        run(rev,label,weak)
    def bias(kind,prompts):
        return [[10*int(i==0)+int(letter+". "+m.PROMPTS["options"][2] in p)
                 for i,letter in enumerate("ABC")] for p in prompts]
    outputs = list(m.evaluate(m.Graph([a]),("Alpha",(0,)),bias,Q(10)))
    need([o["answer"] for o in outputs] == ["NONE","B","NONE","B","NONE"], "separate arms")
    need(all(o["answer"]=="NONE" for o in m.evaluate(g,("",()),bias,Q(1))), "empty graph")
    return dict(reversed_dispatches=6, primary_lazy=True)


EXPECTED_CHECKS = ("integrity", "algebra", "state", "threshold", "contest", "exhaustive",
                   "dispatch", "calibration", "oracle", "diagnostics", "boundary")


def complete(pairs):
    need(tuple(k for k,v in pairs) == EXPECTED_CHECKS, "check manifest")
    need(all(isinstance(v,dict) and v and v.get("residual","0") == "0" for k,v in pairs),
         "check result")
    return dict(pairs)


def boundary(m):
    for file in Path(__file__).parent.glob("*.py"):
        tree = ast.parse(file.read_text())
        need(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), "bare assert " + file.name)
        if file.name in ("symcancel74.py","verify_symcancel74.py","diagnostics74.py"):
            need(not any((isinstance(n,ast.Constant) and type(n.value).__name__ == "float") or
                         (isinstance(n,ast.Name) and n.id=="float") for n in ast.walk(tree)), "float in Q path")
    need(not m.weight_files() and "torch" not in sys.modules and "pynvml" not in sys.modules,
         "CPU boundary")
    return dict(cuda_visible_devices=os.environ["CUDA_VISIBLE_DEVICES"],torch_imported=False)


def main():
    M.cpu_only()
    import dev74
    import diagnostics74
    parser = argparse.ArgumentParser()
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    checks = []
    def run(k, fn, *params, **kw):
        checks.append((k,fn(*params, **kw)))
    run("integrity",integrity,M)
    run("algebra",algebra,M)
    run("state",synthetic,M)
    run("threshold",threshold,M)
    run("contest",contest,M)
    run("exhaustive",exhaustive,M)
    run("dispatch",dispatch,M)
    fit = dev74.validate()
    f = M.archive()
    import json
    need(json.loads(dev74.DEV.read_bytes())["encoder"] == f.MODEL, "dev fingerprint")
    cases = list(M.fixtures(f))
    texts = {e.text for c in cases for e in c.graph.edges} | {t for c in cases for t in c.gold}
    need(not texts.intersection(e.text for e,_,_ in dev74.examples()), "dev leakage")
    run("calibration",dict,fit=fit,overlap=0,sha256=M.sha(dev74.DEV))
    run("oracle",oracle,cases)
    run("diagnostics",diagnostics74.previous,cases,Q(fit["selection"]["tau"]))
    run("boundary",boundary,M)
    result = complete(checks)
    result.update(status="PASS",checks=list(EXPECTED_CHECKS),extra_weight_bytes=0,torch_imported=False)
    if args.output:
        M.dump(args.output,result)
    print("PASS exact Q | 1080 oracle + 1080 null | prefix drift 0 | " + M.pin(result))


if __name__ == "__main__":
    main()
