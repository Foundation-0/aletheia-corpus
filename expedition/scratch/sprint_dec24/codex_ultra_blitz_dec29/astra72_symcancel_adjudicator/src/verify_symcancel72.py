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
import symcancel72 as M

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
    rejects(lambda: m.antisym([[float("nan"), 0]] * 4), "nonfinite score")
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

    def fake(kind, prompts):
        if kind == "C3":
            return [[int(i == j % 3) for i in range(3)] for j in range(len(prompts))]
        return [[int(letter + ". Context: " + a.prev in p) for letter in "AB"] for p in prompts]

    for rev in (False, True):
        result = list(m.adjudicate(g, ("Alpha", (0,)), fake, doc=True, reverse=rev))
        need([v["answer"] for v in result] == ["Gamma", "Gamma", "Gamma", "Beta"], "resolution")
        need(result[0]["offsets"] == ([5, 3] if rev else [3, 5]), "real reversal")
        need(result[2]["ties"] == [] and result[3]["isolated"] == "Beta", "DOC diagnostic")
    def fixed_bias(kind, prompts):
        # A always wins, but only the semantic NONBINDING signal remains after averaging.
        return [[10*int(i == 0) + int(i == (2+j) % 3) for i in range(3)]
                for j in range(len(prompts))]
    biased = list(m.adjudicate(g, ("Alpha", (0,)), fixed_bias))
    need([r["answer"] for r in biased] == ["NONE", "Gamma", "NONE"], "ablation separation")
    tied = m.Graph([a, b._replace(t=a.t)])
    result = list(m.adjudicate(tied, ("Alpha", (0,)), fake))
    need(result[2]["ties"] == [[3, 3, "1"]], "S3 dispatch")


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


def core(m):
    integrity(m)
    return dict(algebra=algebra(m), state=synthetic(m))


def oracle():
    f = M.archive()
    import graph70
    groups = collections.defaultdict(collections.Counter)
    answers, misses, prefixes = [], [], []
    for case in M.fixtures(f):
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
        null_ans = M.resolve(null, q, dict(zip(null.edges, actions.values(), strict=True)))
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
    need(groups["T1-T3"]["scrambled"] <= 2, "oracle null")
    return dict(groups=groups, misses=misses, rows=len(answers), row_sha=M.pin(answers),
                prefix_sha=M.pin(prefixes), prefix_drift=0, annotated_disagreements=0,
                archive_sha256=M.MANIFEST, preregistration70=M.REG70, files=43)


def main():
    M.cpu_only()
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    for p in Path(__file__).parent.glob("*.py"):
        tree = ast.parse(p.read_text())
        need(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), "bare assert " + p.name)
    result = core(M)
    result["oracle"] = oracle()
    need(not M.weight_files() and "torch" not in sys.modules and "pynvml" not in sys.modules, "CPU boundary")
    result.update(extra_weight_bytes=0, cuda_visible_devices=os.environ["CUDA_VISIBLE_DEVICES"],
                  torch_imported=False, status="PASS")
    if args.output:
        M.dump(args.output, result)
    print("PASS exact Q | 1080 oracle rows | prefix drift 0 | " + M.pin(result))


if __name__ == "__main__":
    main()
