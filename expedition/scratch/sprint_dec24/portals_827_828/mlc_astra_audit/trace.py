"""Extend the saved source index without running Lean or re-indexing the checkout.

Run python3 -B trace.py from the audit directory. Only the reviewed source
edges in spine.txt and bridges.txt carry a manual selection. Broader routes
are for navigation. In particular a basename match is not a proof term.
"""
import csv
import json
import os
import re
from collections import Counter, defaultdict, deque
from functools import cache
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
from audit import clean, check, tsv, data, sha, raw, git, PIN

def read_table(name):
    with open(name + ".tsv", encoding="utf-8") as handle:
        rows = csv.reader(handle, delimiter="\t")
        next(rows)
        yield from rows

def linked(root, graph):
    reached = {root: (0, "-")}
    q = deque([root])
    while q:
        u = q.popleft()
        for v in sorted(graph[u]):
            if v not in reached:
                reached[v] = (reached[u][0] + 1, u)
                q.append(v)
    return reached

def evidence():
    saved = json.loads(Path("evidence.json").read_text())
    record, report = data("record"), data("mechanical-report")
    ver = record["verification"]
    check(saved["commit"] == PIN == report["source"]["commit"] == record["source"]["commit"], "pin")
    check(saved["registry"] == sha(raw("record")), "registry")
    check(saved["report"] == ver["mechanical_report_sha256"] == sha(raw("mechanical-report")), "report")
    check(saved["reported_kernels"] == report["kernel_attempts"], "saved kernel evidence")
    check(report["status"] == "pass" and "Lean default kernel accepts the solution" in
          report["comparator_log_tail"], "Lean comparator result")
    check({a["name"]: a["argv"] for a in report["kernel_attempts"]} ==
          {a["name"]: a["argv"] for a in report["kernels"]}, "checker commands")
    check(all(a["exit_code"] == 0 and a["reason"] == "complete" and a["status"] == "accepted"
              for a in report["kernel_attempts"]), "checker result")
    cfg = json.loads(report["protected_config"])
    check(cfg["definition_names"] == [] and cfg["permitted_axioms"] ==
          ["propext", "Quot.sound", "Classical.choice"], "protected configuration")
    tree = json.loads(Path(".work/workflow_tree.json").read_text())
    check(ver["workflow_commit"] == tree["sha"], "workflow revision")
    workflow = Path("deps/workflow/verify_submission.py")
    check(git("src", "hash-object", str(workflow.resolve())) in
          {v["sha"] for v in tree["tree"] if v["path"].endswith("/verify_submission.py")}, "workflow bytes")
    for file in ("challenge", "solution", "comparator", "lake_manifest", "lakefile"):
        check(sha(Path("src") / report[file]["path"]) == report[file]["sha256"], file)
    return saved, cfg, report

def main():
    saved, cfg, report = evidence()
    modules, imports = {}, defaultdict(set)
    for mod, path, count, at, target in read_table("imports"):
        if target != "-":
            imports[mod].add(target)
        if int(count):
            modules[mod] = path
    scope = linked("Solution", imports)
    check(set(modules) - set(scope) == {"Challenge"}, "solution import isolation")
    check(len(set(modules) & set(scope)) == 2041, "module coverage")
    @cache
    def code(mod):
        return clean(Path(modules[mod]).read_text()).splitlines()
    @cache
    def visible(mod):
        return set(linked(mod, imports))
    decl, loc = {}, {}
    for idx, mod, a, b, kind, name, full in read_table("declarations"):
        check(mod in scope, mod)
        label = mod.removeprefix("MLC.") + ":" + a
        check(label not in loc, label)
        loc[label] = int(idx)
        decl[int(idx)] = (mod, int(a), int(b), kind, name, label)
    check(sum(saved["lexical_index"]["kinds"].values()) == len(decl), "declaration count")
    # Test the actual closed endpoints, including the absence of section assumptions.
    for mod in ["Solution", "MLC.Main", "MLC.RzL", "MLC.LyTop2"]:
        check(not re.search(r"(?m)^\s*(?:variable[s]?|include|omit|universe[s]?|instance|axiom)\b",
                            "\n".join(code(mod))), mod)
    for name in cfg["theorem_names"]:
        def head(mod):
            return re.search(r"(?ms)^theorem " + name + r"\s.*?(?= :=)", "\n".join(code(mod)))[0]
        check(head("Challenge") == head("Solution"), name)
    check(code("MLC.Main")[25].strip() ==
          "theorem mlc_unconditional : LocallyConnectedSpace M := Bus.mlc_of_wave waveBd", "endpoint")
    check(code("MLC.RzL")[28].strip().endswith(
        "Wd.dlfib_of_middle Wd.growth Fl.stageEx Ct.countGoal_53 Nc.al hW partB' b"), "arguments")
    check(code("MLC.LyTop2")[28].strip() == "h2 (h b)", "selected branch")
    check(code("MLC.Main")[16].strip() == "theorem waveBd : Wd.WaveBd := by", "wave")
    check(code("MLC.Mandelbrot")[13].strip() == "def f (c z : ℂ) : ℂ := z ^ 2 + c", "map")
    check(code("MLC.Mandelbrot")[16].strip() ==
          "def M : Set ℂ := {c | Bornology.IsBounded (range fun n : ℕ => (f c)^[n] 0)}", "set")
    # Check old and new hand-selected edges against source locations and import reach.
    manual = defaultdict(set)
    rows, errors = [], []
    for file in ("spine.txt", "bridges.txt"):
        for line in Path(file).read_text().splitlines():
            caller, *targets = line.split()
            for target in targets:
                if caller not in loc or target not in loc:
                    errors.append((caller, target, "location"))
                    continue
                i, j = loc[caller], loc[target]
                m, a, b, _, n, _ = decl[i]
                other, start, _, _, goal, _ = decl[j]
                token = goal.split(".")[-1]
                pat = re.compile(r"(?<![\w'])" + re.escape(token) + r"(?![\w'])")
                hits = [k for k in range(a, b + 1) if pat.search(code(m)[k-1])]
                if not (j < i and hits and other in visible(m) and pat.search(code(other)[start-1])):
                    errors.append((caller, target, goal, hits, j < i, other in visible(m)))
                if j in manual[i]:
                    errors.append((caller, target, "duplicate"))
                manual[i].add(j)
                rows.append((caller, n, ",".join(map(str, hits)), target, goal, file))
    check(not errors, errors)
    root = loc["Solution:15"]
    selected = linked(root, manual)
    check(set(manual) <= set(selected), "detached callers")
    check(all(loc[s] in selected for s in ("Main:17", "WdH:411", "Mandelbrot:14",
        "TnEE:179", "YzCo:46", "WvK:199", "BdD:108", "BdE:79", "Shrink:289", "Shrink:256")),
        "missing branch")
    tsv("reviewed.tsv", "caller name use_lines target target_name selection", rows)
    # Keep the broadest walk separate. All its edges are earlier source declarations.
    likely, wide = defaultdict(set), defaultdict(set)
    for i in manual:
        likely[i].update(manual[i])
        wide[i].update(manual[i])
    for src, line, word, kind, targets in read_table("references"):
        i = int(src)
        for j in map(int, targets.split(",")):
            check(j < i, (i, j))
            wide[i].add(j)
            if kind not in ("ambiguous", "suffix"):
                likely[i].add(j)
    ml = Counter()
    for src, line, word, path in read_table("mathlib"):
        ml[int(src)] += 1
    sources = ["Solution:15", "Main:17", "RzL:29", "LyTop2:27"]
    totals, routes = {}, []
    for source in sources:
        for name, graph in [("selected", manual), ("single+selected", likely), ("all_candidates", wide)]:
            paths = linked(loc[source], graph)
            totals[source + "/" + name] = dict(nodes=len(paths), modules=len({decl[i][0] for i in paths}),
                mathlib_spelling_hits=sum(ml[i] for i in paths),
                tau_modules=len({decl[i][0] for i in paths if decl[i][0].startswith("TauCeti.")}))
            for idx, (distance, parent) in paths.items():
                routes.append((source, name, idx, decl[idx][-1], distance, parent, ml[idx]))
    tsv("routes.tsv", "root graph id location distance caller_id mathlib_spelling_hits", routes)
    # Multi-line instance headers are not covered by simple single-line grep.
    candidates = []
    gate = re.compile(r"\b(?:TopologicalSpace|PseudoMetricSpace|MetricSpace|Bornology|Dist|Norm|Pow|Add|OfNat|Membership|LocallyConnectedSpace|Decidable)\b")
    for i, (m, a, b, k, name, label) in decl.items():
        if k != "instance":
            continue
        header = " ".join(" ".join(code(m)[a-1:b]).split())
        header = re.split(r":=|\bwhere\b", header, maxsplit=1)[0]
        if gate.search(header):
            candidates.append((i, label, header))
    tsv("instances.tsv", "id location header", candidates)
    results = dict(workflow=report["workflow_url"], toolchain=report["toolchain_commit"],
                   solution_sources=len(set(scope) & set(modules)), classified_instance_headers=len(candidates),
                   reviewed_edges=len(rows), routes=totals)
    Path("trace.json").write_text(json.dumps(results, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(results, ensure_ascii=False))

if __name__ == "__main__":
    main()
