"""Check the proof tree, two standalone challenges and three comparator profiles.

After 'lake build Verification.Proofs', add --axioms to check each proof with Lean.
These source checks are independent of the comparator's kernel replay.
"""
import argparse
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
PAPERS = {"I": "Ising3D", "II": "IsingGalois"}
PAPER_II_LABELS = [8, 9, 13, 16, 69, 18, 65, 67, 110, 106]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def source(module):
    return module.replace(".", "/") + ".lean"


def imports(text):
    return re.findall(r"^(?:public )?import (.+)$", text, re.M)


def import_only(module, expected=None):
    body = read(source(module))
    names = imports(body)
    require(names and len(names) == len(set(names)), f"Missing or duplicate imports in {module}")
    require(body == "".join(f"import {name}\n" for name in names),
            f"Expected only imports in {module}")
    if expected is not None:
        require(names == expected, f"Wrong imports in {module}")
    return names


def config(path, suffix, names):
    expected = dict(challenge_module="Verification.Statements" + suffix,
                    solution_module="Verification.Proofs" + suffix,
                    theorem_names=names, definition_names=[], permitted_axioms=AXIOMS)
    require(json.loads(read(path)) == expected, f"Configuration mismatch in {path}")


def closure(graph, roots):
    seen = set()
    pending = list(roots)
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        require(module in graph, f"Unexpected proof import or missing module: {module}")
        seen.add(module)
        pending.extend(graph[module])
    return seen


def proof_tree():
    paths = [ROOT / "Ising.lean", *sorted((ROOT / "Ising").rglob("*.lean"))]
    modules = {".".join(p.relative_to(ROOT).with_suffix("").parts): read(p) for p in paths}
    require(len({m.casefold() for m in modules}) == len(paths), "Conflicting proof filenames")
    graph = {}
    for module, body in modules.items():
        deps = imports(body)
        require(deps, f"Missing imports in {module}")
        require(not re.search(r"\b(?:sorry|admit)\b|^\s*axiom\s", body, re.M),
                f"Check proof placeholders or axioms in {module}")
        graph[module] = [d for d in deps if d != "Mathlib"]
    require(graph["Ising"] == ["Ising.PaperI", "Ising.PaperII"], "Wrong library entry points")
    full = closure(graph, ["Ising"])
    require(full == set(modules), f"Unreachable proof modules: {sorted(set(modules) - full)}")
    TopologicalSorter(graph).prepare()
    papers = {p: closure(graph, ["Ising.Paper" + p]) for p in PAPERS}
    shared = papers["I"] & papers["II"]
    for folder, expected in [("Shared", shared), ("PaperI", papers["I"] - shared),
                             ("PaperII", papers["II"] - shared)]:
        prefix = "Ising." + folder
        actual = {m for m in modules if m == prefix or m.startswith(prefix + ".")}
        require(actual == expected, f"Wrong placement in {folder}: {sorted(actual ^ expected)}")
    print(f"{len(full)} proof modules. {len(shared)} shared, "
          f"{len(papers['I'] - shared) - 1} specific to Paper I, "
          f"{len(papers['II'] - shared) - 1} specific to Paper II and three entry points.")
    return modules, graph, papers


def header_code(text):
    """Drop only empty lines and indented full-line notes in the two specifications.

    Preserve every executable line, including indentation, inline content and binder
    order. The modular statements keep the annotated text verbatim.
    """
    return "\n".join(line for line in text.split("\n")
                     if line != "" and not re.fullmatch(r" +-- [^\r\n]*", line))


def targets(paper, namespace, modules, graph, scope):
    label = "Paper" + paper
    specification = read(source("Challenges." + label))
    require(imports(specification) == ["Mathlib"], f"Unexpected imports in {label}")
    part = specification.split("/-! # Part II. ", 1)[1]
    short = re.findall(r"^theorem (\w+)\b", part, re.M)
    names = [namespace + "." + name for name in short]
    require(len(names) == len(set(names)) == 10, f"Unexpected {label} target count")
    require(len(re.findall(r"^  sorry$", specification, re.M)) == len(names),
            f"{label} placeholder count changed")
    if paper == "II":
        labels = re.findall(r"^/-- \*\*C(\d+) ", part, re.M)
        require(list(map(int, labels)) == PAPER_II_LABELS, "Unexpected Paper II labels or order")
        headers = {label: part.split("theorem " + name + " ", 1)[1].split(" := by\n  sorry", 1)[0]
                   for label, name in zip(PAPER_II_LABELS, short)}
        power_law = ("Asymptotics.IsEquivalent (𝓝[>] 0) "
                     "(fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))")
        compact = {label: " ".join(header_code(header).split()) for label, header in headers.items()}
        require([i for i, h in compact.items() if "Asymptotics.IsEquivalent" in h] == [110, 106]
                and all(compact[i].count(power_law) == 1 for i in (110, 106)),
                "Expected the same one-sided power law in C110 and C106")
        require(compact[106].startswith(
            ": ContDiffOn ℝ 2 heatP (Set.Ioo 0 1) ∧ "
            "(∀ j : ℕ, 4 ≤ j → Tendsto (fun N : ℕ ↦ heatBN N j) atTop (𝓝 (heatB j))) ∧ "
            "∀ A α : ℝ, 0 < A → 0 < α → " + power_law + " → α < 1 ∧ "),
            "C106 must state smoothness and the fixed-index limit unconditionally")
        formal, sep, specialized = compact[69].partition("∀ y : ℝ, 0 < y → y < 1 → Transcendental ℚ y →")
        require(sep and formal.count(").Finite") == 2 and formal.count("¬ IsDiffAlgebraic (") == 3
                and specialized.count("¬ IsDiffAlgebraicOver (") == 5,
                "C69 must separate both support results and three formal claims from five specializations")
    roots = import_only("Verification.Proofs." + label)
    selected = closure(graph, roots)
    require(selected <= scope, f"Solution does not belong to {label}")
    locations = set()
    for name in short:
        start = part.index("theorem " + name + " ")
        end = part.index(" := by\n  sorry\n", start)
        header = header_code(part[start:end])
        hits = [m for m in roots if "\n" + header + " :=" in modules[m]]
        require(len(hits) == 1, f"Missing or duplicate proof header for {name}")
        locations.add(hits[0])
    require(locations == set(roots), f"Unused proof import in {label}")
    config(f"Verification/paper-{paper}.json", "." + label, names)
    print(f"Paper {paper} matches its profile and {len(names)} proof headers after excluding full-line notes and blank lines "
          f"({len(selected)} imported proof modules).")
    return names, selected


def inventory():
    for root in ("Verification.Statements", "Verification.Proofs"):
        import_only(root, [root + ".Paper" + p for p in PAPERS])
    modules, graph, papers = proof_tree()
    all_names = []
    used = set()
    for paper, namespace in PAPERS.items():
        names, selected = targets(paper, namespace, modules, graph, papers[paper])
        all_names.extend(names)
        used.update(selected)
    config("comparator.json", "", all_names)
    print(f"Combined profile matches {len(all_names)} targets in order "
          f"({len(used)} distinct imported proof modules).")
    return all_names


def axioms(names):
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "CheckAxioms.lean"
        file.write_text("import Verification.Proofs\n\n" + "".join(
            f"#print axioms {n}\n" for n in names), encoding="utf-8")
        run = subprocess.run(["lake", "env", "lean", str(file)], cwd=ROOT,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             encoding="utf-8")
    print(run.stdout, end="")
    require(run.returncode == 0, "Lean failed")
    rows = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                      run.stdout, re.M)
    require([n for n, _ in rows] == names, "Unexpected or missing axiom report")
    for name, used in rows:
        extra = {a.strip() for a in used.split(",") if a.strip()} - set(AXIOMS)
        require(not extra, f"{name} depends on {extra}")
    print(f"No additional axioms in {len(rows)} targets.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--axioms", action="store_true")
    args = parser.parse_args()
    subprocess.run([sys.executable, "-I", str(ROOT / "tools/split.py")], check=True)
    checked = inventory()
    if args.axioms:
        axioms(checked)

