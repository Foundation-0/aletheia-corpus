#!/usr/bin/env python3
"""Independent axiom scan of all 315 EntropicMadelung theorems via Lean #print axioms."""
import re, subprocess, sys, collections
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE / "pr101_indep_audit"
GUARD = [sys.executable, "-I", "-B",
         str(Path.home() / ".gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"),
         "--exec", "--pool", "lean", "--min-mem-gib", "8", "--timeout-seconds", "300", "--"]

THEOREM = re.compile(r"^\s*(public\s+|private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)")
NAMESPACE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)")
END = re.compile(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_.]*)")

names = []
main_names, wit_names = set(), set()
for p in sorted((ROOT / "EntropicMadelung").rglob("*.lean")):
    ns = []
    is_wit = "Witness" in p.relative_to(ROOT / "EntropicMadelung").parts
    for line in p.read_text(encoding="utf-8").splitlines():
        m = NAMESPACE.match(line)
        if m:
            ns.append(m.group(1)); continue
        m = END.match(line)
        if m:
            if ns and ns[-1].split(".")[-1] == m.group(1).split(".")[-1]:
                ns.pop()
            continue
        m = THEOREM.match(line)
        if m:
            full = ".".join([*ns, m.group(2)])
            names.append(full)
            (wit_names if is_wit else main_names).add(full)
names = sorted(set(names))
print("source theorem names:", len(names))

scan = ROOT / "_indep_axiom_scan.lean"
scan.write_text("import EntropicMadelung\n" + "".join(f"#print axioms {n}\n" for n in names), encoding="utf-8")
r = subprocess.run(GUARD + ["lake", "env", "lean", str(scan)], cwd=ROOT,
                   stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=300)
print("lean RC:", r.returncode)
if r.returncode:
    print((r.stdout + r.stderr)[-2000:]); sys.exit(1)
LINE = re.compile(r"'([^'\n]+?)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", re.S)
found = {}
for m in LINE.finditer(r.stdout):
    ax = tuple(sorted(x.strip() for x in m.group(2).split(",") if x.strip())) if m.group(2) else ()
    found[m.group(1)] = ax
print("measured:", len(found), "missing:", sorted(set(names) - set(found))[:10])
STD = {"propext", "Classical.choice", "Quot.sound"}
counts = collections.Counter()
custom = []
sorry = []
for n, ax in found.items():
    counts[ax] += 1
    if "sorryAx" in ax: sorry.append(n)
    for a in ax:
        if a not in STD: custom.append((n, a))
print("axiom_sets:", {str(k): v for k, v in sorted(counts.items(), key=lambda x: str(x[0]))})
print("sorryAx:", len(sorry), "custom:", len(custom), custom[:5])

# Compare with receipts/axioms.tsv
rec = {}
for line in Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/lean4_pr101/receipts/axioms.tsv").read_text(encoding="utf-8").splitlines():
    if "\t" in line:
        k, v = line.split("\t", 1)
        rec[k] = tuple(sorted(x.strip() for x in v.strip().strip("[]").split(",") if x.strip()))
print("receipts:", len(rec), "identical_to_measurement:", rec == found)
main = {k: v for k, v in found.items() if k in main_names}
wit = {k: v for k, v in found.items() if k in wit_names}
for label, group in (("main", main), ("witness", wit)):
    c = collections.Counter(group.values())
    print(label, len(group), "[]:", c[()], "[propext]:", c[("propext",)], "3-std:",
          c[("Classical.choice", "Quot.sound", "propext")], "other:",
          {str(k): v for k, v in c.items() if k not in ((), ("propext",), ("Classical.choice", "Quot.sound", "propext"))})
(HERE / "logs/pr101_axiom_scan.txt").write_text(
    f"measured={len(found)} receipts_identical={rec == found} sorryAx={len(sorry)} custom={len(custom)}\n"
    + "axiom_sets=" + str({str(k): v for k, v in counts.items()}) + "\n", encoding="utf-8")
