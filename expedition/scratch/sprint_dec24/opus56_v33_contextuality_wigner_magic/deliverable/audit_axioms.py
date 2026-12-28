"""Axiom audit.

Lists every non-private theorem in the Lean sources, asks Lean for the axioms of
each one through explicit `#print axioms` commands, and compares the answers with
the permitted set. Run from the package root after `lake build`.
Writes AxiomAudit.lean and lean_axioms_receipt.txt.
"""

import re
import subprocess
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = Path(__file__).resolve().parent
PACKAGE = "ContextualityWignerMagic"


def theorem_names(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    stack, names = [], []
    for line in text.splitlines():
        m = re.match(r"\s*namespace\s+(\S+)", line)
        if m:
            stack.append(m.group(1))
            continue
        m = re.match(r"\s*end\s+(\S+)", line)
        if m and stack and stack[-1] == m.group(1):
            stack.pop()
            continue
        m = re.match(r"\s*(?:@\[[^\]]*\]\s*)?theorem\s+(\S+)", line)
        if m:
            names.append(".".join(stack + [m.group(1)]))
    return names


def main():
    names = []
    for path in sorted((ROOT / PACKAGE).glob("*.lean")):
        names += theorem_names(path.read_text(encoding="utf-8"))
    if len(names) != len(set(names)) or not names:
        raise RuntimeError("duplicate or missing theorem names")
    script = "import " + PACKAGE + "\n\n" + "".join("#print axioms " + n + "\n" for n in names)
    (ROOT / "AxiomAudit.lean").write_text(script, encoding="utf-8")
    run = subprocess.run(["lake", "env", "lean", "AxiomAudit.lean"], cwd=ROOT,
                         capture_output=True, text=True, stdin=subprocess.DEVNULL)
    if run.returncode != 0:
        raise RuntimeError("audit script failed:\n" + run.stdout + run.stderr)
    out = re.sub(r"\s+", " ", run.stdout)
    found = {}
    for m in re.finditer(r"'([^ ]+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                         out):
        found[m.group(1)] = sorted(a.strip() for a in (m.group(3) or "").split(",") if a.strip())
    if set(found) != set(names):
        raise RuntimeError("audit coverage mismatch: " + str(sorted(set(names) ^ set(found))[:5]))
    bad = {n: a for n, a in found.items() if not set(a) <= ALLOWED}
    if bad:
        raise RuntimeError("forbidden axioms: " + str(bad))
    free = sum(1 for a in found.values() if not a)
    lines = ["theorems audited: " + str(len(names)), "axiom-free: " + str(free),
             "permitted axioms: " + ", ".join(sorted(ALLOWED)), "forbidden axioms found: 0", ""]
    lines += [n + ": " + (", ".join(found[n]) or "none") for n in names]
    (ROOT / "lean_axioms_receipt.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines[:4]))


main()
