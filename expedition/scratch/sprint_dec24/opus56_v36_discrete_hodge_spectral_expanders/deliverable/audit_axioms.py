"""Axiom audit for the Lean package.

Collects the name of every theorem declared in the sources, asks Lean for the
axioms of each one with `#print axioms`, and compares the answers with the three
standard axioms of Lean. Run from this directory after `lake build`.
Writes AxiomAudit.lean and lean_axioms_receipt.txt.
"""

import re
import subprocess
from pathlib import Path

PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
BANNED_WORDS = ("sorry", "admit", "axiom", "unsafe", "implemented_by", "extern",
                "native_decide", "private", "csimp", "ofReduceBool", "skipKernelTC")
ROOT = Path(__file__).resolve().parent
PACKAGE = "DiscreteHodgeExpanders"


def strip_comments(text):
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return re.sub(r"--[^\n]*", " ", text)


def declared_theorems(text):
    scopes, names = [], []
    for line in text.splitlines():
        opened = re.match(r"namespace\s+(\S+)", line)
        closed = re.match(r"end\s+(\S+)", line)
        found = re.match(r"\s*(?:@\[[^\]]*\]\s*)?theorem\s+(\S+)", line)
        if opened:
            scopes.append(opened.group(1))
        elif closed:
            if not scopes or scopes.pop() != closed.group(1):
                raise RuntimeError("unbalanced namespace: " + line)
        elif found:
            names.append(".".join(scopes + [found.group(1)]))
    return names


def main():
    names = []
    for path in [ROOT / (PACKAGE + ".lean")] + sorted((ROOT / PACKAGE).glob("*.lean")):
        code = strip_comments(path.read_text(encoding="utf-8"))
        for word in BANNED_WORDS:
            if re.search(r"\b" + word + r"\b", code):
                raise RuntimeError("banned word " + word + " in " + path.name)
        if len(re.findall(r"\btheorem\b", code)) != len(declared_theorems(code)):
            raise RuntimeError("theorem count mismatch in " + path.name)
        names += declared_theorems(code)
    if not names or len(names) != len(set(names)):
        raise RuntimeError("missing or duplicate theorem names")
    script = "import " + PACKAGE + "\n\n" + "".join("#print axioms " + n + "\n" for n in names)
    (ROOT / "AxiomAudit.lean").write_text(script, encoding="utf-8")
    run = subprocess.run(["lake", "env", "lean", "AxiomAudit.lean"], cwd=ROOT,
                         capture_output=True, text=True, stdin=subprocess.DEVNULL)
    if run.returncode != 0:
        raise RuntimeError("Lean rejected the audit file:\n" + run.stdout + run.stderr)
    output = re.sub(r"\s+", " ", run.stdout)
    pattern = r"'([^' ]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
    used = {m.group(1): sorted(a.strip() for a in (m.group(2) or "").split(",") if a.strip())
            for m in re.finditer(pattern, output)}
    if set(used) != set(names):
        raise RuntimeError("coverage mismatch: " + str(sorted(set(used) ^ set(names))[:5]))
    bad = {n: a for n, a in used.items() if not set(a) <= PERMITTED}
    if bad:
        raise RuntimeError("forbidden axioms: " + str(bad))
    head = ["public theorems audited: " + str(len(names)),
            "axiom-free theorems: " + str(sum(1 for a in used.values() if not a)),
            "permitted axioms: " + ", ".join(sorted(PERMITTED)),
            "theorems with forbidden axioms: 0"]
    body = [n + ": " + (", ".join(used[n]) or "none") for n in names]
    (ROOT / "lean_axioms_receipt.txt").write_text("\n".join(head + [""] + body) + "\n",
                                                  encoding="utf-8")
    print("\n".join(head))


main()
