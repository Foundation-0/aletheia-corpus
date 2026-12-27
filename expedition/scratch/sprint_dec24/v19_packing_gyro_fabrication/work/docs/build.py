"""Fills theorem locations and counts into the documents. Usage: build.py; reads *.md here, writes to deliverable/."""
import json, re, sys
from pathlib import Path
here = Path(__file__).resolve().parent
out = here.parent.parent / "deliverable"
lean = out / "lean" / "PackingGyroFab"
where = {}
for f in sorted(lean.rglob("*.lean")):
    for n, line in enumerate(f.read_text().split("\n"), 1):
        m = re.match(r" *(?:@\[[^\]]*\] *)?(?:theorem|def|structure|inductive|abbrev) ([^\s:({\[]+)", line)
        if m:
            where.setdefault(m[1], []).append((f.relative_to(lean).as_posix(), n))
replay = (out / "lean_replay.txt").read_text()
summary = json.loads((out / "python" / "receipt.json").read_text())["summary"]
stored = json.loads((out / "python" / "certificates.json").read_text())
sys.path.insert(0, str(out / "python")); sys.dont_write_bytecode = True
import check_packing_gyro_fab as CK
def grab(p): return int(re.search(p, replay, re.M)[1])
num = {
  "theorems": grab(r"^theorems (\d+)$"), "theory": grab(r"^theory theorems (\d+)"), "suite": grab(r"^certificate suite theorems (\d+)"),
  "modules": grab(r"^modules (\d+)"), "noaxiom": grab(r"^theorems without any axiom (\d+)"), "nochoice": grab(r"^theorems without Classical.choice (\d+)"),
  "constants": grab(r"^constants audited (\d+)"), "compared": grab(r"^verdicts compared (\d+)"),
  "kinds": summary["kinds"], "good": summary["genuine_accepted"], "bad": summary["tampered_rejected"], "malformed": summary["malformed_refused"],
  "tags": summary["fault_tags"], "pairs": summary["kind_tag_pairs"], "alone": summary["pairs_seen_alone"], "reasons": summary["refusal_reasons"],
  "macc": summary["mutants"]["accepted"], "mrej": summary["mutants"]["rejected"], "mtot": summary["mutants"]["total"], "mtags": summary["mutants"]["fault_tags"],
  "scan": summary["scan_checks"], "leanpy": summary["genuine_accepted"] + summary["tampered_rejected"] + summary["mutants"]["total"],
  "certs": summary["genuine_accepted"] + summary["tampered_rejected"], "notalone": summary["kind_tag_pairs"] - summary["pairs_seen_alone"],
}
num.update({"scan_" + k: v["checks"] for k, v in summary["scans"].items()})
num.update({"solids_" + k: v for k, v in summary["scans"]["solids"]["random_solids"].items()})
def fmt(n): return f"{n:,}"
def anchor(m):
    name = m[1]
    if name.startswith("sound:"):
        text = (lean / "Checker.lean").read_text().split("\n")
        kind = name[6:]
        start = next(i for i, l in enumerate(text) if l == f"namespace {kind.capitalize()}Cert")
        line = next(i for i in range(start, len(text)) if re.match(r"theorem sound", text[i])) + 1
        return f"`Checker.lean:{line}`"
    spots = where.get(name, [])
    if "/" in name:
        file, name = name.split("/")
        spots = [s for s in where[name] if s[0] == file + ".lean"]
    if len(spots) != 1: raise SystemExit(f"{name}: {spots}")
    return f"`{name}` (`{spots[0][0]}:{spots[0][1]}`)"
def kinds(m):
    meaning = dict(re.findall(r"^(\w+) = (.+)$", (here / "kinds.txt").read_text(), re.M))
    rows = []
    for kind in CK.KINDS:
        good = [g["certificate"] for g in stored["genuine"] if g["certificate"]["kind"] == kind]
        bad = [b for b in stored["tampered"] if b["certificate"]["kind"] == kind]
        rows.append(f"| `{kind}` | {meaning.pop(kind)} | {len(CK.tests(good[0]))} | {len(good)} | {len(bad)} | {anchor(re.match('(.*)', 'sound:' + kind))} |")
    if meaning: raise SystemExit(f"unused {meaning}")
    return "\n".join(rows)
def number(m):
    if m[1] not in num: raise SystemExit("no number " + m[1])
    return fmt(num[m[1]])
for f in sorted(here.glob("*.md")):
    text = f.read_text()
    text = re.sub(r"\{\{KINDS\}\}", kinds, text)
    # inside parentheses: `name`, `file:line`
    text = re.sub(r"\((\{\{[^}]+\}\}(?:, \{\{[^}]+\}\})*)\)", lambda g: "(" + "; ".join(
        re.sub(r"^(`[^`]+`) \((`[^`]+`)\)$", r"\1, \2", anchor(k)) for k in re.finditer(r"\{\{([^}]+)\}\}", g[1])) + ")", text)
    text = re.sub(r"\{\{([^}]+)\}\}", anchor, text)
    text = re.sub(r"<<(\w+)>>", number, text)
    (out / f.name).write_text(text)
    print(f.name, text.count("\n"), "lines")
