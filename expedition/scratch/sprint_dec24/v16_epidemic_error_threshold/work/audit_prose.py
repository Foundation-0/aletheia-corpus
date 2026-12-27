"""Check theorem locations, quoted fractions and hygiene in the deliverable."""
import json, re, sys
from pathlib import Path
P = Path(sys.argv[1]); L = P / "lean/BioThreshold"; bad = 0
def fail(*a):
    global bad; bad += 1; print("FAIL", *a)
docs = ["FINDINGS.md", "README.md", "EPIDEMIC_ERROR_THRESHOLD_REPORT.md"]
src = {str(f.relative_to(L)): f.read_text().splitlines() for f in L.rglob("*.lean")}
anchors = 0
known = set(re.findall(r'(?<![\w/])-?\d+/\d+(?![\w/])', (P / "certificates.json").read_text()))
derived = {"315211/1000000"}
for d in docs:
    t = (P / d).read_text()
    for name, f, n in re.findall(r"`([\w.]+)`,? \(?`([\w/]+\.lean):(\d+)`", t):
        anchors += 1
        line = src[f][int(n) - 1] if f in src and int(n) <= len(src[f]) else ""
        if not re.match(rf"theorem {re.escape(name)}(?![\w.'])", line): fail(d, name, f, n, "->", line[:70])
    total = len(re.findall(r"`[\w/]+\.lean:\d+`", t))
    print(d, "locations", total, "lines", len(t.splitlines()))
    for q in re.findall(r"`(\d+/\d+)`", t):
        if q not in known | derived: print("  not in certificates:", q)
print("named locations verified", anchors)
rules = {"em dash": "\u2014", "home path": r"/home/|/Users/|/root/", "user": r"(?i)shahid|ahraz|askaconsult|\baska\b|expedition|\braz\b",
 "internal id": r"\bV(?:[1-9]|1\d|20)\b|LPI-|SOP-|EXP-Q|Track S|CS-|AUDIT-|WHY_PEEL|WhyPeel|why_peel|sprint|\bW1[89]-",
 "vendor": r"(?i)claude|anthropic|openai|\bgpt|\bopus\b|sonnet|gemini|mistral|codex|copilot|\bllm\b|deepseek|qwen|\bgrok\b|\bcursor\b",
 "N2": r"\bN2\b", "placeholder": r"@[A-Z]+@|TODO|FIXME"}
files = [f for f in P.rglob("*") if f.is_file() and ".lake" not in f.parts]
for f in files:
    t = f.read_text(encoding="utf-8")
    if f.suffix in {".html", ".pyc"}: fail("file type", f)
    for k, r in rules.items():
        for m in re.finditer(r, t):
            fail(k, f.relative_to(P), t.count("\n", 0, m.start()) + 1, repr(t[max(0, m.start()-20):m.end()+20]))
print("files", len(files), "failures", bad)
sys.exit(bool(bad))
