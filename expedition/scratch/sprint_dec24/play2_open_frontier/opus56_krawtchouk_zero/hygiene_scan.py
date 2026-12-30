import re
import pathlib
import sys

root = pathlib.Path(sys.argv[1])
pats = [
    r'/home/', r'/Users/', r'LPI-', r'SOP-', r'Track S\d', r'EXP-Q',
    r'CS-\d', r'KG-', r'AUDIT-', r'\u2014',
    r'(?i)(api[_-]?key|secret|password|token)\s*[:=]\s*[\'"]?[A-Za-z0-9_\-]{12,}',
    r'gh[pousr]_[A-Za-z0-9]{20,}', r'AKIA[0-9A-Z]{16}',
]
rx = [(p, re.compile(p)) for p in pats]
hits = []
files = sorted(p for p in root.rglob('*') if p.is_file())
for p in files:
    txt = p.read_text(encoding='utf-8', errors='replace')
    for pat, r in rx:
        for m in r.finditer(txt):
            hits.append((str(p), pat, m.group(0)))
print('files:', len(files), 'hits:', len(hits))
for h in hits[:50]:
    print(h)
sys.exit(1 if hits else 0)
