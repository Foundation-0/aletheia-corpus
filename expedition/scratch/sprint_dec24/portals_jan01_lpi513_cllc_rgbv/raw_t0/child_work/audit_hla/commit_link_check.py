import re, subprocess, sys
from pathlib import Path
ROOT = Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi513_cllc_rgbv/raw_t0/hla')
text = (ROOT/'EXPERIMENTS.md').read_text()
rows = re.findall(r'\]\(([a-z0-9\-]+/[a-z0-9\-]+)/USAGE\.md\)[^|]*\|[^|]*\| \[`[0-9a-f]{7}`\]\(https://github\.com/[^)]*commit/([0-9a-f]{40})\)', text)
print(f"parsed rows: {len(rows)}")
if len(rows) != 128:
    print("FAIL: expected 128 rows"); sys.exit(1)
bad, notfirst = [], []
for d, h in rows:
    out = subprocess.run(['git','show','--name-only','--format=',h], cwd=ROOT, capture_output=True, text=True).stdout
    if not any(l.startswith(d+'/') for l in out.splitlines()):
        bad.append((d,h)); print(f"FAIL {d}: commit {h[:7]} touches no file under {d}/")
    first = subprocess.run(['git','log','--format=%H','--reverse','--',d], cwd=ROOT, capture_output=True, text=True).stdout.split()
    if first and first[0] != h:
        notfirst.append((d,h[:7],first[0][:7]))
print(f"PASS linked commit touches own dir: {len(rows)-len(bad)}/{len(rows)}")
print(f"linked commit == FIRST commit touching dir: {len(rows)-len(notfirst)}/{len(rows)}")
for d,h,f in notfirst[:15]: print(f"  NOTE {d}: linked {h}, first-touching {f}")
sys.exit(1 if bad else 0)
