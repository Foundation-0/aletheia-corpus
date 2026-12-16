import json, sys
from pathlib import Path
ship = Path(sys.argv[1])
cert = json.loads((ship / 'CERT.json').read_text())
up = json.loads((ship / 'dual_certificates.json').read_text())
s = cert['summary']
drops = []
for e in cert['minimum_support']:
    r = up[e['case'] - 1]
    old = sum(1 for v in r['alpha'] + r['beta'] + [t for row in r['gamma'] for t in row] if v)
    drops.append(old - len(e['y']))
compnt = sum(1 for d in drops if d > 0)
vals = dict(MIN=f"{s['minimum_proved']:,}", COMPNT=f"{compnt:,}", COMP=f"{s['compressed']:,}",
            SAVED=f"{s['nonzeros_saved']:,}", SOLD=f"{s['support_old']:,}", SNEW=f"{s['support_new']:,}",
            L1SAVED=f"{s['l1_saved']:,}", L1OLD=f"{s['l1_old']:,}", L1NEW=f"{s['l1_new']:,}",
            KEPT=f"{s['nontrivial_upstream_kept']:,}", MAXDROP=str(max(drops)), L1DELTA=f"{s['l1_old'] - s['l1_new']:,}")
for name in ['PR_BODY.md', 'README.md', 'THEOREMS.md', 'WHY_PEEL_ANALYSIS.md', 'FUTURE_BACK_UNLOCKS.md']:
    t = (Path(__file__).parent / 'tpl' / name).read_text()
    for k, v in vals.items():
        t = t.replace('{' + k + '}', v)
    if '{' in t.replace('{p+q+pq}', '').replace('{α(d)}', '').replace('{γ(d,j)}', '').replace('{β(e)}', '').replace('{γ(i,e)}', '').replace('{·j}', '').replace('{r∉D}', ''):
        print('unfilled?', name)
    ((Path(__file__).parent if name == 'PR_BODY.md' else ship) / name).write_text(t)
print(json.dumps(vals))
