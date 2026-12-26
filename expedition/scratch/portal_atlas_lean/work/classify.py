import json, re
from pathlib import Path
ROOT = Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean')
WORK = ROOT/'work'
ov = json.loads((ROOT/'overlaps_and_alerts.json').read_text())
idx = json.loads((WORK/'pr_index.json').read_text())

def dedupe(items):
    seen = {}
    for it in items:
        seen.setdefault(it['ref'], it)
    return list(seen.values())

def prnum(ref):
    m = re.search(r'PR#(\d+)', ref)
    return int(m.group(1)) if m else None

def meta(ref):
    n = prnum(ref)
    if n and str(n) in idx:
        p = idx[str(n)]
        return p['title'], p['user'], p['state']
    return None, None, None

# ---- p_adic_supercongruence: keep supercongruence OR number-theoretic p-adic ----
sc_rx = re.compile(r'supercongruence', re.I)
nt_rx = re.compile(r'congruence|binomial|apery|apéry|wolstenholme|morley|mordell|bernoulli|faulhaber|harmonic|zeta|irrational|prime|divisib|modular form|ramanujan|Lucas|granville|selfridge| harmonic ', re.I)
pad_rx = re.compile(r'p-adic', re.I)

items = dedupe(ov['keyword_hits']['p_adic_supercongruence']['items'])
sc, nt, other = [], [], []
for it in items:
    text = (it['title'] + ' ' + it['snippet'])
    if sc_rx.search(text): sc.append(it)
    elif nt_rx.search(text) and pad_rx.search(text): nt.append(it)
    else: other.append(it)
print('p_adic: supercongruence=%d nt-padic=%d other=%d (of %d unique)' % (len(sc), len(nt), len(other), len(items)))
print('--- SUPERCONGRUENCE ---')
for it in sc:
    t,u,s = meta(it['ref'])
    print(it['ref'], '|', (t or it['title'])[:75], '|', it['snippet'][:90])
print('--- NT-p-adic (top) ---')
for it in nt[:25]:
    t,u,s = meta(it['ref'])
    print(it['ref'], '|', (t or it['title'])[:75], '|', it['snippet'][:90])
json.dump({'supercongruence': sc, 'nt_padic': nt}, open(WORK/'padic_classified.json','w'), indent=1)

# ---- bernoulli: keep Bernoulli number/polynomial/supercongruence ----
items = dedupe(ov['keyword_hits']['bernoulli']['items'])
good_rx = re.compile(r'bernoulli (number|polynomial)|bernoulli numbers|bernoulli polynomials|faulhaber|supercongruence|bernoulli$', re.I)
bad_rx = re.compile(r'bernoulli[- ]li|bernoulli trial|bernoulli scheme|bernoulli distribution|bernoulli process|bernoulli factory|bernoulli shift|bernoulli pressed', re.I)
good, bad, uncl = [], [], []
for it in items:
    text = (it['title'] + ' ' + it['snippet'])
    if bad_rx.search(text): bad.append(it)
    elif good_rx.search(text): good.append(it)
    else: uncl.append(it)
print('\nbernoulli: good=%d bad=%d unclassified=%d (of %d unique)' % (len(good), len(bad), len(uncl), len(items)))
print('--- GOOD (number-theoretic) ---')
for it in good:
    t,u,s = meta(it['ref'])
    print(it['ref'], '|', (t or it['title'])[:75], '|', it['snippet'][:90])
json.dump({'good': good, 'unclassified': uncl}, open(WORK/'bernoulli_classified.json','w'), indent=1)
