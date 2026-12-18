import json, re
from pathlib import Path
ROOT = Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean')
WORK = ROOT/'work'
idx = json.loads((WORK/'pr_index.json').read_text())
small = json.load(open(WORK/'small_buckets.json'))
erdos = json.load(open(WORK/'erdos_genuine2.json'))
extra = json.load(open(WORK/'extra_keywords.json'))
padic = json.load(open(WORK/'padic_classified.json'))
bern_nt = json.load(open(WORK/'scan_bernoulli_nt.json'))
sc_scan = json.load(open(WORK/'scan_supercongruence.json'))
ov = json.load(open(ROOT/'overlaps_and_alerts.json'))

def meta(ref):
    m = re.search(r'PR#(\d+)', ref)
    if not m: return {'title': ref, 'user': '—', 'state': 'branch'}
    n = m.group(1)
    if n in idx:
        p = idx[n]
        return {'title': p['title'], 'user': p['user'] or '—', 'state': p['state'] or '—'}
    return {'title': ref, 'user': '—', 'state': '?'}

def url(ref):
    m = re.search(r'PR#(\d+)', ref)
    if m: return f"https://github.com/facebookresearch/atlas-lean/pull/{m.group(1)}"
    return None

def table(rows, note_col=True):
    # rows: list of (ref, note)
    out = ["| PR | Title | Author | State | Note |", "|---|---|---|---|---|"]
    for ref, note in rows:
        m = meta(ref)
        u = url(ref)
        link = f"[#{m and re.search(chr(92)+'d+', ref).group(0)[3:] if re.search(r'PR#(\d+)', ref) else ref}]({u})" if u else f"`{ref}` (branch)"
        num = re.search(r'PR#(\d+)', ref)
        link = f"[#{num.group(1)}]({u})" if u else f"`{ref}` (branch)"
        title = m['title'].replace('|','\\|')
        out.append(f"| {link} | {title} | {m['user']} | {m['state']} | {note} |")
    return "\n".join(out)

L = []
A = L.append
A("# HIGH-SIGNAL PR SHORTLIST — facebookresearch/atlas-lean")
A("")
A("Source: `overlaps_and_alerts.json` + full rescan of `open_prs.json` (23,447), `merged_prs.json` (300), `branches.json` (3,000), `deep_dive/` (20).")
A("All URLs point to `https://github.com/facebookresearch/atlas-lean/pull/<N>`. Deduplicated by PR.")
A("")
A("## 1. Small high-signal buckets (all matches)")
A("")
for k, label in [('ecdlp','ECDLP (elliptic-curve discrete log)'), ('faulhaber','Faulhaber'), ('fejer_riesz','Fejér–Riesz'), ('cerny','Černý conjecture / synchronizing automata'), ('kerr','Kerr (black-hole physics)'), ('lattice_gaussian','Lattice Gaussian')]:
    items = small[k]
    A(f"### {label} — {len(items)} distinct PR(s)")
    A("")
    rows = [(it['ref'], it['snippet'][:110]) for it in items]
    A(table(rows))
    A("")
A("### H4 — 0 genuine (false positive)")
A("")
A("The only `H4` hit is PR#25599, where `H4` is group cohomology H⁴ (vanishing of cohomology groups), **not** the H4 Coxeter group / 600-cell. No genuine H4-primitive PR exists in the dataset.")
A("")
A("## 2. Genuine Erdős problem PRs")
A("")
A(f"{len(erdos)} PRs reference numbered Erdős problems (patterns: \"Erdős Problem N\", `ErdosProblemN` identifiers, erdosproblems.com/N). Filtered out: **198** (Annals-volume citation noise, 60 raw hits), year integers (1900–2099), and out-of-range noise ints. Target set {151, 243, 273, 311, 361, 628, 642, 686, 1056, 1082}: **0 hits**.")
A("")
rows = []
for e in erdos:
    rows.append((e['ref'], 'Erdős problem(s) ' + ', '.join(str(n) for n in e['numbers'])))
# add EFL + Erdos-Rado
rows.append(('PR#40921', 'Erdős–Faber–Lovász theorem for large n (deep-dive #1)'))
rows.append(('PR#58449', 'Erdős–Rado closure (infinitary combinatorics)'))
rows.sort(key=lambda r: int(re.search(r'(\d+)', r[0]).group(1)))
A(table(rows))
A("")
A("## 3. p-adic / supercongruence (239 raw hits → filtered)")
A("")
A("Only **4 PRs genuinely mention supercongruences**; the rest of the 239 hits are generic p-adic (Hodge theory, p-adic Lie groups, class field theory).")
A("")
A("### Supercongruence (all 4)")
A("")
rows = [(it['ref'], it['snippet'][:110]) for it in sc_scan]
A(table(rows))
A("")
A("### Top number-theoretic p-adic PRs")
A("")
rows = [(it['ref'], it['snippet'][:110]) for it in padic['nt_padic'][:12]]
A(table(rows))
A("")
A("## 4. Bell (72 hits — disambiguated)")
A("")
A("**Bell polynomials / umbral calculus:**")
A("")
bell_items = {it['ref']: it for it in ov['keyword_hits']['bell']['items']}
bell_poly = ['PR#42391','PR#56087','PR#41834','PR#54658']
A(table([(r, bell_items.get(r,{}).get('snippet','')[:110]) for r in bell_poly]))
A("")
A("**Bell inequality / quantum foundations:**")
A("")
bell_q = ['PR#16384','PR#45734','PR#49208','PR#49585','PR#46696','PR#50464']
A(table([(r, bell_items.get(r,{}).get('snippet','')[:110]) for r in bell_q]))
A("")
A("**Other genuine math:** Bell–Chueluecha–Warnke sunflower bound (#41684); Bell–Rogalski noncommutative algebra (#57293, #57227); Bell–Potapov undecidability (#43510, #43464, #39534); weighted Bell/XOR game (#39335).")
A("")
A("**False positives:** Bell–LaPadula computer security (#40533); \"bell-shaped\" immune response (#42263). No Bell-number (OEIS A000110) PRs found — the OEIS-54767/A000110 scan had zero hits.")
A("")
A("## 5. Hankel (49 hits — all genuine math; top picks)")
A("")
hankel_picks = ['PR#48395','PR#45550','PR#46415','PR#44637','PR#42680','PR#39907','PR#39618','PR#42729','PR#48769','PR#47638','PR#51652','PR#53915','PR#55172','PR#57636','PR#45297']
hankel_items = {it['ref']: it for it in ov['keyword_hits']['hankel']['items']}
A(table([(r, hankel_items.get(r,{}).get('snippet','')[:110]) for r in hankel_picks]))
A("")
A("## 6. Jacobson (46 hits — ALL Jacobson radical, ring theory; zero Ted Jacobson hits)")
A("")
jac_picks = ['PR#56149','PR#43280','PR#41439','PR#52992','PR#52113','PR#49699','PR#39354','PR#36930','PR#56093','PR#58509','PR#41465','PR#39906']
jac_items = {it['ref']: it for it in ov['keyword_hits']['jacobson']['items']}
A(table([(r, jac_items.get(r,{}).get('snippet','')[:110]) for r in jac_picks]))
A("")
A("## 7. Bernoulli (253 hits → 9 genuine number-theoretic PRs)")
A("")
A("The bucket is dominated by Bernoulli-trial/probability noise (bandits, Chen–Stein, betting). Genuine number-theoretic Bernoulli PRs:")
A("")
A(table([(it['ref'], it['snippet'][:110]) for it in bern_nt]))
A("")
A("## 8. Schur complement / effective resistance / Delsarte / Leech / kissing")
A("")
for k, label in [('schur_complement','Schur complement'), ('effective_resistance','Effective resistance'), ('delsarte','Delsarte'), ('leech','Leech lattice'), ('kissing','Kissing number')]:
    A(f"### {label}")
    A("")
    A(table([(it['ref'], it['snippet'][:110]) for it in extra[k]]))
    A("")

(ROOT/'HIGH_SIGNAL_PR_SHORTLIST.md').write_text("\n".join(L))
print('shortlist lines:', len(L))
