#!/usr/bin/env python3
"""Extract high-signal PR shortlist data from portal_atlas_lean raw JSONs."""
import json, re
from pathlib import Path
from collections import defaultdict

ROOT = Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean')
WORK = ROOT / 'work'

# ---------- PR index: number -> {title, user, state} ----------
pr_index = {}
def add_prs(prs, source):
    for p in prs:
        n = p.get('number')
        if n is None: continue
        n = int(n)
        if n not in pr_index or source == 'deep_dive':
            pr_index[n] = {
                'number': n,
                'title': p.get('title') or '',
                'user': p.get('user') if isinstance(p.get('user'), str) else (p.get('user') or {}).get('login', '') if isinstance(p.get('user'), dict) else '',
                'state': p.get('state') or '',
                'source': source,
            }

add_prs(json.loads((ROOT/'open_prs.json').read_text()), 'open_pr')
add_prs(json.loads((ROOT/'merged_prs.json').read_text()), 'closed_sample_pr')
for f in sorted((ROOT/'deep_dive').glob('pr_*.json')):
    add_prs([json.loads(f.read_text())], 'deep_dive')
json.dump(pr_index, open(WORK/'pr_index.json','w'))
print('pr_index:', len(pr_index))

# ---------- text iterator over all sources ----------
def iter_texts():
    for fname, source in (("open_prs.json","open_pr"),("merged_prs.json","closed_sample_pr")):
        for pr in json.loads((ROOT/fname).read_text()):
            head = pr.get("head") or {}
            labels = " ".join(l.get("name","") if isinstance(l,dict) else str(l) for l in (pr.get("labels") or []))
            text = "\n".join(str(x) for x in (pr.get("title"), pr.get("body"), head.get("ref") if isinstance(head,dict) else head, labels) if x)
            yield source, f"PR#{pr.get('number')}", pr.get("title") or "", text
    for f in sorted((ROOT/'deep_dive').glob('pr_*.json')):
        d = json.loads(f.read_text())
        parts = [d.get("title"), d.get("body")]
        for fl in d.get("files") or []:
            parts.append(fl.get("filename")); parts.append(fl.get("patch"))
        yield "deep_dive", f"PR#{d.get('number')}", d.get("title") or "", "\n".join(str(p) for p in parts if p)

def snippet(text, pos, radius=110):
    s = max(0, pos-radius); e = min(len(text), pos+radius)
    return re.sub(r"\s+"," ", text[s:e]).strip()

# ---------- small buckets from overlaps file ----------
ov = json.loads((ROOT/'overlaps_and_alerts.json').read_text())
small_keys = ['ecdlp','H4','faulhaber','fejer_riesz','cerny','kerr','lattice_gaussian']
small = {}
for k in small_keys:
    seen = {}
    for it in ov['keyword_hits'][k]['items']:
        ref = it['ref']
        if ref not in seen:
            seen[ref] = it
    small[k] = list(seen.values())
json.dump(small, open(WORK/'small_buckets.json','w'), indent=1)
for k in small_keys:
    print(k, len(small[k]))

# ---------- Erdős genuine problem PRs ----------
# Erdős problem numbers on erdosproblems.com run ~1..1500. Filter out:
#  - 198 (Annals volume citation noise, x60)
#  - 4-digit years (1900-2099) and other noise ints
ERDOS_RE = re.compile(r"erd[őo]s", re.IGNORECASE)
NUM_RE = re.compile(r"#?(\d{1,5})")
def genuine_erdos(num):
    if num == 198: return False
    if 1900 <= num <= 2099: return False  # years
    if num > 1500: return False            # out of erdosproblems range / noise
    return True

erdos_hits = defaultdict(list)  # pr -> list of (num, snippet)
for source, ref, title, text in iter_texts():
    for m in ERDOS_RE.finditer(text):
        window = text[m.end():m.end()+60]
        nm = NUM_RE.search(window)
        if not nm: continue
        num = int(nm.group(1))
        if genuine_erdos(num):
            erdos_hits[ref].append((num, snippet(text, m.start())))

erdos_out = []
for ref, hits in erdos_hits.items():
    nums = sorted(set(h[0] for h in hits))
    erdos_out.append({'ref': ref, 'numbers': nums,
                      'snippet': hits[0][1], 'n_mentions': len(hits)})
# sort by number of distinct genuine problem refs
erdos_out.sort(key=lambda x: (-len(x['numbers']), -x['n_mentions']))
json.dump(erdos_out, open(WORK/'erdos_genuine.json','w'), indent=1)
print('erdos genuine PRs:', len(erdos_out))
for e in erdos_out[:40]:
    print(' ', e['ref'], e['numbers'])

# ---------- extra keywords not in overlaps scan ----------
EXTRA = {
    'schur_complement': re.compile(r"schur\s+complement", re.IGNORECASE),
    'effective_resistance': re.compile(r"effective\s+resistance", re.IGNORECASE),
    'delsarte': re.compile(r"delsarte", re.IGNORECASE),
    'leech': re.compile(r"\bleech\b", re.IGNORECASE),
    'kissing': re.compile(r"kissing", re.IGNORECASE),
}
extra = defaultdict(list)
for source, ref, title, text in iter_texts():
    for kw, rx in EXTRA.items():
        for m in rx.finditer(text):
            extra[kw].append({'source': source, 'ref': ref, 'title': title,
                              'snippet': snippet(text, m.start())})
# dedupe by ref per keyword
for kw in extra:
    seen = {}
    for it in extra[kw]:
        seen.setdefault(it['ref'], it)
    extra[kw] = list(seen.values())
json.dump(extra, open(WORK/'extra_keywords.json','w'), indent=1)
for kw in EXTRA:
    print(kw, len(extra[kw]))
