import json, re
from pathlib import Path
from collections import defaultdict
ROOT = Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean')
WORK = ROOT/'work'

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

BERN = re.compile(r'\bbernoulli\b', re.I)
NTCTX = re.compile(r'bernoulli (number|polynomial)|faulhaber|euler.{0,3}maclaurin|ramanujan|siegel|zeta|apot|apery|apéry|irrationality|genus|class number|cyclotomic|power sum|touchard|delay differential|periodic bernoulli|bernoulli series|bernoulli values|bernoulli differences|bernoulli helpers|bernoulli generating|bernoulli sum|bernoulli formula', re.I)

hits = {}
for source, ref, title, text in iter_texts():
    for m in BERN.finditer(text):
        window = text[max(0,m.start()-200):m.end()+200]
        if NTCTX.search(window):
            if ref not in hits:
                hits[ref] = {'source':source,'ref':ref,'title':title,'snippet':snippet(text,m.start())}
items = list(hits.values())
json.dump(items, open(WORK/'scan_bernoulli_nt.json','w'), indent=1)
print('bernoulli NT:', len(items))
for it in items:
    print('  ', it['ref'], '|', it['title'][:75], '|', it['snippet'][:100])
