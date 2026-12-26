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

RX = {
 'supercongruence': re.compile(r'supercongruence', re.I),
 'volkenborn': re.compile(r'volkenborn', re.I),
 'kummer': re.compile(r'\bkummer\b', re.I),
}
out = defaultdict(dict)
for source, ref, title, text in iter_texts():
    for kw, rx in RX.items():
        for m in rx.finditer(text):
            if ref not in out[kw]:
                out[kw][ref] = {'source':source,'ref':ref,'title':title,'snippet':snippet(text,m.start())}
for kw in RX:
    items = list(out[kw].values())
    json.dump(items, open(WORK/f'scan_{kw}.json','w'), indent=1)
    print(kw, len(items))
    for it in items[:30]:
        print('  ', it['ref'], '|', it['title'][:70], '|', it['snippet'][:100])
