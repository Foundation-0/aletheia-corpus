import json, re
from pathlib import Path
from collections import defaultdict

ROOT = Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean')
WORK = ROOT / 'work'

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

def snippet(text, pos, radius=100):
    s = max(0, pos-radius); e = min(len(text), pos+radius)
    return re.sub(r"\s+"," ", text[s:e]).strip()

PATTERNS = {
  # "Erdos Problem 477" / "Erdős problem #77" / "Erdos problems 5, 9"
  'problem_word': re.compile(r"erd[őo]s[\s-]*problems?[^\dA-Za-z]{0,12}#?(\d{1,4})\b", re.IGNORECASE),
  # code identifier ErdosProblem1026Wanted
  'identifier': re.compile(r"ErdosProblem(\d{1,4})"),
  # erdosproblems.com/N
  'website': re.compile(r"erdosproblems\.com/(?:problems/)?(\d{1,4})", re.IGNORECASE),
  # "Problems **5, 9, 10, 11**" list style
  'problem_list': re.compile(r"problems?\s*\*+\s*((?:\d{1,4}(?:\s*[,,&;]\s*|\s+and\s+)?)+)\*+", re.IGNORECASE),
}

def genuine(num):
    if num == 198: return False
    if 1900 <= num <= 2099: return False
    if num > 1500: return False
    return True

hits = defaultdict(lambda: defaultdict(list))  # ref -> pattern -> [(num, snippet)]
for source, ref, title, text in iter_texts():
    for pname, rx in PATTERNS.items():
        for m in rx.finditer(text):
            if pname == 'problem_list':
                nums = [int(x) for x in re.findall(r"\d{1,4}", m.group(1))]
            else:
                nums = [int(m.group(1))]
            for num in nums:
                if genuine(num):
                    hits[ref][pname].append((num, snippet(text, m.start())))

out = []
for ref, pats in hits.items():
    allnums = sorted(set(n for v in pats.values() for n,_ in v))
    # strongest pattern wins for snippet
    order = ['identifier','website','problem_word','problem_list']
    snip = None
    for p in order:
        if pats.get(p):
            snip = pats[p][0][1]; break
    out.append({'ref': ref, 'numbers': allnums, 'patterns': {k: sorted(set(n for n,_ in v)) for k,v in pats.items()}, 'snippet': snip})
out.sort(key=lambda x: (-len(x['numbers']), x['ref']))
json.dump(out, open(WORK/'erdos_genuine2.json','w'), indent=1)
print('PRs with genuine Erdős problem refs:', len(out))
for e in out:
    print(e['ref'], e['numbers'], list(e['patterns'].keys()))
