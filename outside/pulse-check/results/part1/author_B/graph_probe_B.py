"""Author B, section 4.5 graph probe. Counts only: size, oncology keyword density, duplicate keys,
structure (key names matching ^[a-z_0-9]{1,24}$ with counts), small-label value counts. No node text printed.
Run: python3 -I -B graph_probe_B.py <corpus_copy_dir>"""
import json, os, re, sys
ROOT = sys.argv[1]
p = os.path.join(ROOT, "expedition", "symbiosis", "cartography", "cross_pollination_graph.json")
raw = open(p, "rb").read()
t = raw.decode("utf-8")
BIO = re.compile(r"(?i)\b(cancer\w*|tumou?r\w*|oncolog\w*|carcinoma\w*|chemotherap\w*|tcga|oncotree|pembrolizumab|glioma|melanoma|leukemi\w*|lymphoma)\b")
hits = len(BIO.findall(t))
dens = hits / (len(raw) / 1e6)
if dens >= 3.0:
    print(json.dumps({"STOP_path_only": p, "bio_hits": hits}))
    sys.exit(0)
dups = []
def hook(pairs):
    seen = set()
    for k, _ in pairs:
        if k in seen:
            dups.append(1)
        seen.add(k)
    return dict(pairs)
d = json.loads(t, object_pairs_hook=hook)
out = {"bytes": len(raw), "bio_hits": hits, "duplicate_key_events": len(dups), "type": type(d).__name__}
SAFE = re.compile(r"^[a-z_0-9]{1,24}$")
def shape(o):
    if isinstance(o, dict):
        return {"dict": len(o), "keys": {k: shape(v) for k, v in list(o.items())[:40] if SAFE.match(k)}} if len(o) < 40 else {"dict": len(o)}
    if isinstance(o, list):
        return {"list": len(o), "first": shape(o[0]) if o else None}
    return type(o).__name__
out["shape"] = shape(d)
print(json.dumps(out, sort_keys=True))
