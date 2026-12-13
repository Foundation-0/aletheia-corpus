"""Author A: graph file schema probe. Key names, types and counts only; never values."""
import json, re, sys, os
from collections import Counter
class Dup(Exception):
    pass
def hook(pairs):
    seen = set()
    for k, _ in pairs:
        if k in seen:
            raise Dup(k)
        seen.add(k)
    return dict(pairs)
p = os.path.join(sys.argv[1], "expedition/symbiosis/cartography/cross_pollination_graph.json")
raw = open(p, "rb").read()
bio = len(re.findall(rb"(?i)oncolog|tumou?r|carcinoma|chemotherap|biomedical|clinical trial|cancer", raw))
print("bytes", len(raw), "bio_pattern_matches", bio)
try:
    d = json.loads(raw.decode("utf-8"), object_pairs_hook=hook)
except Dup:
    print("DUPLICATE_KEY_REJECTED")
    sys.exit(0)
def shape(x, depth=0, name="root"):
    if isinstance(x, dict):
        print("  " * depth + name, "dict", len(x))
        if depth < 2:
            for k, v in x.items():
                if isinstance(v, (dict, list)):
                    shape(v, depth + 1, "key:" + k if len(x) < 40 else "key:*")
                else:
                    print("  " * (depth + 1) + "key:" + (k if len(x) < 40 else "*"), type(v).__name__)
    elif isinstance(x, list):
        kinds = Counter(type(i).__name__ for i in x)
        print("  " * depth + name, "list", len(x), dict(kinds))
        if x and isinstance(x[0], dict):
            kc = Counter(k for i in x if isinstance(i, dict) for k in i)
            print("  " * (depth + 1) + "item keys:", dict(kc))
shape(d)
