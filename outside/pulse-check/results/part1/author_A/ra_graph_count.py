"""Author A: graph counts for B02 and B04. Only counts leave."""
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
root, report = sys.argv[1], sys.argv[2]
d = json.loads(open(os.path.join(root, "expedition/symbiosis/cartography/cross_pollination_graph.json"), "rb").read().decode("utf-8"), object_pairs_hook=hook)
nodes, edges = d["nodes"], d["edges"]
ids = [n["id"] for n in nodes]
idset = set(ids)
out = {"dup_keys": False, "nodes": len(nodes), "edges": len(edges), "unique_node_ids": len(idset),
       "unique_edge_ids": len(set(e["id"] for e in edges)),
       "edges_round2_ready": sum(1 for e in edges if e.get("status") == "round2_ready"),
       "edges_bad_endpoint": sum(1 for e in edges if e["source"] not in idset or e["target"] not in idset)}
sc = Counter(e.get("status") for e in edges)
out["status_counts"] = {k: v for k, v in sc.items() if isinstance(k, str) and re.match(r"^[a-z0-9_]{1,30}$", k)}
rows = {}
for l in open(report, encoding="utf-8"):
    m = re.match(r"\| \*\*`(SEAM-\d)`\* ?\*? ?\| (.*)$", l)
    if m:
        cells = [c.strip() for c in m.group(2).split("|")]
        rows[m.group(1)] = cells
def tokens(cell):
    toks = set(re.findall(r"\bS\d+[a-z]*\b", cell))
    for b in re.findall(r"`([^`]+)`", cell):
        b = re.sub(r"#.*$", "", b)
        if "{" in b or "(" in b or " " in b:
            continue
        toks.add(b)
    return toks
def segs(i):
    return set(s for s in re.split(r"[/:#@ ]", i.lower()) if s)
def match(node_id, tok):
    a = node_id.lower(); t = tok.lower(); last = t.split("/")[-1]
    return a == t or a == last or t in segs(a) or last in segs(a)
res = {}
for sname in ("SEAM-1", "SEAM-2", "SEAM-3", "SEAM-4"):
    cell = rows[sname][4] if sname in rows and len(rows[sname]) > 4 else ""
    toks = sorted(tokens(cell))
    mt = {i: [t for t in toks if match(i, t)] for i in ids}
    matched = [i for i in ids if mt[i]]
    both = 0; touch = 0
    for e in edges:
        a, b = e["source"], e["target"]
        if mt.get(a) or mt.get(b):
            touch += 1
        if mt.get(a) and mt.get(b) and not (len(mt[a]) == 1 and mt[a] == mt[b]):
            both += 1
    res[sname] = {"n_tokens": len(toks), "matched_nodes": len(matched), "edges_both_ends_matched_diff_tokens": both, "edges_touching_matched": touch}
out["B04"] = res
print(json.dumps(out, sort_keys=True, indent=1))
