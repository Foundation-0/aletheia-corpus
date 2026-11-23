"""Author B, section 4.5 graph count script (rows B02, B04). Counts only leave it.
Seam names: plan 5.2 rule applied to the coupled-veins column of the S19b table row for SEAM-k:
  tokens S<digits><lowercase>* ; backticked repository or study names with a trailing '#' part removed.
Node matches a name: variant id-only (case-insensitive substring of node id; S tokens by word boundary)
                     variant any-field (any string value of the node).
Seam edge count: edges whose two endpoints are matched nodes of two DIFFERENT names of that seam
                 (variant incident: edges with at least one endpoint matched by any name of the seam).
Run: python3 -I -B graph_count_B.py <corpus_copy_dir>"""
import json, os, re, sys
ROOT = sys.argv[1]
gp = os.path.join(ROOT, "expedition", "symbiosis", "cartography", "cross_pollination_graph.json")
raw = open(gp, "rb").read().decode("utf-8")
BIO = re.compile(r"(?i)\b(cancer\w*|tumou?r\w*|oncolog\w*|carcinoma\w*|chemotherap\w*|tcga|oncotree|pembrolizumab|glioma|melanoma|leukemi\w*|lymphoma)\b")
if len(BIO.findall(raw)) / (len(raw.encode()) / 1e6) >= 3.0:
    print(json.dumps({"STOP_path_only": gp}))
    sys.exit(0)
dups = []
def hook(pairs):
    s = set()
    for k, _ in pairs:
        if k in s:
            dups.append(k)
        s.add(k)
    return dict(pairs)
g = json.loads(raw, object_pairs_hook=hook)
nodes, edges = g["nodes"], g["edges"]
out = {"nodes": len(nodes), "edges": len(edges), "duplicate_keys": len(dups)}
sc = {}
for e in edges:
    sc[e.get("status")] = sc.get(e.get("status"), 0) + 1
out["edge_status_counts"] = {k: v for k, v in sc.items() if isinstance(k, str) and re.match(r"^[A-Za-z0-9_]{1,30}$", k)}
kc = {}
for n in nodes:
    kc[n.get("kind")] = kc.get(n.get("kind"), 0) + 1
out["node_kind_counts"] = {k: v for k, v in kc.items() if isinstance(k, str) and re.match(r"^[A-Za-z0-9_]{1,30}$", k)}
ids = [n["id"] for n in nodes]
out["unique_node_ids"] = len(set(ids))
out["edges_with_unknown_endpoint"] = sum(1 for e in edges if e["source"] not in set(ids) or e["target"] not in set(ids))
out["edges_self_loop"] = sum(1 for e in edges if e["source"] == e["target"])
# seam names
rep = open(os.path.join(ROOT, "torus-knot-analysis", "track-s19b-torus-content-weaving", "TORUS_CONTENT_REPORT.md"), encoding="utf-8").read().split("\n")
def cells(l):
    p = re.split(r"(?<!\\)\|", l.strip())
    return [c.strip() for c in p[1:-1]]
seams = {}
for l in rep:
    for k in range(1, 5):
        if l.startswith("| **`SEAM-%d`**" % k):
            c = cells(l)
            col = c[5]
            names = []
            for m in re.finditer(r"`([^`]+)`", col):
                inner = m.group(1)
                inner = inner.split("#")[0]
                for part in re.split(r"[{},]", inner):
                    pass
                names.append(inner.strip())
            for m in re.finditer(r"\bS\d+[a-z]*\b", col):
                names.append(m.group(0))
            seams["SEAM-%d" % k] = sorted(set(n for n in names if n))
out["seam_name_counts"] = {k: len(v) for k, v in seams.items()}
def node_match(n, name, mode):
    texts = [str(n.get("id", ""))] if mode == "id" else [v for v in n.values() if isinstance(v, str)]
    if re.match(r"^S\d+[a-z]*$", name):
        pat = re.compile(r"(?i)(^|[^A-Za-z0-9])" + re.escape(name) + r"($|[^A-Za-z0-9])")
        return any(pat.search(t) for t in texts)
    return any(name.lower() in t.lower() for t in texts)
res = {}
for mode in ("id", "any"):
    for sname, names in seams.items():
        sets = []
        for nm in names:
            sets.append(set(n["id"] for n in nodes if node_match(n, nm, mode)))
        matched_names = sum(1 for s in sets if s)
        allm = set().union(*sets) if sets else set()
        between = 0
        incident = 0
        for e in edges:
            a, b = e["source"], e["target"]
            if a in allm or b in allm:
                incident += 1
            ia = [i for i, s in enumerate(sets) if a in s]
            ib = [i for i, s in enumerate(sets) if b in s]
            if any(i != j for i in ia for j in ib):
                between += 1
        res["%s|%s" % (mode, sname)] = {"names": len(names), "names_with_a_node": matched_names,
                                        "matched_nodes": len(allm), "edges_between_names": between,
                                        "edges_incident": incident}
out["seams"] = res
print(json.dumps(out, sort_keys=True))
