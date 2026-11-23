"""Recompute author B: report-table and folder rows B01, B03, B11, and B12 existence part.
Run: python3 -I -B tables_B.py <corpus_copy_dir>"""
import json
import os
import re
import sys

ROOT = sys.argv[1] if len(sys.argv) > 1 else "corpus"
OUT = {}
rep = open(os.path.join(ROOT, "torus-knot-analysis", "track-s19b-torus-content-weaving", "TORUS_CONTENT_REPORT.md"), encoding="utf-8").read().split("\n")


def cells(line):
    p = re.split(r"(?<!\\)\|", line.strip())
    return [c.strip() for c in p[1:-1]]


mp = []
for l in rep:
    if l.startswith("| **`MP-"):
        c = cells(l)
        mp.append({"id": re.sub(r"[*`]", "", c[0]), "refs": c[1], "target": c[2],
                   "tier": re.sub(r"[`]", "", c[3]), "disp": re.sub(r"[`]", "", c[4]), "gap": c[5]})
OUT["B11_entries"] = len(mp)
d = {}
t = {}
for e in mp:
    d[e["disp"]] = d.get(e["disp"], 0) + 1
    t[e["tier"]] = t.get(e["tier"], 0) + 1
OUT["B11_dispositions"] = sorted(d.items())
OUT["B11_tiers"] = sorted(t.items())
OUT["B11_ids"] = [e["id"] for e in mp]
# B12 part: entries citing at least one board number, audit id or file name
cite = 0
rows12 = []
for e in mp:
    refs = e["refs"]
    has = bool(re.search(r"#\d+", refs) or re.search(r"AUDIT-\d+", refs) or re.search(r"\.(md|json)", refs) or re.search(r"Track S\d+", refs))
    cite += has
    rows12.append((e["id"], has))
OUT["B12_entries_with_a_cited_item"] = cite

# B03 track folders
names = set()
skip = {"transcripts", "torus-knot-analysis", ".git"}
for dp, dn, fn in os.walk(ROOT):
    rel = os.path.relpath(dp, ROOT)
    top = rel.split(os.sep)[0]
    if top in skip:
        dn[:] = []
        continue
    for x in dn:
        m = re.match(r"^track-(s\d+[a-z]?)(?:-|$)", x)
        if m:
            names.add((m.group(1), os.path.join(rel, x)))
OUT["B03_track_dirs"] = sorted(names)
want = ["s%d" % i for i in range(1, 19)] + ["s4b", "s15b", "s15c", "s15d"]
have = sorted(set(n for n, _ in names))
OUT["B03_wanted_count"] = len(want)
OUT["B03_wanted_missing"] = [w for w in want if w not in have]
OUT["B03_found_extra"] = [h for h in have if h not in want]

# B01 existence
base = {}
for dp, dn, fn in os.walk(ROOT):
    rel = os.path.relpath(dp, ROOT)
    if rel.split(os.sep)[0] in skip:
        dn[:] = []
        continue
    for f in fn:
        base.setdefault(f, []).append(os.path.join(rel, f))
for f in ["LAW1B_CROSS_ORG_SERENDIPITY_ATLAS.md", "BIO_GEOMETRY_REPO_OPERATOR_MAP.md",
          "SILICONCORDAT_ASKA_PHYSICAL_ISSUE_PORTALS.md", "VITRUVIAN1_AND_PROVEN_LEAN_GEMS.md",
          "WEFT_PR_AND_196_GEM_AUDIT.md", "AUDIT_LOG.md", "cross_pollination_graph.json"]:
    OUT["B01_file_" + f] = base.get(f, [])
rounds = {}
for dp, dn, fn in os.walk(os.path.join(ROOT, "expedition")):
    for f in fn:
        m = re.search(r"round(\d+)", dp + "/" + f, re.I)
        if m:
            rounds[int(m.group(1))] = rounds.get(int(m.group(1)), 0) + 1
OUT["B01_round_report_files_by_round"] = sorted(rounds.items())
rr = {}
for dp, dn, fn in os.walk(os.path.join(ROOT, "expedition")):
    for f in fn:
        m = re.match(r"^ROUND(\d+)_.*\.md$", f)
        if m:
            rr.setdefault(int(m.group(1)), []).append(f)
OUT["B01_ROUNDn_md_files"] = sorted((k, sorted(v)) for k, v in rr.items())
posts = [json.loads(l) for l in open(os.path.join(ROOT, "swarm", "board.jsonl"), encoding="utf-8")]
OUT["B01_board_max_seq"] = posts[-1]["seq"]
print(json.dumps(OUT, sort_keys=True, indent=1))
