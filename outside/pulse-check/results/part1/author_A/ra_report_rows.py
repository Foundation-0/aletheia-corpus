"""Author A: B01, B03, B11, B12 (existence part). Usage: <corpus_copy_root>. No bare assert."""
import json
import os
import re
import sys

ROOT = sys.argv[1]
out = {}
dirs = {}
for dp, dn, fn in os.walk(ROOT):
    if "/.git" in dp:
        continue
    for d in dn:
        if re.match(r"track-s\d+[a-z]*(-|$)", d):
            m = re.match(r"(track-s\d+[a-z]*)(-|$)", d)
            dirs.setdefault(m.group(1), []).append(os.path.relpath(os.path.join(dp, d), ROOT))
out["B03_unique_track_ids"] = sorted(dirs.keys(), key=lambda s: (int(re.search(r"\d+", s).group(0)), s))
out["B03_count"] = len(dirs)
out["B03_expected_names"] = ["track-s%d" % i for i in range(1, 19)] + ["track-s4b", "track-s15b", "track-s15c", "track-s15d"]
out["B03_missing_vs_report_list"] = sorted(set(out["B03_expected_names"]) - set(dirs))
out["B03_extra_vs_report_list"] = sorted(set(dirs) - set(out["B03_expected_names"]))
# B01
rows = [json.loads(l) for l in open(os.path.join(ROOT, "swarm/board.jsonl"), encoding="utf-8")]
out["B01_board_last_seq"] = rows[-1]["seq"]
out["B01_board_has_seq_1033"] = any(r["seq"] == 1033 for r in rows)
names = []
for dp, dn, fn in os.walk(ROOT):
    if "/.git" in dp:
        continue
    for f in fn:
        names.append(f)
out["B01_round_reports"] = sorted(set(int(m.group(1)) for f in names for m in [re.match(r"ROUND(\d+)", f)] if m))
for pf in ("LAW1B_CROSS_ORG_SERENDIPITY_ATLAS.md", "BIO_GEOMETRY_REPO_OPERATOR_MAP.md", "SILICONCORDAT_ASKA_PHYSICAL_ISSUE_PORTALS.md",
           "VITRUVIAN1_AND_PROVEN_LEAN_GEMS.md", "WEFT_PR_AND_196_GEM_AUDIT.md"):
    out["B01_portal_file_" + pf] = pf in names
out["B01_graph_present"] = "cross_pollination_graph.json" in names
out["B01_ledger_present"] = "AUDIT_LOG.md" in names
# B11 / B12
rep = open(os.path.join(ROOT, "torus-knot-analysis/track-s19b-torus-content-weaving/TORUS_CONTENT_REPORT.md"), encoding="utf-8").read().split("\n")
mp = []
for l in rep:
    m = re.match(r"\| \*\*`(MP-\d\d)`\*\* \| (.*)$", l)
    if m:
        cells = [c.strip() for c in re.split(r"(?<!\\)\|", m.group(2))]
        mp.append({"id": m.group(1), "origin": cells[0], "target": cells[1], "tier": cells[2].strip("`"), "disp": cells[3].strip("`")})
out["B11_entries"] = len(mp)
out["B11_dispositions"] = {k: sum(1 for x in mp if x["disp"] == k) for k in sorted(set(x["disp"] for x in mp))}
out["B11_tiers"] = {k: sum(1 for x in mp if x["tier"] == k) for k in sorted(set(x["tier"] for x in mp))}
# B12 existence checks of cited references
ledger = open(os.path.join(ROOT, "expedition/verification/AUDIT_LOG.md"), encoding="utf-8").read()
maxseq = rows[-1]["seq"]
chk = []
for x in mp:
    refs = x["origin"]
    posts = [int(p) for p in re.findall(r"#(\d+)", refs)]
    audits = re.findall(r"AUDIT-[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*", refs)
    files = re.findall(r"`?([A-Z0-9_]+\.md|cross_pollination_graph\.json)`?", refs)
    chk.append({"id": x["id"], "posts_cited": len(posts), "posts_exist": sum(1 for p in posts if 1 <= p <= maxseq),
                "audits_cited": len(set(audits)), "audits_in_ledger": sum(1 for a in set(audits) if a in ledger),
                "files_cited": len(set(files)), "files_present": sum(1 for f in set(files) if f in names)})
out["B12_reference_existence"] = chk
out["B12_entries_with_any_missing_reference"] = [c["id"] for c in chk if c["posts_cited"] != c["posts_exist"] or c["audits_cited"] != c["audits_in_ledger"] or c["files_cited"] != c["files_present"]]
sys.stdout.write(json.dumps(out, sort_keys=True, indent=1) + "\n")
