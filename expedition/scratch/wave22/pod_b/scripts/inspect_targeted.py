#!/usr/bin/env python3
import json
from pathlib import Path

RAW = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/pod_b/raw")
d = json.loads((RAW / "sop9_hf_targeted.json").read_text())

lines = []
lines.append("=== GQL HIGHLIGHTS (non-default branches / open PRs / key repos) ===")
for owner, items in d["gql_highlights"].items():
    lines.append(f"-- {owner} ({len(items)} highlighted repos) --")
    for r in items:
        if r["non_default_branches"] or r["open_prs"] or r["closed_prs_total"] or r["issues_total"] or r["stars"] > 20:
            lines.append(f"  {r['repo']} [def={r['default_branch']} stars={r['stars']} lic={r['license']} fork={r['isFork']}] non_def={r['non_default_branches']} openPRs={r['open_prs']} closedPRs={r['closed_prs_total']} issues={r['issues_total']}")

lines.append("\n=== LABS-MOLT ===")
lines.append(json.dumps(d.get("labs_molt_meta"), indent=2)[:1200])
lines.append("branches: " + json.dumps(d.get("labs_molt_branches"))[:600])
lines.append("tree: " + json.dumps(d.get("labs_molt_tree"))[:1200])

lines.append("\n=== FP4LLMT custom_fp4 COMPARE ===")
c = d.get("fp4llmt_custom_fp4_cmp", {})
if isinstance(c, dict) and "commits" in c:
    lines.append(f"ahead_by={c.get('ahead_by')} behind_by={c.get('behind_by')}")
    for cm in c.get("commits", []):
        lines.append("  commit: " + cm["commit"]["message"].splitlines()[0])
    for fl in c.get("files", [])[:30]:
        lines.append("  file: " + fl["filename"] + f" (+{fl.get('additions')}/-{fl.get('deletions')})")
else:
    lines.append(str(c)[:600])

lines.append("\n=== DEPTHBENCH BRANCHES ===")
lines.append(json.dumps(d.get("depthbench_branches"), indent=2))

lines.append("\n=== SHIWEI SITE codex/add-research-blog ===")
lines.append(json.dumps(d.get("shiwei_site_codex_cmp"), indent=2))

lines.append("\n=== COE ===")
lines.append("branches: " + json.dumps([x.get("name") for x in d.get("coe_branches", [])] if isinstance(d.get("coe_branches"), list) else d.get("coe_branches")))
lines.append(str(d.get("coe_readme", ""))[:1500])

lines.append("\n=== INFILOOP-INFER / LOOM / FLASHLOOP / LLM-MERGE-LOOP / SUPER-OUTLIER-DLM ===")
for k in ("infiloop_infer_meta", "loom_meta", "flashloop_meta", "llm_merge_loop", "super_outlier_dlm", "frontier_cs_loop_cmp", "meanflow_loopdit_cmp", "moda_prs", "moda_branches"):
    lines.append(f"-- {k} --")
    lines.append(json.dumps(d.get(k), indent=2)[:2500])

lines.append("\n=== MARIN-PLI BRANCHES ===")
mb = d.get("marin_pli_branches", [])
lines.append(json.dumps([x.get("name") for x in mb] if isinstance(mb, list) else mb))
lines.append("loom_py_files: " + json.dumps(d.get("loom_py_files")))

lines.append("\n=== HF CARDS ===")
for sec in ("models", "datasets"):
    lines.append(f"-- {sec} --")
    for k, v in d["hf_cards"][sec].items():
        info = v["info"] if isinstance(v["info"], dict) else {}
        lines.append(f"  {k}: status={v['readme_status']} dl={info.get('downloads')} likes={info.get('likes')} sha={info.get('sha')} tags={info.get('tags')}")
        if v.get("readme"):
            lines.append("    README[0:500]: " + v["readme"][:500].replace("\n", " | "))

lines.append("\n=== HF SEARCHES ===")
for k, v in d["hf_cards"]["searches"].items():
    lines.append(f"  {k}: {json.dumps(v)[:600]}")

(RAW / "sop9_hf_summary.txt").write_text("\n".join(lines))

# Write exact source files for reading cleanly
code_txt = []
code_txt.append("=== Sparse_Topology_Distance/sparse_topology_distance.py ===\n" + d["sparse_topology_distance_py"])
code_txt.append("\n=== InfiLoop/sudoku/model.py ===\n" + d["infiloop_model_py"])
code_txt.append("\n=== InfiLoop/sudoku/run.py ===\n" + d["infiloop_run_py"])
code_txt.append("\n=== AgenticPPL/agenticppl/measure.py ===\n" + d["agenticppl_code"]["measure.py"])
code_txt.append("\n=== AgenticPPL/agenticppl/data.py ===\n" + d["agenticppl_code"]["data.py"])
(RAW / "extracted_key_code.txt").write_text("\n".join(code_txt))

d4 = json.loads((RAW / "crawl_depth4.json").read_text())
d4_lines = [f"{x.get('status')} | bytes={x.get('bytes')} | {x.get('url')} | title={x.get('title','')[:60]}" for x in d4]
(RAW / "crawl4_summary.txt").write_text("\n".join(d4_lines))
print(f"Wrote summary ({len(lines)} lines), code ({len(code_txt)} blocks), depth4 ({len(d4_lines)} urls)")
