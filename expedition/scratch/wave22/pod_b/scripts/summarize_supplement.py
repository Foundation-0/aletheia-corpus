#!/usr/bin/env python3
import json
import urllib.request
from pathlib import Path

RAW = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/pod_b/raw")
s = json.loads((RAW / "supplement_audit.json").read_text())

lines = []
lines.append("=== HF aspect-ratio-scaling ===")
lines.append(f"models count={len(s['hf_aspect_ratio_scaling']['models'])}: {[m['id'] for m in s['hf_aspect_ratio_scaling']['models']]}")
lines.append(f"datasets count={len(s['hf_aspect_ratio_scaling']['datasets'])}: {[d['id'] for d in s['hf_aspect_ratio_scaling']['datasets']]}")

lines.append("\n=== HF extra authors ===")
for k, v in s["hf_extra_authors"].items():
    lines.append(f"  {k}: count={len(v) if isinstance(v, list) else v} -> {[x.get('id') for x in v[:15]] if isinstance(v, list) else ''}")

lines.append("\n=== keyu-wang-2002/DepthBench branches ===")
lines.append(json.dumps(s["keyu_depthbench_branches"], indent=2))

lines.append("\n=== coe_branches_cmp ===")
lines.append(json.dumps(s["coe_branches_cmp"], indent=2))

lines.append("\n=== frontiercs_number_loop ===")
lines.append(json.dumps(s["frontiercs_number_loop"], indent=2))

lines.append("\n=== flashloop_py_files ===")
lines.append(json.dumps(s["flashloop_py_files"], indent=2))

lines.append("\n=== labs_molt_files (top 50) ===")
lines.append(json.dumps(s["labs_molt_files"][:50], indent=2))

lines.append("\n=== fp4llmt_custom_fp4_bench ===")
lines.append(s["fp4llmt_custom_fp4_bench"][:2000])

lines.append("\n=== loom_dual_axis_carry_py head ===")
lines.append(s["loom_dual_axis_carry_py"][:2500])

lines.append("\n=== loom_attn_res_py ===")
lines.append(s["loom_attn_res_py"][:2500])

# Also fetch abs for 2610.18809 and 2508.02668
for aid in ("2610.18809", "2508.02668"):
    try:
        with urllib.request.urlopen(urllib.request.Request(f"https://arxiv.org/abs/{aid}", headers={"User-Agent": "Mozilla/5.0"}), timeout=15) as r:
            html = r.read().decode("utf-8", errors="replace")
            import re
            t = re.search(r"<title>(.*?)</title>", html, re.S)
            ab = re.search(r'<blockquote class="abstract mathjax">(.*?)</blockquote>', html, re.S)
            lines.append(f"\n=== arXiv:{aid} ===\nTitle: {t.group(1).strip() if t else ''}\nAbs: {re.sub('<[^>]+>', ' ', ab.group(1)).strip() if ab else ''}")
    except Exception as e:
        lines.append(f"\n=== arXiv:{aid} ERROR === {e}")

(RAW / "supplement_summary.txt").write_text("\n".join(lines))
print(f"Wrote supplement_summary.txt ({len(lines)} sections)")
