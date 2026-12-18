#!/usr/bin/env python3
import hashlib
import json
from pathlib import Path

OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/full_run")
rep_p = OUT / "TOMOGRAPHY_DISCOVERY_REPORT.json"
aud_p = OUT / "AUDIT_RESULT.json"
rep = json.loads(rep_p.read_text())
aud = json.loads(aud_p.read_text())

lines = []
lines.append(f"REPORT_SHA256: {hashlib.sha256(rep_p.read_bytes()).hexdigest()}")
lines.append(f"AUDIT_REPORT_SHA: {aud.get('report_sha256')} ALL_PASSED={aud.get('all_gates_passed')}")
for k, v in aud.get("gates", {}).items():
    passed = v.get("passed")
    extra = {ek: ev for ek, ev in v.items() if ek != "passed"}
    s = json.dumps(extra, default=str)
    if len(s) > 220:
        s = s[:220] + "..."
    lines.append(f"GATE {k}: passed={passed} | {s}")

lines.append("--- REPORT KEYS ---")
lines.append("top_keys=" + ",".join(sorted(rep.keys())))
scans = rep.get("scans", {})
lines.append("scan_keys=" + ",".join(sorted(scans.keys())))

# Print concise real findings for each scan
if "expert_census" in scans:
    ec = scans["expert_census"]
    lines.append("SCAN1_KEYS=" + ",".join(sorted(ec.keys())))
    for split in ["discovery", "validation", "summary", "router_alignment", "overall"]:
        if split in ec:
            lines.append(f"  S1.{split}: {json.dumps(ec[split], default=str)[:200]}")

if "vocabulary_xray" in scans:
    vx = scans["vocabulary_xray"]
    lines.append("SCAN2_KEYS=" + ",".join(sorted(vx.keys())))
    for k in ["embed_tokens", "lm_head", "summary", "bucket_tests", "top50_embed", "top_tokens"]:
        if k in vx:
            lines.append(f"  S2.{k}: {json.dumps(vx[k], default=str)[:200]}")

if "vision_audit" in scans:
    va = scans["vision_audit"]
    lines.append("SCAN3_KEYS=" + ",".join(sorted(va.keys())))
    for k in ["group_summary", "summary", "groups"]:
        if k in va:
            lines.append(f"  S3.{k}: {json.dumps(va[k], default=str)[:200]}")

if "llm_core" in scans:
    lc = scans["llm_core"]
    lines.append("SCAN4_KEYS=" + ",".join(sorted(lc.keys())))
    for k in ["laws", "law_checks", "summary", "resolvent", "pc_wsc"]:
        if k in lc:
            lines.append(f"  S4.{k}: {json.dumps(lc[k], default=str)[:220]}")

if "hadamard_tail" in scans:
    ht = scans["hadamard_tail"]
    lines.append("SCAN5_KEYS=" + ",".join(sorted(ht.keys())))
    lines.append(f"  S5: {json.dumps(ht, default=str)[:220]}")

(OUT / "G3_G5_DIAGNOSIS.txt").write_text("\n".join(lines) + "\n")
print("\n".join(lines[:35]))
