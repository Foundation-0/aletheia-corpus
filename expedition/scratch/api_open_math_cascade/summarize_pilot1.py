import json
from pathlib import Path

d = Path.home() / "Projects" / "expedition" / "scratch" / "api_open_math_cascade"
s2 = json.loads((d / "STAGE2_ORACLE_RESULTS.json").read_text()) if (d / "STAGE2_ORACLE_RESULTS.json").exists() else {}
s3 = json.loads((d / "STAGE3_OPUS_SYNTHESIS.json").read_text())
print("S2_KEYS:", sorted(s2.keys())[:10], "S3_KEYS:", sorted(s3.keys()))
if "counts" in s2:
    print("S2_COUNTS:", s2["counts"])
for idx, item in enumerate(s3.get("reverified_identities", []), 1):
    print(f"ID#{idx}: target={item.get('target_id') or item.get('id')} verdict={item.get('verdict')} expr={str(item.get('python_oracle_expr') or item.get('formula') or '')[:110]}")
for idx, req in enumerate(s3.get("requests", []), 1):
    res = req.get("parsed") or {}
    title = res.get("title") or res.get("claim_title") or req.get("custom_id") or f"req{idx}"
    verdict = res.get("verdict") or res.get("status") or req.get("verdict") or ""
    stmt = str(res.get("statement") or res.get("theorem_statement") or res.get("summary") or "")[:110]
    print(f"SYN#{idx} [{title}] {verdict}: {stmt}")
