#!/usr/bin/env python3
"""Summarize round2_batch{1,2}.json into a compact per-case table."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
rows = []
for b in (1, 2):
    p = HERE / f"round2_batch{b}.json"
    if p.is_file():
        rows.extend(json.loads(p.read_text(encoding="utf-8")))
print(f"TOTAL={len(rows)}")
for r in rows:
    if r["build"] != "OK":
        print(f"{r['case']:24s} BUILD_FAIL {r['log'][-300:].replace(chr(10), ' | ')}")
        continue
    codes = sorted({f[0] for f in r.get("i3_findings", [])})
    print(f"{r['case']:24s} build=OK claims={r['i3_report']['claims']} "
          f"findings={codes} gen={r['generate']['passed']}/{r['generate']['codes']} "
          f"ver={r['verify']['passed']}/{r['verify']['codes']} "
          f"policy={r['verify'].get('i3_policy')} secs={r.get('seconds')}")
