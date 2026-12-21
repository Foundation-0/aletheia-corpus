#!/usr/bin/env python3
"""Mark LPI-267 VERIFIED / EXP-Q-LPI267 DONE across public metadata ledgers (zero private prose)."""
import json
from pathlib import Path

EXP = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")

# 1. PI_IDEAS_LEDGER.md
ledger_p = EXP / "cartography" / "PI_IDEAS_LEDGER.md"
txt = ledger_p.read_text(encoding="utf-8")
old_pat = "status: `ALIVE`"
idx = txt.rfind("LPI-267")
if idx != -1:
    tail = txt[idx:]
    if "ALIVE" in tail:
        tail = tail.replace("ALIVE", "VERIFIED", 1)
        tail = tail.rstrip() + "\n  - **Verification (2026-12-21T19:29:32Z):** Blinded dual-frontier `LPI-267A/B` (`530,709 + 40,934 = 571,643` exact checks PASS, 3-mode R4 parity, `0` bare asserts, `em=0 en=0`, compiled pure-`Init` Lean 4.36 module `d6f61f9a36ce`; cumulative `1,317,376` exact checks across `LPI-262..267`).\n"
        ledger_p.write_text(txt[:idx] + tail, encoding="utf-8")

# 2. EXPERIMENTATION_QUEUE.md
q_p = EXP / "cartography" / "EXPERIMENTATION_QUEUE.md"
q_lines = q_p.read_text(encoding="utf-8").splitlines()
new_q = []
for ln in q_lines:
    if "EXP-Q-LPI267" in ln and ("QUEUED" in ln or "RUNNING" in ln or "OPEN" in ln):
        ln = ln.replace("QUEUED", "DONE").replace("RUNNING", "DONE").replace("OPEN", "DONE")
    new_q.append(ln)
q_p.write_text("\n".join(new_q) + "\n", encoding="utf-8")

# 3. PI_INBOX.jsonl
inbox_p = EXP / "cartography" / "PI_INBOX.jsonl"
if inbox_p.exists():
    out_lines = []
    for raw in inbox_p.read_text(encoding="utf-8").splitlines():
        if not raw.strip():
            continue
        obj = json.loads(raw)
        if obj.get("id") == "LPI-267":
            obj["status"] = "VERIFIED"
        out_lines.append(json.dumps(obj, ensure_ascii=False))
    inbox_p.write_text("\n".join(out_lines) + "\n", encoding="utf-8")

open_cnt = sum(1 for ln in new_q if ln.startswith("|") and any(s in ln for s in ("QUEUED", "RUNNING", "OPEN")))
print(json.dumps({"status": "OK", "lpi267": "VERIFIED", "exp_q_lpi267": "DONE", "queue_open_or_running": open_cnt}))
