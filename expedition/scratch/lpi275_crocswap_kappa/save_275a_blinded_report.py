import json
from pathlib import Path

logp = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi275_crocswap_kappa/blinded_audit_qwen4max.jsonl")
outp = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/LPI275A_BLINDED_AUDIT_QWEN4MAX.md")
outp.parent.mkdir(parents=True, exist_ok=True)
texts = []
for line in logp.read_text(encoding="utf-8", errors="replace").splitlines():
    try:
        o = json.loads(line)
    except Exception:
        continue
    if o.get("type") == "result" and isinstance(o.get("result"), str):
        texts.append(o["result"])
    elif o.get("type") == "assistant":
        for c in o.get("message", {}).get("content", []):
            if c.get("type") == "text" and c.get("text"):
                texts.append(c["text"])
final_txt = texts[-1] if texts else "MISSING"
outp.write_text("# LPI-275A Blinded Cross-Family Audit (`qwen/qwen4-max`)\n\n" + final_txt + "\n", encoding="utf-8")

audit = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md")
with audit.open("a", encoding="utf-8") as f:
    f.write("\n### 2026-12-21T22:51:00Z - LPI-275A Blinded Cross-Family Audit (`qwen/qwen4-max`, `task-76279`) -> `PASS_WITH_MINOR_NOTES`\n")
    f.write("- **Report:** `verification/reports/LPI275A_BLINDED_AUDIT_QWEN4MAX.md` (zero blocking defects; 19-row optimality lower bound independently reconstructed and confirmed; minor notes on portable replay path and `<= 10` budget in `Residual.lean`; snapshot cleaned up).\n")
print("SAVED_275A_BLINDED_REPORT_BYTES", len(final_txt))
