#!/usr/bin/env python3
"""Extract final text from Claude stream-json log and inspect W32 argv."""
import json
from pathlib import Path

def dump_claude_log(jsonl_path: Path, out_md: Path) -> None:
    text = ""
    chunks = []
    for line in jsonl_path.read_text(encoding="utf-8", errors="replace").splitlines():
        s = line.strip()
        if not s.startswith("{"):
            continue
        try:
            o = json.loads(s)
        except json.JSONDecodeError:
            continue
        if o.get("type") == "result" and o.get("result"):
            text = str(o["result"])
        elif o.get("type") == "assistant":
            for b in (o.get("message", {}) or {}).get("content", []) or []:
                if isinstance(b, dict) and b.get("type") == "text":
                    chunks.append(str(b.get("text", "")))
    final = text or "\n".join(chunks)
    out_md.write_text(final.rstrip() + "\n", encoding="utf-8")
    print(f"WROTE {out_md} ({len(final.splitlines())} lines)")

base = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56")
if (base / "audit_aletheia_sys.jsonl").exists():
    dump_claude_log(base / "audit_aletheia_sys.jsonl", base / "AUDIT_ALETHEIA_SYS_OPUS56.md")

rec = json.loads(Path("[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26d_clean_lock/receipt.json").read_text())
print("W32_ARGV:", " ".join(rec.get("argv", [])))
