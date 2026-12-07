#!/usr/bin/env python3
"""Deterministic extractor for M5 R2 & M6 R1 blinded vibe audit logs + M6 verdict."""
from __future__ import annotations

import hashlib
import json
import os
import re
from pathlib import Path

HOME = os.path.expanduser("~")
EXP = Path(HOME) / "Projects" / "expedition"
SCRATCH = EXP / "scratch"
REPORTS = EXP / "verification" / "reports"
M6_DIR = EXP / "track-s254-aletheia-micromodels" / "m6_harness_oracle"
HF_M6_DIR = Path(HOME) / "hf-releases" / "aletheia-micromodels" / "m6-harness-oracle"


def sanitize(text: str) -> str:
    return text.replace(HOME, "$HOME")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def extract_vibe_text(log_path: Path) -> tuple[str, dict]:
    raw = log_path.read_text(encoding="utf-8", errors="replace")
    meta = {"bytes": len(raw), "sha256": sha256_file(log_path), "format": "raw"}
    # Try finding JSON array or JSONL
    stripped = raw.strip()
    assistant_msgs: list[str] = []
    # Check if whole file or substring from first '[' is JSON array
    idx_arr = stripped.find("[")
    idx_obj = stripped.find("{")
    parsed_msgs = None
    if idx_arr != -1 and (idx_obj == -1 or idx_arr < idx_obj):
        try:
            obj = json.loads(stripped[idx_arr:])
            if isinstance(obj, list):
                parsed_msgs = obj
                meta["format"] = "json_array"
        except json.JSONDecodeError:
            pass
    if parsed_msgs is None:
        # Try JSONL line by line
        jsonl = []
        for line in raw.splitlines():
            s = line.strip()
            if not s or not s.startswith("{"):
                continue
            try:
                jsonl.append(json.loads(s))
            except json.JSONDecodeError:
                continue
        if jsonl:
            parsed_msgs = jsonl
            meta["format"] = "jsonl"

    if parsed_msgs:
        for item in parsed_msgs:
            if not isinstance(item, dict):
                continue
            role = item.get("role", "")
            content = item.get("content")
            if role == "assistant" and isinstance(content, str) and content.strip():
                assistant_msgs.append(content.strip())
            elif role == "assistant" and isinstance(content, list):
                parts = []
                for p in content:
                    if isinstance(p, dict) and isinstance(p.get("text"), str):
                        parts.append(p["text"])
                    elif isinstance(p, str):
                        parts.append(p)
                if parts:
                    assistant_msgs.append("\n".join(parts).strip())
            # Also check nested message/output fields
            for key in ("result", "output", "final_response", "text"):
                val = item.get(key)
                if isinstance(val, str) and len(val.strip()) > 80 and role != "user":
                    assistant_msgs.append(val.strip())
        meta["assistant_turns"] = len(assistant_msgs)

    if assistant_msgs:
        # Usually the last non-trivial assistant message is the final report
        text = assistant_msgs[-1]
        if len(text) < 200 and len(assistant_msgs) > 1:
            text = "\n\n---\n\n".join(assistant_msgs[-3:])
        return sanitize(text), meta

    return sanitize(raw[-8000:]), meta


def summarize_verdict(text: str) -> dict:
    verdict = "UNKNOWN"
    for pat in (
        r"(?im)^\s*(?:\*\*)?(?:overall\s+)?verdict(?:\*\*)?\s*[:\-]\s*(.+)$",
        r"(?im)\b(PASS(?:\s*[-—]\s*DEFECTS:\s*NONE)?|CONDITIONAL(?:\s+PASS)?|FAIL|REJECT)\b",
    ):
        m = re.search(pat, text)
        if m:
            verdict = m.group(1).strip()[:80]
            break
    p0 = len(re.findall(r"\bP0\b", text))
    p1 = len(re.findall(r"\bP1\b", text))
    p2 = len(re.findall(r"\bP2\b", text))
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    key_lines = [
        ln[:150]
        for ln in lines
        if re.search(r"(?i)(verdict|P0|P1|P2|defect|fail|conditional|gate|pass|none|finding)", ln)
    ][:12]
    return {"verdict": verdict, "p0_mentions": p0, "p1_mentions": p1, "p2_mentions": p2, "key_lines": key_lines}


def main() -> None:
    REPORTS.mkdir(parents=True, exist_ok=True)
    m5_log = SCRATCH / "M5_R2_AUDIT_vibe.log"
    m6_log = SCRATCH / "M6_BLIND_AUDIT_vibe.log"

    m5_text, m5_meta = extract_vibe_text(m5_log)
    m6_text, m6_meta = extract_vibe_text(m6_log)
    m5_sum = summarize_verdict(m5_text)
    m6_sum = summarize_verdict(m6_text)

    # Load STAGE_M6_VERDICT.json
    verdict_path = M6_DIR / "STAGE_M6_VERDICT.json"
    v_data = json.loads(verdict_path.read_text(encoding="utf-8")) if verdict_path.exists() else {}
    v_sha = sha256_file(verdict_path) if verdict_path.exists() else "MISSING"

    m6_files = sorted(f"{p.name} ({p.stat().st_size}B)" for p in M6_DIR.iterdir()) if M6_DIR.exists() else []
    hf_files = sorted(f"{p.name} ({p.stat().st_size}B)" for p in HF_M6_DIR.iterdir()) if HF_M6_DIR.exists() else []

    m5_out = REPORTS / "M5_R2_AUDIT_SUMMARY.md"
    m5_out.write_text(
        f"# M5 (`aletheia-lean-triage`) R2 Blinded Audit Summary\n\n"
        f"- **Source Log:** `$HOME/Projects/expedition/scratch/M5_R2_AUDIT_vibe.log` (`sha256:{m5_meta['sha256'][:16]}`, `{m5_meta['bytes']} B`, fmt=`{m5_meta['format']}`)\n"
        f"- **Extracted Verdict Line:** `{m5_sum['verdict']}`\n"
        f"- **Tag Mentions:** `P0={m5_sum['p0_mentions']} P1={m5_sum['p1_mentions']} P2={m5_sum['p2_mentions']}`\n\n"
        f"## Full Extracted Auditor Report\n\n{m5_text}\n",
        encoding="utf-8",
    )

    m6_out = REPORTS / "M6_BLIND_AUDIT_SUMMARY.md"
    m6_out.write_text(
        f"# M6 (`aletheia-harness-oracle`) R1 Blinded Audit Summary\n\n"
        f"- **Source Log:** `$HOME/Projects/expedition/scratch/M6_BLIND_AUDIT_vibe.log` (`sha256:{m6_meta['sha256'][:16]}`, `{m6_meta['bytes']} B`, fmt=`{m6_meta['format']}`)\n"
        f"- **Verdict JSON:** `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle/STAGE_M6_VERDICT.json` (`sha256:{v_sha[:16]}`)\n"
        f"- **Extracted Verdict Line:** `{m6_sum['verdict']}`\n"
        f"- **Tag Mentions:** `P0={m6_sum['p0_mentions']} P1={m6_sum['p1_mentions']} P2={m6_sum['p2_mentions']}`\n\n"
        f"## M6 Verdict Snapshot\n\n```json\n{sanitize(json.dumps({k: v_data.get(k) for k in list(v_data.keys())[:15]}, indent=2))[:2400]}\n```\n\n"
        f"## Full Extracted Auditor Report\n\n{m6_text}\n",
        encoding="utf-8",
    )

    # Extract concise M6 fields
    winner = v_data.get("winner") or v_data.get("promoted_model") or v_data.get("selected_arm") or "?"
    if isinstance(winner, dict):
        winner = winner.get("name") or winner.get("arm") or json.dumps(winner)[:60]
    kg = v_data.get("kill_gates") or v_data.get("gates") or {}
    kg_str = ", ".join(f"{k}={v.get('status', v) if isinstance(v, dict) else v}" for k, v in kg.items()) if isinstance(kg, dict) else str(kg)[:80]

    receipt = SCRATCH / "M5_M6_AUDIT_READBACK_RECEIPT.md"
    lines = [
        "# M5 R2 & M6 R1 Audit Extraction Receipt",
        f"- M5_R2: verdict=`{m5_sum['verdict']}` fmt={m5_meta['format']} chars={len(m5_text)} P0/P1/P2_mentions={m5_sum['p0_mentions']}/{m5_sum['p1_mentions']}/{m5_sum['p2_mentions']}",
        f"- M5_R2_keys: {' | '.join(m5_sum['key_lines'][:4])[:180]}",
        f"- M6_R1: verdict=`{m6_sum['verdict']}` fmt={m6_meta['format']} chars={len(m6_text)} P0/P1/P2_mentions={m6_sum['p0_mentions']}/{m6_sum['p1_mentions']}/{m6_sum['p2_mentions']}",
        f"- M6_R1_keys: {' | '.join(m6_sum['key_lines'][:5])[:220]}",
        f"- M6_verdict_keys: {list(v_data.keys())[:12]}",
        f"- M6_winner: {winner} | kill_gates: {kg_str[:120]}",
        f"- M6_dir ({len(m6_files)}): {', '.join(m6_files)[:160]}",
        f"- HF_M6_dir ({len(hf_files)}): {', '.join(hf_files)[:160]}",
        f"- SHA256 M5_R2_AUDIT_SUMMARY.md={sha256_file(m5_out)[:16]} M6_BLIND_AUDIT_SUMMARY.md={sha256_file(m6_out)[:16]}",
    ]
    receipt.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
