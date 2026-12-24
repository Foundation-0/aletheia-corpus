#!/usr/bin/env python3
"""Parse vibe JSON log from VIBE_E42_F0_PR90.log."""
import json
import os
from pathlib import Path

LOG = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/VIBE_E42_F0_PR90.log")
OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/VIBE_E42_RAW_ASSISTANT.md")
MANIFEST = json.loads(Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/VIBE_E42_MANIFEST.json").read_text())

raw = LOG.read_text(encoding="utf-8", errors="replace")
# Find JSON array start
start = raw.find("[")
data = json.loads(raw[start:])

tool_calls = []
tool_errors = 0
read_paths = []
assistant_msgs = []
other_tools = []

for msg in data:
    role = msg.get("role")
    if role == "assistant":
        content = msg.get("content")
        if isinstance(content, str) and content.strip():
            assistant_msgs.append(content)
        elif isinstance(content, list):
            parts = []
            for p in content:
                if isinstance(p, dict) and p.get("type") == "text":
                    parts.append(p.get("text", ""))
            if parts:
                assistant_msgs.append("\n".join(parts))
        for tc in msg.get("tool_calls") or []:
            fn = tc.get("function") or {}
            name = fn.get("name", tc.get("name", "?"))
            args_raw = fn.get("arguments", tc.get("arguments", "{}"))
            try:
                args = json.loads(args_raw) if isinstance(args_raw, str) else args_raw
            except Exception:
                args = {"raw": str(args_raw)}
            tool_calls.append((name, args))
            if name in ("read_file", "file_system.read_file"):
                p = args.get("path") or args.get("file_path") or ""
                read_paths.append(p)
            else:
                other_tools.append((name, args))
    elif role == "tool":
        c = str(msg.get("content", ""))
        if c.startswith("Error:") or '"error"' in c[:120].lower() or "failed" in c[:60].lower():
            tool_errors += 1

# Normalize read paths relative to snapshot
snap_prefix = os.path.expanduser("~/.cache/aletheia-snaps/f0_pr90_audit/")
norm_reads = []
for p in read_paths:
    np = p.replace(snap_prefix, "").lstrip("./")
    norm_reads.append(np)

unique_reads = sorted(set(norm_reads))
staged_paths = sorted(f["path"] for f in MANIFEST["files"])
unread = sorted(set(staged_paths) - set(unique_reads))
extra = sorted(set(unique_reads) - set(staged_paths))

final_text = assistant_msgs[-1] if assistant_msgs else ""
OUT.write_text(final_text, encoding="utf-8")

summary = {
    "total_messages": len(data),
    "assistant_text_messages": len(assistant_msgs),
    "total_tool_calls": len(tool_calls),
    "read_file_calls": len(read_paths),
    "other_tool_calls": other_tools,
    "tool_errors": tool_errors,
    "staged_count": len(staged_paths),
    "unique_files_read_count": len(unique_reads),
    "unique_files_read": unique_reads,
    "unread_staged_files": unread,
    "extra_read_paths": extra,
    "final_text_bytes": len(final_text.encode("utf-8")),
    "final_text_lines": len(final_text.splitlines()),
}
print(json.dumps(summary, indent=2))
