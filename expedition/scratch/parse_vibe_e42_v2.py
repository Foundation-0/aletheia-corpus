#!/usr/bin/env python3
"""Inspect vibe 3.2.1 JSON schema & extract tool_calls accurately."""
import json
import os
from pathlib import Path

LOG = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/VIBE_E42_F0_PR90.log")
MANIFEST = json.loads(Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/VIBE_E42_MANIFEST.json").read_text())

raw = LOG.read_text(encoding="utf-8", errors="replace")
start = raw.find("[")
data = json.loads(raw[start:])

print("Sample message keys:", [sorted(m.keys()) for m in data[:6]])
read_paths = []
other_tools = []
tool_results_ok = 0
tool_results_err = 0

for i, m in enumerate(data):
    role = m.get("role")
    # Check both snake_case and camelCase, and content blocks
    for key in ("tool_calls", "toolCalls"):
        for tc in m.get(key) or []:
            fn = tc.get("function") or {}
            name = fn.get("name") or tc.get("name") or "?"
            args = fn.get("arguments") or tc.get("arguments") or tc.get("input") or {}
            if isinstance(args, str):
                try:
                    args = json.loads(args)
                except Exception:
                    args = {"raw": args}
            if "read_file" in str(name):
                p = args.get("path") or args.get("file_path") or ""
                read_paths.append(p)
            else:
                other_tools.append((name, args))
    content = m.get("content")
    if isinstance(content, list):
        for blk in content:
            if not isinstance(blk, dict):
                continue
            btype = blk.get("type", "")
            if "tool" in btype.lower() or "call" in btype.lower():
                if i < 6:
                    print(f"msg[{i}] blk keys:", sorted(blk.keys()), "type:", btype)
                name = blk.get("name") or blk.get("toolName") or ""
                args = blk.get("input") or blk.get("arguments") or blk.get("args") or {}
                if isinstance(args, str):
                    try:
                        args = json.loads(args)
                    except Exception:
                        args = {"raw": args}
                if name:
                    if "read_file" in str(name):
                        p = args.get("path") or args.get("file_path") or ""
                        read_paths.append(p)
                    else:
                        other_tools.append((name, args))
                if "result" in btype.lower():
                    if blk.get("isError") or blk.get("is_error") or blk.get("error"):
                        tool_results_err += 1
                    else:
                        tool_results_ok += 1
    if role == "tool":
        # Check outcome or content
        outcome = m.get("outcome") or {}
        if outcome.get("type") == "error" or m.get("isError") or m.get("is_error"):
            tool_results_err += 1
        else:
            tool_results_ok += 1

snap_prefix = os.path.expanduser("~/.cache/aletheia-snaps/f0_pr90_audit/")
norm_reads = [p.replace(snap_prefix, "").lstrip("./") for p in read_paths]
unique_reads = sorted(set(norm_reads))
staged_paths = sorted(f["path"] for f in MANIFEST["files"])
unread = sorted(set(staged_paths) - set(unique_reads))
extra = sorted(set(unique_reads) - set(staged_paths))

print(json.dumps({
    "read_file_calls": len(read_paths),
    "other_tools": other_tools,
    "tool_results_ok": tool_results_ok,
    "tool_results_err": tool_results_err,
    "unique_files_read_count": len(unique_reads),
    "staged_count": len(staged_paths),
    "unique_files_read": unique_reads,
    "unread_staged_files": unread,
    "extra_read_paths": extra,
}, indent=2))
