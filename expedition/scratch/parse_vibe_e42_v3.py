#!/usr/bin/env python3
"""Extract exact vibe 3.2.1 toolCall telemetry from VIBE_E42_F0_PR90.log."""
import json
import os
from pathlib import Path

LOG = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/VIBE_E42_F0_PR90.log")
MANIFEST = json.loads(Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/VIBE_E42_MANIFEST.json").read_text())

raw = LOG.read_text(encoding="utf-8", errors="replace")
data = json.loads(raw[raw.find("["):])

tool_entries = [m for m in data if "toolCallId" in m]
# Print first tool entry structure (without huge output text)
if tool_entries:
    sample = {k: (str(v)[:200] if k == "detail" else v) for k, v in tool_entries[0].items()}
    print("Sample tool entry:", json.dumps(sample, indent=2))
    print("Detail keys:", sorted(tool_entries[0].get("detail", {}).keys()) if isinstance(tool_entries[0].get("detail"), dict) else type(tool_entries[0].get("detail")).__name__)

read_paths = []
tool_names = {}
states = {}
other_tools = []
per_file_calls = {}

snap_prefix = os.path.expanduser("~/.cache/aletheia-snaps/f0_pr90_audit/")

for m in tool_entries:
    det = m.get("detail") or {}
    st = m.get("state") or {}
    tname = det.get("toolName") or m.get("title") or "?"
    status = st.get("status", "?") if isinstance(st, dict) else str(st)
    disp_ok = (st.get("display") or {}).get("success") if isinstance(st, dict) else None
    key = f"{status}:ok={disp_ok}"
    tool_names[tname] = tool_names.get(tname, 0) + 1
    states[key] = states.get(key, 0) + 1
    out = st.get("output") or {} if isinstance(st, dict) else {}
    inp = det.get("input") or {} if isinstance(det, dict) else {}
    path = out.get("filePath") or inp.get("path") or ""
    norm = path.replace(snap_prefix, "").lstrip("./")
    if tname == "file_system.read_file":
        read_paths.append(norm)
        per_file_calls[norm] = per_file_calls.get(norm, 0) + 1
    else:
        other_tools.append((tname, m.get("title"), inp))

staged_paths = sorted(f["path"] for f in MANIFEST["files"])
unique_reads = sorted(set(read_paths))
unread = sorted(set(staged_paths) - set(unique_reads))
extra = sorted(set(unique_reads) - set(staged_paths))

print(json.dumps({
    "total_tool_entries": len(tool_entries),
    "tool_names": tool_names,
    "states": states,
    "other_tools": other_tools,
    "read_file_calls": len(read_paths),
    "unique_files_read_count": len(unique_reads),
    "staged_count": len(staged_paths),
    "unread_staged_files": unread,
    "extra_read_paths": extra,
    "per_file_calls": dict(sorted(per_file_calls.items())),
}, indent=2))
