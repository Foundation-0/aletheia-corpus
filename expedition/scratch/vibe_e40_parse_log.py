import json
from collections import Counter
from pathlib import Path

log_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vibe_e40_vibe.log")
raw = log_path.read_text(encoding="utf-8")
idx = raw.find("[")
data = json.loads(raw[idx:])

tools = Counter()
files_read = []
assistant_texts = []
timestamps = []

for entry in data:
    ca = entry.get("createdAt")
    ua = entry.get("updatedAt")
    if ca:
        timestamps.append(ca)
    if ua:
        timestamps.append(ua)
    etype = entry.get("type")
    role = entry.get("role")
    content = entry.get("content")
    if isinstance(content, list):
        for blk in content:
            if not isinstance(blk, dict):
                continue
            btype = blk.get("type")
            if btype in ("tool_use", "tool_call", "function_call"):
                name = blk.get("name") or blk.get("toolName") or "unknown"
                tools[name] += 1
                inp = blk.get("input") or blk.get("arguments") or {}
                if isinstance(inp, str):
                    try:
                        inp = json.loads(inp)
                    except Exception:
                        inp = {}
                p = inp.get("path") or inp.get("file_path") or inp.get("filename")
                if p:
                    files_read.append((p, inp.get("offset"), inp.get("limit")))
            elif btype == "text" and role == "assistant":
                t = blk.get("text", "")
                if t.strip():
                    assistant_texts.append(t)
    # Also handle toolCall entries if vibe 3.2.1 stores them as separate entries
    if etype in ("tool_call", "tool_use", "toolCall"):
        name = entry.get("toolName") or entry.get("name") or "unknown"
        tools[name] += 1
        inp = entry.get("arguments") or entry.get("input") or {}
        if isinstance(inp, str):
            try:
                inp = json.loads(inp)
            except Exception:
                inp = {}
        p = inp.get("path") or inp.get("file_path") or inp.get("filename")
        if p:
            files_read.append((p, inp.get("offset"), inp.get("limit")))

# Fallback: dump unique entry types & block types to be 100% sure we didn't miss any field
entry_types = Counter((e.get("type"), e.get("role")) for e in data)
block_types = Counter()
for e in data:
    c = e.get("content")
    if isinstance(c, list):
        for b in c:
            if isinstance(b, dict):
                block_types[b.get("type")] += 1

print("Entry (type, role):", dict(entry_types))
print("Block types:", dict(block_types))
if timestamps:
    span_s = (max(timestamps) - min(timestamps)) / 1000.0
    print(f"Internal timestamp span: {span_s:.2f} s")
print("Tools:", dict(tools))
print("Total file read calls:", len(files_read))
fc = Counter(p for p, _, _ in files_read)
print(f"Unique files read ({len(fc)}):")
for u in sorted(fc):
    print(f"  {fc[u]}x  {u}")

# If tools empty, inspect one non-user entry keys
if not tools:
    for e in data[:10]:
        if e.get("role") != "user":
            print("Sample entry:", {k: (str(v)[:120] if k == "content" else v) for k, v in e.items()})
            break

final_text = assistant_texts[-1] if assistant_texts else ""
out_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vibe_e40_vibe_final.md")
out_path.write_text(final_text, encoding="utf-8")
print(f"\nAssistant text blocks: {len(assistant_texts)} | Final report: {len(final_text)} chars, {final_text.count(chr(10))+1} lines")
