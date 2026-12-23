import json, pathlib

log_path = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/stage2b_transfer.log")
out_path = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/OPUS56_PASS1_NOTES.txt")

chunks = []
for raw in log_path.read_text(errors="replace").splitlines():
    if not raw.strip().startswith("{"):
        continue
    try:
        obj = json.loads(raw)
    except Exception:
        continue
    if obj.get("type") == "assistant":
        msg = obj.get("message", {})
        for blk in msg.get("content", []):
            if blk.get("type") == "text" and blk.get("text"):
                chunks.append(blk["text"])
            elif blk.get("type") == "tool_use":
                name = blk.get("name")
                inp = blk.get("input", {})
                if name in ("Read", "Bash"):
                    brief = str(inp.get("file_path") or inp.get("command", ""))[:180]
                    chunks.append(f"[{name}: {brief}]")

text = "\n".join(chunks)
out_path.write_text(text[-45000:])
print(f"Wrote {out_path} ({out_path.stat().st_size} B, total extracted={len(text)} B)")
