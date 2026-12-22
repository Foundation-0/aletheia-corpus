import json, pathlib

base = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade")
src = base / "blinded_audit_k4_astra63_finish.jsonl"
dst = base / "BLINDED_AUDIT_K4_ASTRA.md"
msgs = []
for line in src.read_text(errors="replace").splitlines():
    s = line.strip()
    if not s.startswith("{"):
        continue
    try:
        obj = json.loads(s)
    except Exception:
        continue
    if obj.get("type") == "item.completed":
        it = obj.get("item", {})
        if it.get("type") == "agent_message" and it.get("text"):
            msgs.append(it["text"])
final_msg = msgs[-1] if msgs else ""
dst.write_text(final_msg + "\n")
print(f"extracted final_msg: {len(final_msg)} bytes, {final_msg.count(chr(10))+1} lines (total msgs={len(msgs)})")
for ln in final_msg.splitlines()[:30]:
    print(ln[:160])
