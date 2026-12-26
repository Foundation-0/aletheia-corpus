import json, sys

src, dst = sys.argv[1], sys.argv[2]
msgs = []
with open(src, "r", encoding="utf-8", errors="replace") as f:
    for line in f:
        s = line.strip()
        if not s.startswith("{"):
            continue
        try:
            d = json.loads(s)
        except Exception:
            continue
        if d.get("type") == "item.completed" and d.get("item", {}).get("type") == "agent_message":
            t = d.get("item", {}).get("text", "")
            if t:
                msgs.append(t)
out = msgs[-1] if msgs else ""
with open(dst, "w", encoding="utf-8") as f:
    f.write(out + ("\n" if out and not out.endswith("\n") else ""))
print(f"wrote {dst} ({len(out)} bytes, {len(out.splitlines())} lines)")
