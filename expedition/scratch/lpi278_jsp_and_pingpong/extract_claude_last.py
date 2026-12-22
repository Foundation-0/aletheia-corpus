import json, sys

src, dst = sys.argv[1], sys.argv[2]
texts = []
with open(src, "r", encoding="utf-8", errors="replace") as f:
    for line in f:
        s = line.strip()
        if not s.startswith("{"):
            continue
        try:
            d = json.loads(s)
        except Exception:
            continue
        if d.get("type") == "assistant":
            for b in d.get("message", {}).get("content", []):
                if b.get("type") == "text" and b.get("text", "").strip():
                    texts.append(b["text"].strip())
out = "\n---\n".join(texts[-4:])
with open(dst, "w", encoding="utf-8") as f:
    f.write(out + ("\n" if out and not out.endswith("\n") else ""))
print(f"wrote {dst} ({len(out)} bytes, {len(out.splitlines())} lines, total_msgs={len(texts)})")
