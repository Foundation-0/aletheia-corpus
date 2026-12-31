import json, sys
log_path, out_path = sys.argv[1], sys.argv[2]
parts = []
with open(log_path, "r", encoding="utf-8") as fh:
    for line in fh:
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            obj = json.loads(line)
        except Exception:
            continue
        if obj.get("type") == "result" and isinstance(obj.get("result"), str) and obj["result"].strip():
            parts = [obj["result"].strip()]
            break
        if obj.get("type") == "assistant":
            msg = obj.get("message", {})
            for blk in msg.get("content", []):
                if isinstance(blk, dict) and blk.get("type") == "text" and blk.get("text"):
                    parts.append(blk["text"].strip())
text = "\n\n".join(parts).strip() + "\n"
with open(out_path, "w", encoding="utf-8") as out:
    out.write(text)
print(f"extracted_bytes={len(text)} lines={text.count(chr(10))}")
