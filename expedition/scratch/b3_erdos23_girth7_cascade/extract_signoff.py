import json, sys, pathlib

def extract(jsonl_path, out_md):
    text = ""
    for line in pathlib.Path(jsonl_path).read_text(encoding="utf-8", errors="replace").splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            obj = json.loads(line)
        except Exception:
            continue
        if obj.get("type") == "item.completed":
            it = obj.get("item", {})
            if it.get("type") == "agent_message" and it.get("text"):
                text = it["text"]
        elif obj.get("type") == "result" and isinstance(obj.get("result"), str):
            text = obj["result"]
        elif obj.get("role") == "assistant" and isinstance(obj.get("content"), str):
            text = obj["content"]
    pathlib.Path(out_md).write_text(text + "\n", encoding="utf-8")
    for ln in text.splitlines():
        if ln.startswith(("#", "**Recommendation", "**Location", "P0 COUNT", "P1 COUNT", "P2 COUNT", "VERDICT")):
            print(ln[:155])

if __name__ == "__main__":
    extract(sys.argv[1], sys.argv[2])
