import json, pathlib, sys
raw = pathlib.Path(sys.argv[1]).read_text()
arr = json.loads(raw[raw.index("["):])
def get_text(m):
    c = m.get("content")
    if isinstance(c, str) and c.strip():
        return c
    if isinstance(c, list):
        parts = [p.get("text", "") for p in c if isinstance(p, dict) and p.get("type") == "text"]
        s = "\n".join(x for x in parts if x.strip())
        if s:
            return s
    return ""
txt = next(get_text(m) for m in reversed(arr) if m.get("role") == "assistant" and get_text(m))
pathlib.Path(sys.argv[2]).write_text(txt)
for line in [l for l in txt.splitlines() if l.strip()][-25:]:
    print(line[:160])
