import json
import sys

def main():
    path = sys.argv[1]
    texts = []
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        for line in f:
            line = line.strip()
            if not line.startswith("{"):
                continue
            try:
                obj = json.loads(line)
            except Exception:
                continue
            if obj.get("type") == "text":
                part = obj.get("part", {})
                t = part.get("text")
                if isinstance(t, str) and t.strip():
                    texts.append(t.strip())
    out = texts[-1] if texts else "(no text block found)"
    lines = out.splitlines()
    for ln in lines[:38]:
        print(ln[:160])
    if len(lines) > 38:
        print(f"... [+{len(lines) - 38} more lines]")

if __name__ == "__main__":
    main()
