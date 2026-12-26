import json, sys
p = sys.argv[1]
with open(p, "r", encoding="utf-8") as f:
    raw = f.read()
data = json.loads(raw[raw.find("["):])
msg = data[-1]["content"][0]["text"]
for line in msg.splitlines()[:35]:
    print(line[:150])
