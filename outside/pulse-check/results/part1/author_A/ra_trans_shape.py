import json, re, sys, os
from collections import Counter
root = sys.argv[1]
for d in ("coordinator", "monitor", "browser"):
    c = Counter(); tc = Counter()
    for l in open(os.path.join(root, "transcripts", d, "transcript.jsonl"), "rb"):
        o = json.loads(l)
        c[re.sub(r"\d", "9", o["created_at"])] += 1
        t = o.get("tool_calls")
        if o.get("type") != "PLANNER_RESPONSE" and t:
            tc["tool_calls_on_nonplanner"] += 1
        if o.get("type") == "PLANNER_RESPONSE":
            tc["planner"] += 1
            tc["planner_with_calls"] += 1 if t else 0
            tc["planner_calls_total"] += len(t) if t else 0
    print(d, dict(c), dict(tc))
