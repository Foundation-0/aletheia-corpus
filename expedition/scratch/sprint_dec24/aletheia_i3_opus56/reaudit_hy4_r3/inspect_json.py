#!/usr/bin/env python3
import json, sys
for p in sys.argv[1:]:
    data = json.load(open(p, encoding="utf-8"))
    if isinstance(data, list):
        print(p, "list len", len(data), "total_s", sum(r.get("seconds", 0) for r in data))
        for r in data:
            print("  ", r.get("case"), r.get("seconds"))
    else:
        print(p, "dict keys", list(data)[:20])
