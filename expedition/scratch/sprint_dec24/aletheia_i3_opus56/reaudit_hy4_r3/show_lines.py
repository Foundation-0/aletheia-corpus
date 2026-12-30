#!/usr/bin/env python3
import json, sys
for p in sys.argv[1:]:
    rows = json.load(open(p, encoding="utf-8"))
    for r in rows:
        print(r["case"], "auxiliary", r.get("i3_report", {}).get("auxiliary_constants"),
              "compiled", r.get("i3_report", {}).get("compiled_claims"))
