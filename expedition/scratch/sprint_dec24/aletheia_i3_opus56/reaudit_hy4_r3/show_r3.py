#!/usr/bin/env python3
import json, sys
rows = json.load(open(sys.argv[1], encoding="utf-8"))
for r in rows:
    print("=====", r["case"], r.get("build"), r.get("verdict"), "outcome", r.get("outcome"), "codes", r.get("codes"))
    print("  generate_passed", r.get("generate_passed"), "verify_passed", r.get("verify_passed"),
          "gen_codes", r.get("generate_codes"), "ver_codes", r.get("verify_codes"))
    if r.get("build") != "OK":
        print("  LOG:", r["log"][-1400:])
    else:
        print("  findings:", r.get("findings"))
        print("  report:", json.dumps(r.get("i3_report"))[:700])
